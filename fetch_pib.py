#!/usr/bin/env python3
"""
Fetch Press Information Bureau (PIB) English press releases from the official
RSS feed, enrich new items with ministry/summary/publish time from their PIB
release pages, deduplicate by link, keep only the last 48 hours, and write
data.json safely without losing previous data if PIB is temporarily down.

Uses only the Python standard library (no pip install required).
"""

from __future__ import annotations

import concurrent.futures
import email.utils
import html
import json
import os
import re
import ssl
import sys
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

RSS_URL = "https://www.pib.gov.in/RssMain.aspx?ModId=6&Lang=1&Regid=1&reg=1"
DATA_FILE = Path(__file__).resolve().parent / "data.json"
RETENTION_HOURS = 48
REQUEST_TIMEOUT = 20
MAX_WORKERS = 4
SUMMARY_MAX_CHARS = 240

IST = timezone(timedelta(hours=5, minutes=30), name="IST")

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
    ),
    "Accept": "application/rss+xml, application/xml, text/xml, text/html;q=0.9, */*;q=0.8",
    "Accept-Language": "en-IN,en;q=0.9",
    "Cache-Control": "no-cache",
}


def build_ssl_contexts() -> list[ssl.SSLContext]:
    """Try verified TLS first, then fall back to unverified if gov.in certs fail."""
    strict = ssl.create_default_context()
    relaxed = ssl.create_default_context()
    relaxed.check_hostname = False
    relaxed.verify_mode = ssl.CERT_NONE
    return [strict, relaxed]


def fetch_url(url: str, timeout: int = REQUEST_TIMEOUT) -> str:
    """Fetch a URL resiliently with TLS fallback and BOM-safe UTF-8 decoding."""
    last_error: Exception | None = None
    for ctx in build_ssl_contexts():
        try:
            req = urllib.request.Request(url, headers=HEADERS)
            with urllib.request.urlopen(req, timeout=timeout, context=ctx) as resp:
                raw = resp.read()
                charset = resp.headers.get_content_charset() or "utf-8"
                try:
                    text = raw.decode(charset, errors="replace")
                except LookupError:
                    text = raw.decode("utf-8", errors="replace")
                return text.lstrip("\ufeff")
        except (urllib.error.URLError, ssl.SSLError, TimeoutError, OSError) as exc:
            last_error = exc
            continue
    raise RuntimeError(f"Failed to fetch {url}: {last_error}")


def extract_prid(url: str) -> str | None:
    """Return the numeric PRID query parameter if present in a PIB link."""
    try:
        parsed = urllib.parse.urlparse(url)
        query = urllib.parse.parse_qs(parsed.query)
        for key, values in query.items():
            if key.lower() == "prid" and values and values[0].strip().isdigit():
                return values[0].strip()
    except Exception:
        pass
    return None


def canonical_key(url: str) -> str:
    """Create a stable deduplication key from a release URL."""
    cleaned = (url or "").strip()
    prid = extract_prid(cleaned)
    if prid:
        return f"prid:{prid}"
    parsed = urllib.parse.urlparse(cleaned)
    host = parsed.netloc.lower().removeprefix("www.")
    path = parsed.path.rstrip("/")
    query = parsed.query
    return urllib.parse.urlunparse(("https", host, path, "", query, ""))


def normalize_link(url: str) -> str:
    """Normalize a PIB link to clean HTTPS."""
    cleaned = (url or "").strip()
    if not cleaned:
        return ""
    if cleaned.startswith("http://"):
        cleaned = "https://" + cleaned[len("http://") :]
    return cleaned


def clean_html_text(fragment: str, preserve_inline: bool = True) -> str:
    """Strip HTML tags and normalize whitespace cleanly."""
    if not fragment:
        return ""
    text = fragment
    text = re.sub(r"<(script|style)[^>]*>.*?</\1>", " ", text, flags=re.S | re.I)
    if preserve_inline:
        # Remove inline formatting tags without splitting words (e.g. 28<sup>th</sup> -> 28th)
        text = re.sub(
            r"</?(sup|sub|b|strong|i|em|u|span|a|font|small)[^>]*>",
            "",
            text,
            flags=re.I,
        )
    text = re.sub(r"<[^>]+>", " ", text)
    text = html.unescape(text)
    text = text.replace("\xa0", " ").replace("\u200b", "")
    text = re.sub(r"\s+", " ", text).strip()
    return text


def truncate_summary(text: str, max_chars: int = SUMMARY_MAX_CHARS) -> str:
    """Truncate text cleanly at a word boundary."""
    if len(text) <= max_chars:
        return text
    cutoff = text[:max_chars].rsplit(" ", 1)[0].rstrip(",;:-–— ")
    return (cutoff or text[:max_chars]).rstrip(".") + "…"


def parse_iso_datetime(value: str | None) -> datetime | None:
    """Parse an ISO-8601 timestamp into a timezone-aware UTC datetime."""
    if not value or not isinstance(value, str):
        return None
    try:
        dt = datetime.fromisoformat(value.strip().replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone(timezone.utc)
    except ValueError:
        return None


def parse_rss_pubdate(value: str | None) -> datetime | None:
    """Parse an RFC 2822 RSS pubDate string into UTC datetime."""
    if not value:
        return None
    try:
        dt = email.utils.parsedate_to_datetime(value.strip())
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone(timezone.utc)
    except Exception:
        return None


def parse_pib_date_text(raw_text: str) -> datetime | None:
    """Parse PIB release page dates like '30 DEC 2026 7:56PM' (IST) into UTC."""
    match = re.search(
        r"(\d{1,2}\s+[A-Za-z]{3,9}\s+\d{4}\s+\d{1,2}:\d{2}\s*(?:AM|PM))",
        raw_text,
        flags=re.I,
    )
    if not match:
        return None
    normalized = re.sub(r"\s+", " ", match.group(1).strip().upper())
    normalized = re.sub(r"(\d)(AM|PM)$", r"\1 \2", normalized)
    for fmt in ("%d %b %Y %I:%M %p", "%d %B %Y %I:%M %p"):
        try:
            dt_ist = datetime.strptime(normalized, fmt).replace(tzinfo=IST)
            return dt_ist.astimezone(timezone.utc)
        except ValueError:
            continue
    return None


def fetch_release_details(link: str) -> dict[str, Any]:
    """Fetch ministry, exact IST publish timestamp, and short summary from PIB."""
    details: dict[str, Any] = {}
    prid = extract_prid(link)
    target_url = (
        f"https://pib.gov.in/PressReleaseIframePage.aspx?PRID={prid}"
        if prid
        else link
    )

    try:
        page_html = fetch_url(target_url, timeout=15)
    except Exception as exc:
        print(f"  [warn] Could not enrich {target_url}: {exc}", file=sys.stderr)
        return details

    # 1. Ministry name
    m_min = re.search(
        r'class=["\'][^"\']*MinistryNameSubhead[^"\']*["\'][^>]*>(.*?)</div>',
        page_html,
        flags=re.S | re.I,
    )
    if m_min:
        ministry = clean_html_text(m_min.group(1))
        if ministry and ministry.lower() not in {"ministry", "none", "n/a"}:
            details["ministry"] = ministry

    # 2. Publish date/time (always shown in IST on PIB pages, sometimes with Hindi label)
    m_dt = re.search(
        r'class=["\'][^"\']*ReleaseDateSubHeaddateTime[^"\']*["\'][^>]*>(.*?)</div>',
        page_html,
        flags=re.S | re.I,
    )
    if m_dt:
        parsed_dt = parse_pib_date_text(clean_html_text(m_dt.group(1)))
        if parsed_dt:
            details["published_at"] = parsed_dt.isoformat()
            details["date_source"] = "pib"

    # 3. Short summary from the first real prose paragraph after the date header
    cleaned_page = re.sub(
        r"<(script|style)[^>]*>.*?</\1>", " ", page_html, flags=re.S | re.I
    )
    start_idx = cleaned_page.find("ReleaseDateSubHeaddateTime")
    body = cleaned_page[start_idx:] if start_idx != -1 else cleaned_page

    for match in re.findall(r"<p[^>]*>(.*?)</p>", body, flags=re.S | re.I):
        text = clean_html_text(match)
        if len(text) < 55:
            continue
        if text.startswith(("//", "****", "---", "Posted On:", "Release ID:")):
            continue
        if details.get("ministry") and text.lower() == details["ministry"].lower():
            continue
        # Skip boilerplate PIB footer lines
        if re.search(r"^(?:pib delhi|pib|note:|for further details|\*+)", text, flags=re.I):
            continue
        details["summary"] = truncate_summary(text)
        break

    return details


def parse_rss_items(xml_text: str) -> list[dict[str, Any]]:
    """Parse RSS <item> elements safely even if optional fields are missing."""
    # Remove any stray XML control characters or leading BOM whitespace
    sanitized = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", xml_text.strip())
    root = ET.fromstring(sanitized)

    def local_name(tag: str) -> str:
        return tag.split("}", 1)[-1].lower() if "}" in tag else tag.lower()

    items: list[dict[str, Any]] = []
    for elem in root.iter():
        if local_name(elem.tag) != "item":
            continue

        title = ""
        link = ""
        summary = ""
        ministry = ""
        pub_dt: datetime | None = None

        for child in elem:
            name = local_name(child.tag)
            text = (child.text or "").strip()
            if name == "title" and text:
                title = clean_html_text(text)
            elif name == "link" and text:
                link = normalize_link(text)
            elif name == "description" and text:
                summary = truncate_summary(clean_html_text(text))
            elif name in {"category", "ministry"} and text:
                ministry = clean_html_text(text)
            elif name in {"pubdate", "published", "updated"} and text:
                pub_dt = parse_rss_pubdate(text) or parse_iso_datetime(text)

        if not title or not link:
            continue

        entry: dict[str, Any] = {
            "title": title,
            "link": link,
        }
        if ministry:
            entry["ministry"] = ministry
        if summary:
            entry["summary"] = summary
        if pub_dt:
            entry["published_at"] = pub_dt.isoformat()
            entry["date_source"] = "rss"
        items.append(entry)

    return items


def load_existing_data(path: Path) -> tuple[list[dict[str, Any]], str | None]:
    """Load existing items from data.json if available and valid."""
    if not path.exists():
        return [], None
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
        if isinstance(payload, dict) and isinstance(payload.get("items"), list):
            return payload["items"], payload.get("last_updated")
        if isinstance(payload, list):
            return payload, None
    except Exception as exc:
        print(f"[warn] Failed to read existing {path.name}: {exc}", file=sys.stderr)
    return [], None


def save_data_atomically(path: Path, payload: dict[str, Any]) -> None:
    """Write JSON atomically so data.json is never half-written."""
    tmp_path = path.with_suffix(".json.tmp")
    tmp_path.write_text(
        json.dumps(payload, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    os.replace(tmp_path, path)


def merge_item(existing: dict[str, Any] | None, incoming: dict[str, Any], now_iso: str) -> dict[str, Any]:
    """Combine cached item fields with newly fetched fields."""
    merged: dict[str, Any] = {}
    if existing:
        merged.update(existing)

    merged["title"] = incoming.get("title") or merged.get("title", "")
    merged["link"] = normalize_link(incoming.get("link") or merged.get("link", ""))

    for field in ("ministry", "summary"):
        if incoming.get(field):
            merged[field] = incoming[field]
        elif field not in merged:
            merged[field] = ""

    # Prefer official PIB timestamp over RSS or first-seen timestamp
    if incoming.get("date_source") == "pib" and incoming.get("published_at"):
        merged["published_at"] = incoming["published_at"]
        merged["date_source"] = "pib"
    elif not merged.get("published_at"):
        merged["published_at"] = incoming.get("published_at") or now_iso
        merged["date_source"] = incoming.get("date_source") or "fetched"
    elif merged.get("date_source") != "pib" and incoming.get("date_source") == "rss":
        merged["published_at"] = incoming["published_at"]
        merged["date_source"] = "rss"

    return merged


def main() -> int:
    now_utc = datetime.now(timezone.utc)
    now_iso = now_utc.isoformat()
    cutoff_utc = now_utc - timedelta(hours=RETENTION_HOURS)

    existing_items, _ = load_existing_data(DATA_FILE)
    store: dict[str, dict[str, Any]] = {}
    for item in existing_items:
        if not isinstance(item, dict) or not item.get("link"):
            continue
        key = canonical_key(item["link"])
        if key not in store:
            store[key] = item

    print(f"Fetching PIB RSS feed: {RSS_URL}")
    try:
        rss_xml = fetch_url(RSS_URL)
        rss_items = parse_rss_items(rss_xml)
    except Exception as exc:
        print(
            f"[error] Could not fetch or parse PIB RSS feed ({exc}). "
            "Preserving existing data.json unchanged.",
            file=sys.stderr,
        )
        # Keep existing data intact; exit 0 so scheduled workflow doesn't fail noisily
        return 0

    print(f"Parsed {len(rss_items)} item(s) from RSS feed.")

    # Decide which items need detail enrichment (new items or missing metadata)
    to_enrich: list[tuple[str, dict[str, Any]]] = []
    for item in rss_items:
        key = canonical_key(item["link"])
        cached = store.get(key)
        needs_details = (
            cached is None
            or not cached.get("ministry")
            or not cached.get("summary")
            or cached.get("date_source") != "pib"
        )
        if needs_details:
            to_enrich.append((key, item))
        else:
            store[key] = merge_item(cached, item, now_iso)

    if to_enrich:
        print(f"Enriching {len(to_enrich)} new/incomplete release(s) from PIB pages...")
        with concurrent.futures.ThreadPoolExecutor(max_workers=MAX_WORKERS) as pool:
            future_map = {
                pool.submit(fetch_release_details, item["link"]): (key, item)
                for key, item in to_enrich
            }
            for future in concurrent.futures.as_completed(future_map):
                key, item = future_map[future]
                try:
                    details = future.result()
                except Exception as exc:
                    print(f"  [warn] Detail fetch error for {item['link']}: {exc}", file=sys.stderr)
                    details = {}
                enriched = {**item, **details}
                store[key] = merge_item(store.get(key), enriched, now_iso)

    # Retain only items published within the last 48 hours
    kept_items: list[dict[str, Any]] = []
    removed_count = 0
    for item in store.values():
        if not item.get("title") or not item.get("link"):
            continue
        pub_dt = parse_iso_datetime(item.get("published_at"))
        if pub_dt is None:
            # Keep if date is unexpectedly missing and stamp now so it ages out after 48h
            pub_dt = now_utc
            item["published_at"] = now_iso
            item["date_source"] = "fetched"
        if pub_dt >= cutoff_utc:
            kept_items.append(
                {
                    "title": item["title"],
                    "link": normalize_link(item["link"]),
                    "ministry": item.get("ministry", ""),
                    "summary": item.get("summary", ""),
                    "published_at": pub_dt.isoformat(),
                    "date_source": item.get("date_source", "pib"),
                }
            )
        else:
            removed_count += 1

    # Reverse-chronological sort (newest releases first)
    kept_items.sort(
        key=lambda x: parse_iso_datetime(x.get("published_at")) or datetime.min.replace(tzinfo=timezone.utc),
        reverse=True,
    )

    payload = {
        "last_updated": now_iso,
        "source": RSS_URL,
        "window_hours": RETENTION_HOURS,
        "count": len(kept_items),
        "items": kept_items,
    }

    save_data_atomically(DATA_FILE, payload)
    print(
        f"Saved {len(kept_items)} release(s) to {DATA_FILE.name} "
        f"(pruned {removed_count} older than {RETENTION_HOURS}h)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
