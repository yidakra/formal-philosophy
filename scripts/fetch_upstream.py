"""Fetch the pinned upstream archives, verify their SHA-256 and unpack them under upstream/.

Usage: python3 scripts/fetch_upstream.py [--only ID ...] [--cache DIR]

Archives whose checksum differs from provenance/upstream.lock.json are rejected and nothing
is unpacked. Members with absolute paths, '..' components, links or device files are refused.
Standard library only.
"""
import argparse
import hashlib
import json
import shutil
import sys
import tarfile
import urllib.request
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / 'provenance' / 'upstream.lock.json'
USER_AGENT = 'formal-philosophy-pilot/0.1 (research reproduction script)'


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def check_members(tar):
    for m in tar.getmembers():
        p = PurePosixPath(m.name)
        if p.is_absolute() or '..' in p.parts:
            raise ValueError(f'unsafe path in archive: {m.name}')
        if not (m.isfile() or m.isdir()):
            raise ValueError(f'refusing non-regular member: {m.name}')


def download(url, dest):
    req = urllib.request.Request(url, headers={'User-Agent': USER_AGENT})
    tmp = dest.with_suffix(dest.suffix + '.part')
    with urllib.request.urlopen(req, timeout=300) as r, open(tmp, 'wb') as f:
        shutil.copyfileobj(r, f)
    tmp.replace(dest)


def fetch(src, cache):
    archive = cache / src['archive_name']
    if not archive.exists():
        print(f'downloading {src["archive_url"]}')
        download(src['archive_url'], archive)
    digest = sha256(archive)
    if digest != src['sha256']:
        raise SystemExit(f'{src["id"]}: sha256 mismatch\n  expected {src["sha256"]}\n  got      {digest}')
    target = ROOT / src['extract_to']
    if target.exists():
        print(f'{src["id"]}: verified; {target.relative_to(ROOT)} already present, left unchanged')
        return
    with tarfile.open(archive, 'r:gz') as tar:
        check_members(tar)
        target.mkdir(parents=True)
        tar.extractall(target, **({'filter': 'data'} if hasattr(tarfile, 'data_filter') else {}))
    (target / '.upstream-sha256').write_text(digest + '\n')
    print(f'{src["id"]}: verified and unpacked to {target.relative_to(ROOT)}')


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('--only', nargs='*', help='source ids to fetch (default: all)')
    ap.add_argument('--cache', type=Path, default=ROOT / 'upstream' / 'archives')
    args = ap.parse_args(argv)
    lock = json.loads(LOCK.read_text(encoding='utf-8'))
    args.cache.mkdir(parents=True, exist_ok=True)
    for src in lock['sources']:
        if args.only and src['id'] not in args.only:
            continue
        fetch(src, args.cache)
    return 0


if __name__ == '__main__':
    sys.exit(main())
