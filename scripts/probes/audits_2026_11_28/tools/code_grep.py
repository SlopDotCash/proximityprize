import sys, re, os
from pathlib import Path
from audit_sources import live_code
if len(sys.argv) != 3:
    sys.exit("usage: code_grep.py PATTERN FILELIST")
try:
    pat = re.compile(sys.argv[1])
except (re.error, OverflowError, RecursionError) as e:
    sys.exit(f"invalid pattern: {e}")
if not os.path.isfile(sys.argv[2]):
    sys.exit(f"not a file: {sys.argv[2]}")
try:
    with open(sys.argv[2], encoding="utf-8") as listing:
        files = [line.strip() for line in listing if line.strip()]
except (OSError, UnicodeError) as error:
    sys.exit(f"cannot read file list: {error}")
if not files:
    sys.exit("file list is empty: nothing to grep")
for f in files:
    if not os.path.isfile(f):
        sys.exit(f"listed file not found: {f}")
for f in files:
    s = live_code(Path(f))
    for ln, line in enumerate(s.split('\n'), 1):
        if pat.search(line):
            print(f"{f}:{ln}: {line.strip()[:200]}")
