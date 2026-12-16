"""Merge the per-process outputs of twofull_ramified.py (n, tmin, nproc) and print, per degree m,
the third-fibre sizes found (profile (m, m-1, |A3|) with one double grid root in the second fibre).

usage: python3 summarize_ramified.py n tmin nproc
"""
import sys, json
from collections import defaultdict

if len(sys.argv) != 4:
    sys.exit("usage: summarize_ramified.py n tmin nproc")
if not all(x.isascii() and x.isdigit() for x in sys.argv[1:4]):
    sys.exit("usage: summarize_ramified.py n tmin nproc")
try:
    n, tmin, nproc = map(int, sys.argv[1:4])
except ValueError:
    sys.exit("n, tmin and nproc must be integers")
if n < 2 or n & (n - 1):
    sys.exit("n must be a power of two >= 2")
if tmin < 0:
    sys.exit("tmin must be non-negative")
if nproc < 1:
    sys.exit("nproc must be positive: zero parts is an empty census, not a result")
from pathlib import Path

by_m = defaultdict(dict)
stats = []
seen_parts = set()
for p in range(nproc):
    part = Path(f"ramified_n{n}_t{tmin}_p{p}of{nproc}.json")
    # The census writer omits the process suffix in a single-process run.
    if nproc == 1 and not part.exists():
        part = Path(f"ramified_n{n}_t{tmin}.json")
    if not part.is_file():
        sys.exit(f"missing census part: {part}")
    try:
        info = part.stat()
        identity = (info.st_dev, info.st_ino)
        if identity in seen_parts:
            sys.exit(f"duplicate census part: {part}")
        seen_parts.add(identity)
        d = json.loads(part.read_text(encoding="utf-8"))
    except (OSError, ValueError, RecursionError) as error:
        sys.exit(f"cannot read {part}: {error}")
    summary = d.get("stats") if isinstance(d, dict) else None
    if not isinstance(summary, dict) or any(
            type(summary.get(k)) is not int or summary[k] < 0
            for k in ("leaves", "tern", "extended")):
        sys.exit(f"{part}: expected non-negative census counters")
    stats.append(summary)
    for m, lst in d.items():
        if m == "stats":
            continue
        if not m.isdecimal() or len(m) > len(str(n)) or not 1 <= int(m) <= n or not isinstance(lst, list):
            sys.exit(f"{part}: invalid census degree or list: {m!r}")
        for row in lst:
            if (not isinstance(row, list) or len(row) != 2 or type(row[0]) is not int
                    or not tmin <= row[0] <= n or not isinstance(row[1], list)):
                sys.exit(f"{part}: invalid degree-{m} census entry")
            c, key = row[0], json.dumps(row[1])
            if by_m[int(m)].setdefault(key, c) != c:
                sys.exit(f"{part}: conflicting sizes for the same degree-{m} configuration")
print(f"ramified census on mu_{n}, |A3| >= {tmin}: parts {nproc}; leaves {sum(s['leaves'] for s in stats)}, "
      f"ramified vectors {sum(s['tern'] for s in stats)}, extended {sum(s['extended'] for s in stats)}")
if not by_m:
    print("  no ramified configuration with |A3| >=", tmin)
for m in sorted(by_m):
    cs = sorted(set(by_m[m].values()), reverse=True)
    print(f"  m={m}: |A3| values {cs}, classes {len(by_m[m])}, r = 2m - 1 + |A3| max {2*m - 1 + cs[0]}")
