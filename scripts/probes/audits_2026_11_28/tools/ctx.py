
import sys as _sys

if len(_sys.argv) < 3:
    _sys.exit("usage: ctx.py PATTERN WIDTH [FILE...]")

import sys, re, os
# usage: ctx.py PATTERN WIDTH FILE...
try:
    pat = re.compile(sys.argv[1])
except re.error:
    _sys.exit("usage: ctx.py PATTERN WIDTH [FILE...]")
if not all(x.isascii() and x.isdigit() for x in sys.argv[2:2+1]):
    _sys.exit("usage: ctx.py PATTERN WIDTH [FILE...]")
try:
    w = int(sys.argv[2])
except ValueError:
    _sys.exit("usage: ctx.py PATTERN WIDTH [FILE...]")
if w < 0:
    _sys.exit("usage: ctx.py PATTERN WIDTH [FILE...]")
for f in sys.argv[3:]:
    if os.path.isdir(f):
        continue
    try:
        with open(f, encoding='utf-8', errors='replace'):
            pass
    except OSError as e:
        _sys.exit(f"ctx.py: cannot read {f}: {e.strerror or e}\nusage: ctx.py PATTERN WIDTH [FILE...]")
for f in sys.argv[3:]:
    try:
        with open(f, encoding='utf-8', errors='replace') as fh:
            for i, line in enumerate(fh, 1):
                for m in pat.finditer(line):
                    s = max(0, m.start()-w); e = min(len(line), m.end()+w)
                    print(f"{f}:{i}:[{m.start()}] ...{line[s:e].strip()}...")
    except IsADirectoryError:
        pass
