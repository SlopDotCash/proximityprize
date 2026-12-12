#!/usr/bin/env python3
"""Rename identifiers containing a combining tilde (U+0303), which Lean's lexer rejects:
'X̃' -> 'Xtl' in code only (comments and docstrings untouched)."""
import os, sys
if len(sys.argv) != 2:
    sys.exit("usage: detilde.py FILE")
p = sys.argv[1]
if not os.path.isfile(p):
    sys.exit(f"not a file: {p}")
try:
    if os.path.islink(p) or os.stat(p).st_nlink > 1 or os.path.samefile(p, __file__):
        sys.exit(f"refusing an alias or the renamer itself: {p}")
    with open(p, encoding="utf-8", newline="") as source:
        s = source.read()
except (OSError, UnicodeError) as error:
    sys.exit(f"cannot read {p}: {error}")
out = []
i, n = 0, len(s)
depth = 0
while i < n:
    if s.startswith('/-', i):
        depth += 1; out.append(s[i:i+2]); i += 2; continue
    if depth > 0:
        if s.startswith('-/', i):
            depth -= 1; out.append('-/'); i += 2; continue
        out.append(s[i]); i += 1; continue
    if s.startswith('--', i):
        j = s.find('\n', i)
        j = n if j < 0 else j
        out.append(s[i:j]); i = j; continue
    if s[i] == '"':
        j = i + 1
        while j < n and s[j] != '"':
            j += 2 if s[j] == '\\' else 1
        out.append(s[i:j+1]); i = j + 1; continue
    if i + 1 < n and s[i+1] == '̃':
        out.append(s[i] + 'tl'); i += 2; continue
    if s[i] == '̃':
        out.append('tl'); i += 1; continue
    out.append(s[i]); i += 1
r = ''.join(out)
if s != r:
    try:
        with open(p, "w", encoding="utf-8", newline="") as target:
            target.write(r)
    except OSError as error:
        sys.exit(f"cannot write {p}: {error}")
print('done', p)
