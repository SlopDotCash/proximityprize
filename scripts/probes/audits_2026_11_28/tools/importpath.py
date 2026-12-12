#!/usr/bin/env python3
"""Find an import path from module A to module B (BFS). Usage: importpath.py ROOT A B"""
import os, re, sys
from collections import deque
if len(sys.argv) != 4:
    sys.exit("usage: importpath.py ROOT A B")
root, A, B = sys.argv[1:4]
if not os.path.isdir(root):
    sys.exit(f"root is not a directory: {root}")
for m in (A, B):
    if not m or any(not seg or seg in (".", "..") for seg in m.split(".")):
        sys.exit(f"invalid module name: {m!r}")
if not os.path.isfile(os.path.join(root, *A.split(".")) + ".lean"):
    sys.exit(f"source module not found under root: {A}")
imp_re = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»]+)', re.M)
def strip(s):
    s = re.sub(r'/-.*?-/', '', s, flags=re.S)
    return s
def imports(m):
    p = os.path.join(root, *m.split('.')) + '.lean'
    if not os.path.exists(p): return []
    return imp_re.findall(strip(open(p, encoding='utf-8').read()))
prev = {A: None}
q = deque([A])
while q:
    m = q.popleft()
    if m == B: break
    for im in imports(m):
        if im not in prev:
            prev[im] = m; q.append(im)
if B not in prev:
    print("no path"); sys.exit(1)
path = []
m = B
while m: path.append(m); m = prev[m]
print("\n".join(reversed(path)))
