#!/usr/bin/env python3
"""Find an import path from module A to module B (BFS). Usage: importpath.py ROOT A B"""
import os, re, sys
from collections import deque
root, A, B = sys.argv[1:4]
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
    print("no path"); sys.exit()
path = []
m = B
while m: path.append(m); m = prev[m]
print("\n".join(reversed(path)))
