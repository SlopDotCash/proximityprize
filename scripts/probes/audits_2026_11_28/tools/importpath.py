#!/usr/bin/env python3
"""Find an import path from module A to module B (BFS). Usage: importpath.py ROOT A B"""
import os, sys
from audit_sources import imported_modules, module_name, source_path
from collections import deque
if len(sys.argv) != 4:
    sys.exit("usage: importpath.py ROOT A B")
root, A, B = sys.argv[1:4]
if not os.path.isdir(root):
    sys.exit(f"root is not a directory: {root}")
A, B = module_name(A), module_name(B)
if not source_path(root, A).is_file() or not source_path(root, B).is_file():
    sys.exit("usage: importpath.py ROOT A B (both modules must exist under ROOT)")
prev = {A: None}
q = deque([A])
while q:
    m = q.popleft()
    if m == B: break
    for im in imported_modules(source_path(root, m)):
        if im not in prev:
            prev[im] = m; q.append(im)
if B not in prev:
    print("no path"); sys.exit(1)
path = []
m = B
while m: path.append(m); m = prev[m]
print("\n".join(reversed(path)))
