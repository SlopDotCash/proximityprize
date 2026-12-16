
import sys as _sys

if len(_sys.argv) < 3:
    _sys.exit("usage: closure.py ROOT START [TARGET...]")

import os, re, sys
root = sys.argv[1]
start = sys.argv[2]
targets = sys.argv[3:]
def path_of(mod):
    return os.path.join(root, *mod.split('.')) + '.lean'
imp_re = re.compile(r'^\s*(?:public\s+)?import\s+(\S+)', re.M)
if not os.path.isdir(root) or not os.path.isfile(path_of(start)) or len(set(targets)) != len(targets):
    _sys.exit("usage: closure.py ROOT START [TARGET...]")
seen = set(); stack = [start]
while stack:
    m = stack.pop()
    if m in seen: continue
    seen.add(m)
    p = path_of(m)
    if not os.path.exists(p): continue
    src = open(p, encoding='utf-8', errors='replace').read()
    for mm in imp_re.findall(src):
        if mm not in seen: stack.append(mm)
for t in targets:
    print(t, t in seen)
print("total modules reached", len(seen))
