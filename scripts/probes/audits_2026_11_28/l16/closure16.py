
import sys as _sys

if len(_sys.argv) < 2:
    _sys.exit("usage: closure16.py ROOT [START...]")

import re, sys, os
root = sys.argv[1]
start = sys.argv[2:]
seen = set(); order=[]
def path(mod):
    return os.path.join(root, mod.replace('.', '/') + '.lean')
stack = list(start)
while stack:
    m = stack.pop()
    if m in seen: continue
    seen.add(m)
    p = path(m)
    if not os.path.exists(p):
        continue
    order.append(m)
    txt = open(p, encoding='utf-8').read()
    for im in re.findall(r'^(?:public\s+)?import\s+(\S+)', txt, re.M):
        if im.startswith('ArkLib'):
            stack.append(im)
bad = []
pat = re.compile(r'\bsorry\b|\badmit\b|native_decide|^\s*axiom\s|^\s*(?:private\s+)?axiom\s|implemented_by|@\[extern', re.M)
for m in order:
    txt = open(path(m), encoding='utf-8').read()
    # strip comments roughly
    t2 = re.sub(r'/-.*?-/', '', txt, flags=re.S)
    t2 = re.sub(r'--.*', '', t2)
    hits = pat.findall(t2)
    if hits:
        bad.append((m, sorted(set(hits))))
print('modules in ArkLib closure:', len(order))
for b in bad: print('HIT', b)
