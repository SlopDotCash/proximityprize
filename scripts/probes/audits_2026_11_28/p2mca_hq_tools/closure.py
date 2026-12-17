
import sys as _sys

if len(_sys.argv) < 2:
    _sys.exit("usage: closure.py ROOT [TARGET...]")

import os, re, sys
ROOT = sys.argv[1]
targets = sys.argv[2:]
imp_re = re.compile(r'^\s*(?:public\s+)?import\s+(\S+)', re.M)
def path_of(mod):
    p = os.path.join(ROOT, *mod.split('.')) + '.lean'
    return p if os.path.exists(p) else None
seen = {}
stack = list(targets)
while stack:
    m = stack.pop()
    if m in seen: continue
    p = path_of(m)
    seen[m] = p
    if p is None: continue
    src = open(p, encoding='utf-8').read()
    for mm in imp_re.findall(src):
        if mm.startswith('ArkLib') or mm.startswith('CompPoly'):
            stack.append(mm)
local = {m:p for m,p in seen.items() if p}
print("modules in closure (local):", len(local))
bad = re.compile(r'(\bsorry\b|\badmit\b|native_decide|^\s*(?:private\s+|protected\s+)?axiom\s|implemented_by|@\[extern)', re.M)
def strip_comments(s):
    s = re.sub(r'/-.*?-/', '', s, flags=re.S)
    s = re.sub(r'--[^\n]*', '', s)
    return s
hits = 0
for m,p in sorted(local.items()):
    src = strip_comments(open(p, encoding='utf-8').read())
    for mt in bad.finditer(src):
        line = src[:mt.start()].count('\n')+1
        print("HIT", p.replace(ROOT+'/',''), mt.group(0).strip(), "(stripped-line", line, ")")
        hits += 1
print("total hits", hits)
missing = [m for m,p in seen.items() if p is None and m.startswith('ArkLib')]
print("missing ArkLib modules:", missing[:20])
