#!/usr/bin/env python3
"""Scan the transitive ArkLib import closure of given Lean modules for sorry/admit/axiom/native_decide."""

import sys as _sys

if len(_sys.argv) < 2:
    _sys.exit("usage: closure_scan.py ROOT [MODULE...]")

import re, sys
from pathlib import Path
ROOT = Path(sys.argv[1])
mods = sys.argv[2:]
if not ROOT.is_dir() or not mods or any(not _module.startswith('ArkLib') for _module in mods):
    _sys.exit("usage: closure_scan.py ROOT [MODULE...] (ROOT must be a directory and modules must be ArkLib modules)")
seen = set()
stack = list(mods)
hits = []
imp_re = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)', re.M)
bad_re = re.compile(r'(?<![A-Za-z0-9_])(sorry|admit|native_decide)(?![A-Za-z0-9_])|^\s*(?:private\s+|protected\s+)?axiom\s', re.M)
def strip_comments(s):
    # remove block comments (nested-insensitive approx) and line comments
    out=[];i=0;depth=0
    while i < len(s):
        if s.startswith('/-', i):
            depth+=1;i+=2;continue
        if depth and s.startswith('-/', i):
            depth-=1;i+=2;continue
        if depth:
            i+=1;continue
        if s.startswith('--', i):
            j=s.find('\n', i); i = len(s) if j<0 else j; continue
        out.append(s[i]);i+=1
    return ''.join(out)
while stack:
    m = stack.pop()
    if m in seen: continue
    seen.add(m)
    if not m.startswith('ArkLib'): continue
    p = ROOT / (m.replace('.', '/') + '.lean')
    if not p.exists():
        hits.append((m, 'MISSING FILE')); continue
    txt = p.read_text()
    code = strip_comments(txt)
    for mm in bad_re.finditer(code):
        line = code[:mm.start()].count('\n')+1
        hits.append((m, f'{mm.group(0).strip()} (approx line {line})'))
    for im in imp_re.findall(txt):
        stack.append(im)
ark = sorted(x for x in seen if x.startswith('ArkLib'))
print(f'{len(ark)} ArkLib modules in closure')
for h in hits: print('HIT', h)
