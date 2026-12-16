#!/usr/bin/env python3
"""Compute the ArkLib-internal import closure of given modules and scan for
sorry / admit / axiom / native_decide / ofReduceBool / implemented_by / extern / unsafe.
Usage: closure_check.py ROOT Module.Name [Module.Name ...]
"""

import sys as _sys

if len(_sys.argv) < 2:
    _sys.exit("usage: closure_check.py ROOT [START...]")

import sys, re, os
root = sys.argv[1]
starts = sys.argv[2:]
if not os.path.isdir(root) or not starts or len(set(starts)) != len(starts) or any(not os.path.isfile(os.path.join(root, m.replace(".", "/") + ".lean")) for m in starts):
    _sys.exit("usage: closure_check.py ROOT [START...]")
seen = {}
stack = list(starts)
imp = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+([A-Za-z0-9_.]+)', re.M)
while stack:
    m = stack.pop()
    if m in seen:
        continue
    path = os.path.join(root, m.replace('.', '/') + '.lean')
    if not os.path.exists(path):
        seen[m] = None
        continue
    src = open(path, encoding='utf-8', errors='replace').read()
    seen[m] = src
    for x in imp.findall(src):
        if x.startswith('ArkLib') and x not in seen:
            stack.append(x)
local = {m: s for m, s in seen.items() if s is not None}
missing = [m for m, s in seen.items() if s is None and m.startswith('ArkLib')]
print("modules in ArkLib closure:", len(local))
if missing:
    print("missing ArkLib modules (not found as files):", missing)

def strip(s):
    # remove nested block comments crudely (non-greedy, repeated)
    prev = None
    while prev != s:
        prev = s
        s = re.sub(r'/-(?:(?!/-).)*?-/', '', s, flags=re.S)
    s = re.sub(r'--.*', '', s)
    return s

pats = {
    'sorry': r'\bsorry\b',
    'admit': r'\badmit\b',
    'axiom': r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*axiom\s',
    'native_decide': r'native_decide',
    'ofReduceBool': r'ofReduceBool',
    'implemented_by': r'implemented_by',
    'extern': r'@\[extern',
    'unsafe': r'\bunsafe\b',
    'decide+kernel': r'decide\s*\+\s*kernel|Lean\.reduceBool',
    'debug.skipKernelTC': r'skipKernelTC',
}
bad = []
for m, s in sorted(local.items()):
    t = strip(s)
    hits = {k: len(re.findall(p, t, flags=re.M)) for k, p in pats.items()}
    hits = {k: v for k, v in hits.items() if v}
    if hits:
        bad.append((m, hits))
for b in bad:
    print("  ", b)
print("modules with flagged tokens:", len(bad))
if '--list' in os.environ.get('CLOSURE_FLAGS', ''):
    for m in sorted(local):
        print(m)
