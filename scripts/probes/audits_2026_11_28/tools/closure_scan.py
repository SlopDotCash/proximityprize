
import sys as _sys

if len(_sys.argv) < 2:
    _sys.exit("usage: closure_scan.py ROOT [TARGET...]")

import os, re, sys
ROOT = sys.argv[1]
targets = sys.argv[2:]
imp_re = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»]+)', re.M)
def path_of(mod):
    return os.path.join(ROOT, *mod.split('.')) + '.lean'
seen = {}
stack = list(targets)
missing = set()
while stack:
    m = stack.pop()
    if m in seen: continue
    p = path_of(m)
    if not os.path.exists(p):
        if not (m.startswith('Mathlib') or m.startswith('Lean') or m.startswith('Std') or m.startswith('Batteries') or m.startswith('Init') or m.startswith('Aesop') or m.startswith('Qq') or m.startswith('Plausible') or m.startswith('ProofWidgets') or m.startswith('CompPoly') or m.startswith('VCVio') or m.startswith('LeanSearchClient') or m.startswith('ImportGraph') or m.startswith('ToMathlib') ):
            missing.add(m)
        seen[m] = None
        continue
    src = open(p, encoding='utf-8').read()
    seen[m] = p
    # only header imports: lines before first non-import non-comment code; simple approach: all import lines
    for im in imp_re.findall(src):
        stack.append(im)
files = sorted(v for v in seen.values() if v)
print("local files in closure:", len(files))
print("missing non-library modules:", sorted(missing))
# scan
tok = re.compile(r'\b(sorry|admit|native_decide|implemented_by|extern|ofReduceBool|decide\s*\+\s*native|Lean\.ofReduceBool)\b')
axdecl = re.compile(r'^\s*(?:private\s+|protected\s+)?(?:noncomputable\s+)?axiom\s+', re.M)
def strip_comments(s):
    # remove block comments (nested) and line comments
    out=[];i=0;depth=0;n=len(s)
    while i<n:
        if s.startswith('/-',i):
            depth+=1;i+=2;continue
        if depth>0 and s.startswith('-/',i):
            depth-=1;i+=2;continue
        if depth>0:
            i+=1;continue
        if s.startswith('--',i):
            j=s.find('\n',i)
            if j<0: break
            i=j;continue
        out.append(s[i]);i+=1
    return ''.join(out)
hits=[]
for f in files:
    s=strip_comments(open(f,encoding='utf-8').read())
    for mm in tok.finditer(s):
        line=s[:mm.start()].count('\n')+1
        hits.append((f,mm.group(0),line))
    for mm in axdecl.finditer(s):
        line=s[:mm.start()].count('\n')+1
        hits.append((f,'axiom-decl',line))
for h in hits: print("HIT", os.path.relpath(h[0],ROOT), h[1], h[2])
print("total hits:", len(hits))
if '--list' in os.environ.get('CLOSURE_FLAGS',''):
    for f in files: print(os.path.relpath(f,ROOT))
