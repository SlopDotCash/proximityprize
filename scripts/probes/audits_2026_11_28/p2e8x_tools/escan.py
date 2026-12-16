#!/usr/bin/env python3
"""Transitive in-repo import closure of Lean modules + scan for proof-escape tokens
(comments and strings stripped). Usage: escan.py ROOT Module [Module ...]
env LIST=1 prints module list."""
import os, re, sys
if len(sys.argv) < 3:
    sys.exit("usage: escan.py ROOT Module [Module ...]")
root = sys.argv[1]
mods = sys.argv[2:]
imp_re = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»]+)', re.M)
def strip_comments(s):
    out=[];i=0;depth=0;n=len(s)
    while i<n:
        if s.startswith('/-',i):
            depth+=1;i+=2;continue
        if depth>0 and s.startswith('-/',i):
            depth-=1;i+=2;continue
        if depth>0:
            if s[i]=='\n': out.append('\n')
            i+=1;continue
        if s.startswith('--',i):
            j=s.find('\n',i)
            if j<0: break
            i=j;continue
        if s[i]=='"':
            j=i+1
            while j<n and s[j]!='"':
                if s[j]=='\\': j+=1
                j+=1
            out.append('""');i=j+1;continue
        out.append(s[i]);i+=1
    return ''.join(out)
def path_of(m):
    p = os.path.join(root, *m.split('.')) + '.lean'
    if not os.path.isfile(p):
        return None
    base = os.path.realpath(root)
    if os.path.commonpath([base, os.path.realpath(p)]) != base:
        sys.exit(f"module outside ROOT: {m}")
    return p
# Refuse a scan that cannot see anything: no modules, a missing root,
# or a target module with no file all printed "total hits: 0" and
# exited 0, indistinguishable from a clean audit.  Imported modules
# may still be external; only the named targets must exist.  A target
# with empty or dot-dot segments would also escape ROOT.
if len(set(mods)) != len(mods):
    sys.exit("usage: escan.py ROOT Module [Module ...]")
if not os.path.isdir(root):
    sys.exit(f"ROOT is not a directory: {root}")
for m in mods:
    if not re.fullmatch(r'[A-Za-z0-9_«»]+(\.[A-Za-z0-9_«»]+)*', m):
        sys.exit(f"invalid module name: {m!r}")
    if path_of(m) is None:
        sys.exit(f"target module not found under ROOT: {m}")
seen = {}
texts = {}
stack = list(mods)
ext = set()
while stack:
    m = stack.pop()
    if m in seen: continue
    p = path_of(m)
    if p is None:
        ext.add(m); seen[m] = None; continue
    seen[m] = p
    try:
        with open(p, encoding="utf-8") as source:
            txt = texts[m] = strip_comments(source.read())
    except (OSError, UnicodeError) as error:
        sys.exit(f"cannot read {p}: {error}")
    for im in imp_re.findall(txt):
        stack.append(im)
internal = {m: p for m, p in seen.items() if p}
print(f"internal modules: {len(internal)}; external: {len(ext)} pkgs {sorted(set(e.split('.')[0] for e in ext))}")
tok = re.compile(r'\b(sorry|admit|native_decide|sorryAx|ofReduceBool|trustCompiler|implemented_by|extern|skipKernelTC)\b|^\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+)*axiom\b|\bunsafe\s+def\b|^\s*opaque\b|set_option\s+debug', re.M)
hits = 0
for m, p in sorted(internal.items()):
    txt = texts[m]
    lines = txt.splitlines()
    for lm in tok.finditer(txt):
        line = txt.count('\n', 0, lm.start()) + 1
        print(f"HIT {os.path.relpath(p, root)}:{line}: {lines[line-1].strip()[:160]}")
        hits += 1
print("total hits:", hits)
if os.environ.get('LIST'):
    for m in sorted(internal): print('MOD', m)
