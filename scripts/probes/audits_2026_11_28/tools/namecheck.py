#!/usr/bin/env python3
"""Heuristic static check: list qualified identifiers (Ns.name) used in a Lean file whose last
component is not declared (theorem/lemma/def/abbrev/alias/instance/structure field) anywhere in
Mathlib, Lean core, Batteries or ArkLib sources.  Only a hint list; Lean is the judge."""
import os, re, sys, subprocess
roots = ['/home/shaw/Work/proximityprize/.lake/packages/mathlib/Mathlib',
         '/home/shaw/Work/proximityprize/.lake/packages/batteries/Batteries',
         '/home/shaw/.elan/toolchains/leanprover--lean4---v4.35.0/src/lean/Init',
         '/home/shaw/.elan/toolchains/leanprover--lean4---v4.35.0/src/lean/Std',
         '/home/shaw/.elan/toolchains/leanprover--lean4---v4.35.0/src/lean/Lean',
         sys.argv[2] if len(sys.argv) > 2 else '/tmp/claude-1000/-home-shaw-Work-proximityprize/9f99de5c-9ef9-41ce-a1ab-8576d47d5ad2/scratchpad/wt/ArkLib']
cache = '/tmp/claude-1000/-home-shaw-Work-proximityprize/9f99de5c-9ef9-41ce-a1ab-8576d47d5ad2/scratchpad/audit/tools/declnames.txt'
if not os.path.exists(cache):
    names = set()
    decl = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|public|scoped|local|partial|unsafe)\s+)*'
                      r'(?:theorem|lemma|def|abbrev|alias|instance|structure|class|inductive|opaque|axiom|irreducible_def)\s+([^\s:({\[]+)')
    field = re.compile(r'^\s+([a-zA-Z_][\w\'!?₀-₉]*)\s*:')
    for r in roots:
        for dp, dn, fn in os.walk(r):
            for f in fn:
                if not f.endswith('.lean'): continue
                try:
                    for line in open(os.path.join(dp, f), errors='ignore'):
                        m = decl.match(line)
                        if m:
                            nm = m.group(1)
                            names.add(nm.split('.')[-1])
                            if nm.startswith('_root_.'): names.add(nm[7:].split('.')[-1])
                        m2 = re.match(r'^\s*\|\s*([a-zA-Z_][\w\']*)', line)
                        if m2: names.add(m2.group(1))
                        m3 = field.match(line)
                        if m3: names.add(m3.group(1))
                except Exception:
                    pass
    open(cache, 'w').write('\n'.join(sorted(names)))
names = set(open(cache).read().split('\n'))
src = open(sys.argv[1]).read()
# strip comments roughly
src_nc = re.sub(r'/-.*?-/', '', src, flags=re.S)
src_nc = re.sub(r'--[^\n]*', '', src_nc)
local = set(re.findall(r'(?:theorem|lemma|def|abbrev|structure)\s+([^\s:({\[]+)', src_nc))
local = {n.split('.')[-1] for n in local}
ids = set(re.findall(r'\b((?:[A-Z][\w]*\.)+[a-z_][\w\'₀-₉]*)', src_nc))
missing = []
for i in sorted(ids):
    last = i.split('.')[-1]
    if last in names or last in local: continue
    v = last
    for a, b in [('sum', 'prod'), ('add', 'mul'), ('zero', 'one'), ('neg', 'inv'), ('sub', 'div'),
                 ('nsmul', 'pow'), ('smul', 'pow'), ('Add', 'Mul'), ('Sum', 'Prod')]:
        v = v.replace(a, b)
    if v in names: continue
    missing.append(i)
print('\n'.join(missing))
