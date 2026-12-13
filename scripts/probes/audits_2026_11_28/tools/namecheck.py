#!/usr/bin/env python3
"""Heuristic static check: list qualified identifiers (Ns.name) used in a Lean file whose last
component is not declared (theorem/lemma/def/abbrev/alias/instance/structure field) anywhere in
Mathlib, Lean core, Batteries or ArkLib sources.  Only a hint list; Lean is the judge.

Usage: namecheck.py FILE [ARKLIB_DIR]
Declaration roots are resolved from this checkout (.lake/packages) and the
user's elan toolchains (override with NAMECHECK_ROOTS, os.pathsep-separated);
the declaration-name cache lives in the system temp directory, keyed to the
resolved roots and which of them exist (override with NAMECHECK_CACHE)."""
import glob, hashlib, os, re, sys, subprocess, tempfile
if not 2 <= len(sys.argv) <= 3:
    sys.exit("usage: namecheck.py FILE [ARKLIB_DIR]")
_repo = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                     "..", "..", "..", ".."))
if os.environ.get("NAMECHECK_ROOTS"):
    roots = os.environ["NAMECHECK_ROOTS"].split(os.pathsep)
else:
    roots = [os.path.join(_repo, ".lake", "packages", "mathlib", "Mathlib"),
             os.path.join(_repo, ".lake", "packages", "batteries", "Batteries")]
    for _tc in sorted(glob.glob(os.path.expanduser(
            os.path.join("~", ".elan", "toolchains", "*", "src", "lean")))):
        roots += [os.path.join(_tc, d) for d in ("Init", "Std", "Lean")]
    roots.append(sys.argv[2] if len(sys.argv) > 2 else os.path.join(_repo, "ArkLib"))
_existing = [r for r in roots if os.path.isdir(r)]
_key = hashlib.sha256("\n".join(
    f"{r}\t{os.path.isdir(r)}\t{os.path.getmtime(r) if os.path.isdir(r) else ''}"
    for r in roots).encode()).hexdigest()[:16]
cache = os.environ.get("NAMECHECK_CACHE") or os.path.join(
    tempfile.gettempdir(), f"proximityprize-declnames-{_key}.txt")
if not os.path.exists(cache):
    if not _existing:
        sys.exit("namecheck: no declaration roots found (fetch the .lake "
                 "dependencies or install an elan toolchain first); "
                 "refusing to build an empty cache")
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
