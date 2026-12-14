#!/usr/bin/env python3
"""Heuristic static check: list qualified identifiers (Ns.name) used in a Lean file whose last
component is not declared (theorem/lemma/def/abbrev/alias/instance/structure field) anywhere in
Mathlib, Lean core, Batteries or ArkLib sources.  Only a hint list; Lean is the judge.

Usage: namecheck.py FILE [ARKLIB_DIR]
Declaration roots are resolved from this checkout (.lake/packages) and the
user's elan toolchains (override with NAMECHECK_ROOTS, os.pathsep-separated);
the declaration-name cache lives in the system temp directory, keyed to the
resolved roots and which of them exist (override with NAMECHECK_CACHE)."""
import glob, hashlib, os, re, sys, tempfile
if not 2 <= len(sys.argv) <= 3:
    sys.exit("usage: namecheck.py FILE [ARKLIB_DIR]")
try:
    with open(sys.argv[1], encoding="utf-8") as source:
        src = source.read()
except (OSError, UnicodeError) as error:
    sys.exit(f"namecheck: cannot read {sys.argv[1]}: {error}")

_repo = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                     "..", "..", "..", ".."))
_named_roots = []
if os.environ.get("NAMECHECK_ROOTS"):
    roots = os.environ["NAMECHECK_ROOTS"].split(os.pathsep)
    _named_roots = list(roots)
else:
    roots = [os.path.join(_repo, ".lake", "packages", "mathlib", "Mathlib"),
             os.path.join(_repo, ".lake", "packages", "batteries", "Batteries")]
    for _tc in sorted(glob.glob(os.path.expanduser(
            os.path.join("~", ".elan", "toolchains", "*", "src", "lean")))):
        roots += [os.path.join(_tc, d) for d in ("Init", "Std", "Lean")]
    roots.append(sys.argv[2] if len(sys.argv) > 2 else os.path.join(_repo, "ArkLib"))
    if len(sys.argv) > 2:
        _named_roots.append(sys.argv[2])
# A root the caller named (ARKLIB_DIR or NAMECHECK_ROOTS) that is not a
# directory must refuse, not silently drop out of the scan: a typo'd path
# otherwise reports every ArkLib declaration as missing (or, for a stale
# cache key, builds a cache without it) and still exits 0, which reads as
# a completed check. Roots discovered from the checkout/toolchains may
# legitimately be absent and stay optional.
_missing_named = [r for r in _named_roots if not os.path.isdir(r)]
if _missing_named:
    reason = "no declaration roots found; " if len(_missing_named) == len(roots) else ""
    sys.exit(f"namecheck: {reason}named declaration root is not a directory: "
             + ", ".join(_missing_named))
_existing = [r for r in roots if os.path.isdir(r)]
_key = hashlib.sha256("\n".join(
    f"{r}\t{os.path.isdir(r)}\t{os.path.getmtime(r) if os.path.isdir(r) else ''}"
    for r in roots).encode()).hexdigest()[:16]
cache = os.environ.get("NAMECHECK_CACHE") or os.path.join(
    tempfile.gettempdir(), f"proximityprize-declnames-{_key}.txt")
def _cache_usable(path):
    # An empty cache (a crashed or interrupted write) is not an
    # authoritative empty name set: reading it reports every identifier
    # as missing. Rebuild instead.
    try:
        return os.path.isfile(path) and os.path.getsize(path) > 0
    except OSError:
        return False
if not _cache_usable(cache):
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
    # Write through a sibling temp file and rename, so a concurrent run
    # never reads a half-written cache.
    tmp_path = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w", encoding="utf-8", dir=os.path.dirname(os.path.abspath(cache)),
            prefix=".namecheck-", delete=False,
        ) as tmp:
            tmp_path = tmp.name
            tmp.write('\n'.join(sorted(names)))
        os.replace(tmp_path, cache)
        tmp_path = None
    except OSError as error:
        sys.exit(f"namecheck: cannot write cache {cache}: {error}")
    finally:
        if tmp_path is not None:
            try:
                os.unlink(tmp_path)
            except FileNotFoundError:
                pass
try:
    with open(cache, encoding="utf-8") as cached:
        names = set(cached.read().splitlines())
except (OSError, UnicodeError) as error:
    sys.exit(f"namecheck: cannot read cache {cache}: {error}")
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
