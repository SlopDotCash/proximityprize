
import sys as _sys

if len(_sys.argv) < 2 or (__name__ == "__main__" and len(_sys.argv) > 2):
    _sys.exit("usage: scan2.py LISTFILE")

import sys, re, os
TOK = re.compile(r'\b(sorry|admit|axiom|native_decide|stop|exact\?|apply\?|decide +native|Lean\.Elab\.Tactic\.evalNativeDecide|implemented_by|extern|skipKernelTC|ofReduceBool|reduceBool|trustCompiler|addDecl|addDeclCore|sorryAx|debug\.skipKernelTC|Lean\.ofReduceBool|unsafe)\b')
def strip(src):
    out = []; i = 0; n = len(src); depth = 0
    while i < n:
        if depth == 0 and src.startswith('--', i):
            j = src.find('\n', i); i = n if j < 0 else j; continue
        if src.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth > 0 and src.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth > 0:
            if src[i] == '\n': out.append('\n')
            i += 1; continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                if src[j] == '\\': j += 1
                j += 1
            out.append('""'); i = j + 1; continue
        out.append(src[i]); i += 1
    return ''.join(out)
try:
    with open(sys.argv[1], encoding='utf-8') as _listing:
        files = [l.strip() for l in _listing if l.strip()]
except OSError as _error:
    sys.exit(f"usage: scan2.py LISTFILE (cannot read {sys.argv[1]}: {_error})")
if not files or any(not os.path.isfile(_listed) for _listed in files):
    sys.exit("usage: scan2.py LISTFILE (list must name existing files)")
hits = {}
for f in files:
    s = strip(open(f, encoding='utf-8').read())
    for ln, line in enumerate(s.split('\n'), 1):
        for m in TOK.finditer(line):
            hits.setdefault(m.group(1), []).append((f, ln, line.strip()[:160]))
print("files scanned:", len(files))
for k, v in sorted(hits.items()):
    print(f"== {k}: {len(v)}")
    for f, ln, line in v[:40]:
        print(f"   {f}:{ln}: {line}")
