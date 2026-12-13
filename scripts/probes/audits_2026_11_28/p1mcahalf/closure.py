
import sys as _sys

if len(_sys.argv) < 2:
    _sys.exit("usage: closure.py ROOT [TARGET...]")

import sys, os, re
ROOT = sys.argv[1]
targets = sys.argv[2:]
imp_re = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»]+)')
def path_of(mod):
    p = os.path.join(ROOT, *mod.split('.')) + '.lean'
    return p if os.path.exists(p) else None
def imports(path):
    res = []
    with open(path, encoding='utf-8') as fh:
        in_comment = 0
        for line in fh:
            s = line.strip()
            if in_comment:
                in_comment += s.count('/-') - s.count('-/')
                continue
            if s.startswith('/-'):
                in_comment += s.count('/-') - s.count('-/')
                continue
            if s == '' or s.startswith('--') or s == 'module' or s.startswith('prelude'):
                continue
            m = imp_re.match(line)
            if m:
                res.append(m.group(1)); continue
            break
    return res
seen = {}
external = set()
stack = list(targets)
while stack:
    mod = stack.pop()
    if mod in seen: continue
    p = path_of(mod)
    if p is None:
        external.add(mod.split('.')[0]); seen[mod] = None; continue
    seen[mod] = p
    for m in imports(p):
        if m not in seen: stack.append(m)
local = sorted(k for k,v in seen.items() if v)
print("LOCAL", len(local), "EXTERNAL_ROOTS", sorted(external), file=sys.stderr)
out = os.environ.get('OUT')
if out:
    with open(out,'w') as fo:
        for k in local: fo.write(seen[k]+'\n')
