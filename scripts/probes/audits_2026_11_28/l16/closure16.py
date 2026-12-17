
import re, sys, os

if len(sys.argv) < 3:
    sys.exit("usage: closure16.py ROOT START [START...]")

root = sys.argv[1]
start = sys.argv[2:]
seen = set(); order=[]
def path(mod):
    return os.path.join(root, mod.replace('.', '/') + '.lean')
# Refuse a scan that cannot see anything: a missing root, no start
# module, or a start module with no file used to print "modules in
# ArkLib closure: 0" and exit 0, indistinguishable from a clean
# audit.  A start name with empty segments or path separators would
# also escape ROOT through the path join.  Imported modules may
# still be external; only the named start modules must exist.
# (Same rule as p2e8x_tools/escan.py.)
if not os.path.isdir(root):
    sys.exit(f"ROOT is not a directory: {root}")
base = os.path.realpath(root)
for m in start:
    if not re.fullmatch(r'[A-Za-z0-9_«»]+(\.[A-Za-z0-9_«»]+)*', m):
        sys.exit(f"invalid module name: {m!r}")
    if os.path.commonpath([base, os.path.realpath(path(m))]) != base:
        sys.exit(f"module outside ROOT: {m}")
    if not os.path.isfile(path(m)):
        sys.exit(f"start module not found under ROOT: {m}")
stack = list(start)
while stack:
    m = stack.pop()
    if m in seen: continue
    seen.add(m)
    p = path(m)
    if not os.path.exists(p):
        continue
    order.append(m)
    txt = open(p, encoding='utf-8').read()
    for im in re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»]+)', txt, re.M):
        if im.startswith('ArkLib'):
            stack.append(im)
bad = []
pat = re.compile(r'\bsorry\b|\badmit\b|native_decide|^\s*axiom\s|^\s*(?:private\s+)?axiom\s|implemented_by|@\[extern', re.M)
for m in order:
    txt = open(path(m), encoding='utf-8').read()
    # strip comments roughly
    t2 = re.sub(r'/-.*?-/', '', txt, flags=re.S)
    t2 = re.sub(r'--.*', '', t2)
    hits = pat.findall(t2)
    if hits:
        bad.append((m, sorted(set(hits))))
print('modules in ArkLib closure:', len(order))
for b in bad: print('HIT', b)
