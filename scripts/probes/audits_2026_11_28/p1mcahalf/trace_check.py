
import sys as _sys

if len(_sys.argv) < 4 or (__name__ == "__main__" and len(_sys.argv) > 4):
    _sys.exit("usage: trace_check.py REF BUILD LISTFILE")

# For every local module in a closure, compare the Lake trace source hash (from a prior build in
# scratchpad/wt/.lake) with the hash of the current reference source; report mismatches/missing.
import sys, json, os
M = 0xc6a4a7935bd1e995; R = 47; MASK = (1<<64)-1
def murmur(b, seed=11):
    n = len(b); h = (seed ^ ((n * M) & MASK)) & MASK
    nb = n // 8
    for i in range(nb):
        k = int.from_bytes(b[8*i:8*i+8], 'little')
        k = (k * M) & MASK; k ^= k >> R; k = (k * M) & MASK
        h ^= k; h = (h * M) & MASK
    rem = b[8*nb:]
    if rem:
        for j in range(len(rem)-1, -1, -1):
            h ^= rem[j] << (8*j)
        h = (h * M) & MASK
    h ^= h >> R; h = (h * M) & MASK; h ^= h >> R
    return h
def mix(h, k):
    k = (k * M) & MASK; k ^= k >> R; k ^= M; h ^= k; h = (h * M) & MASK; return h
def lakehash(path):
    b = open(path, 'rb').read().replace(b'\r\n', b'\n')
    return mix(1723, murmur(b))
ref, build, listfile = sys.argv[1], sys.argv[2], sys.argv[3]
if not os.path.isdir(ref) or not os.path.isdir(build) or not os.path.isfile(listfile):
    _sys.exit("usage: trace_check.py REF BUILD LISTFILE (REF and BUILD must be directories and LISTFILE a file)")
with open(listfile, encoding='utf-8') as _listing:
    if not any(_line.strip() for _line in _listing):
        _sys.exit("usage: trace_check.py REF BUILD LISTFILE (LISTFILE contains no modules)")
ok = bad = missing = 0; badlist = []; misslist = []; axiom_msgs = []
for line in open(listfile):
    rel = line.strip().lstrip('./')
    if not rel: continue
    tr = os.path.join(build, rel[:-5] + '.trace')
    if not os.path.exists(tr):
        missing += 1; misslist.append(rel); continue
    t = json.load(open(tr))
    srch = None
    for x in t['inputs']:
        if isinstance(x, list) and len(x) == 2 and isinstance(x[0], str) and x[0].endswith(rel):
            srch = int(x[1], 16)
    if srch is None:
        missing += 1; misslist.append(rel + ' (no src entry)'); continue
    if srch == lakehash(os.path.join(ref, rel)):
        ok += 1
    else:
        bad += 1; badlist.append(rel)
    for e in t.get('log', []):
        m = e.get('message', '')
        if 'sorryAx' in m or ('declaration uses' in m and 'sorry' in m):
            axiom_msgs.append((rel, m[:200]))
print('matched', ok, 'mismatched', bad, 'missing', missing)
for x in badlist[:30]: print('  MISMATCH', x)
for x in misslist[:30]: print('  MISSING', x)
for x in axiom_msgs[:30]: print('  SORRY-MSG', x)
