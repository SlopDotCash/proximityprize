import sys
sys.path.insert(0, '/nonexistent')
M = 0xc6a4a7935bd1e995; R = 47; MASK = (1<<64)-1
def murmur(b, seed):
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
def mixA(h, k):
    k = (k * M) & MASK; k ^= k >> R; k ^= M; h ^= k; h = (h * M) & MASK; return h
def mixB(h, k):
    k = (k * M) & MASK; k ^= k >> R; k = (k * M) & MASK; h ^= k; h = (h * M) & MASK; return h
def mixC(h1, h2):
    h2 = (h2 - h1) & MASK; h2 ^= (h1 << 8) & MASK; return h2
targets = {'FirstPrimeSepticCores.lean': 0xe50b090024318752, 'ApolarHalfBreakpoint.lean': 0x4ce4b82173996cdc}
for f in sys.argv[1:]:
    raw = open(f,'rb').read(); b = raw.replace(b'\r\n', b'\n')
    name = f.split('/')[-1]; t = targets.get(name)
    cands = {}
    for seed in (11, 7, 0, 1723):
        s = murmur(b, seed)
        cands[f'raw{seed}'] = s
        for mn, mf in (('A', mixA), ('B', mixB), ('C', mixC)):
            cands[f'mix{mn}{seed}'] = mf(1723, s)
    hit = [k for k, v in cands.items() if v == t]
    print(name, 'target %016x' % t, 'hits', hit)
