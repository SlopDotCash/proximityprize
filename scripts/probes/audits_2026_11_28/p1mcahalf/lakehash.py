import sys
M = 0xc6a4a7935bd1e995; R = 47; MASK = (1<<64)-1
def murmur(b, seed):
    n = len(b); h = (seed ^ ((n * M) & MASK)) & MASK
    nblocks = n // 8
    for i in range(nblocks):
        k = int.from_bytes(b[8*i:8*i+8], 'little')
        k = (k * M) & MASK; k ^= k >> R; k = (k * M) & MASK
        h ^= k; h = (h * M) & MASK
    rem = b[8*nblocks:]
    if rem:
        for j in range(len(rem)-1, -1, -1):
            h ^= rem[j] << (8*j)
        h = (h * M) & MASK
    h ^= h >> R; h = (h * M) & MASK; h ^= h >> R
    return h
def mix(h1, h2):
    # lean_uint64_mix_hash candidates
    h2 = (h2 - h1) & MASK
    h2 ^= (h1 << 8) & MASK
    return h2
# Refuse a run that hashes nothing (no file exited 0 silently)
# and a missing/unreadable file (tracebacked in open()).
if len(sys.argv) < 2:
    sys.exit("usage: lakehash.py FILE [FILE ...]")
for f in sys.argv[1:]:
    try:
        with open(f, 'rb') as _source:
            b = _source.read().replace(b'\r\n', b'\n')
    except OSError as _error:
        sys.exit(f"cannot read {f}: {_error}")
    s = murmur(b, 11)
    print(f.split('/')[-1], 'strhash=%016x' % s, 'ofString=%016x' % mix(1723, s))
