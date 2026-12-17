import sys
lo, hi = int(sys.argv[1]), int(sys.argv[2])
mod = int(sys.argv[3]) if len(sys.argv) > 3 else 32


def ip(q):
    if q < 2:
        return False
    i = 2
    while i * i <= q:
        if q % i == 0:
            return False
        i += 1
    return True


print(" ".join(str(p) for p in range(lo, hi) if p % mod == 1 and ip(p)))
