"""2-adic structure of the two production primes (input (c) of the separating-inputs note).

For P1 = 2^30(2^128+192)+1 and P2 = 2^30(2^129+13)+1: v2(p-1), the order of the 2-part of a few
small cyclotomic units (2, -1, g, 1-i, 1+i, 1-zeta_8, 1-g) where g generates mu_{2^30}, i = g^{n/4},
zeta_8 = g^{n/8}.  The 2-part of x is x^m (m the odd part of p-1); its discrete log k modulo 2^v is
computed bit by bit against a generator eta of the 2-Sylow subgroup.  v2(k) = j means: x is a
2^j-th power but not a 2^(j+1)-th power (in the 2-Sylow quotient).
Run: python3 production_primes_2adic.py  (writes production_primes_2adic.out)
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import os

P1 = 2 ** 30 * (2 ** 128 + 192) + 1
P2 = 2 ** 30 * (2 * 2 ** 128 + 13) + 1


def v2(x):
    c = 0
    while x % 2 == 0:
        x //= 2
        c += 1
    return c


def prp(m):
    return all(pow(a, m - 1, m) == 1 for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37))


def main():
    out = []
    for name, p in (("P1", P1), ("P2", P2)):
        v = v2(p - 1)
        m = (p - 1) >> v
        out.append("%s: bits %d, probable prime %s, v2(p-1) = %d" % (name, p.bit_length(), prp(p), v))
        for a in range(2, 1000):
            eta = pow(a, m, p)
            if pow(eta, 2 ** (v - 1), p) != 1:
                break
        n = 2 ** 30
        g = pow(eta, 2 ** (v - 30), p)
        assert pow(g, n, p) == 1 and pow(g, n // 2, p) != 1

        def dlog2(x):
            y = pow(x, m, p)
            k = 0
            for i in range(v):
                t = pow(y * pow(eta, (-k) % (2 ** v), p) % p, 2 ** (v - 1 - i), p)
                if t != 1:
                    k += 2 ** i
            assert pow(eta, k, p) == y
            return k

        i4 = pow(g, n // 4, p)
        z8 = pow(g, n // 8, p)
        for lab, x in (("2", 2), ("-1", p - 1), ("g", g), ("1-i", (1 - i4) % p), ("1+i", (1 + i4) % p),
                       ("1-zeta8", (1 - z8) % p), ("1-g", (1 - g) % p)):
            k = dlog2(x)
            out.append("   %-8s 2-part dlog k = %d, v2(k) = %s" % (lab, k, v2(k) if k else "inf"))
    text = "\n".join(out)
    print(text)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "production_primes_2adic.out"), "w") as f:
        f.write(text + "\n")


if __name__ == "__main__":
    main()
