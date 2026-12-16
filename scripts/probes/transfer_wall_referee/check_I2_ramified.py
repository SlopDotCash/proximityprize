"""Referee check of the sharp (I2): for r = 3 split fibres, in the coordinate F_c = Z_B + c (Z_A - Z_B)
(c_A = 1, c_B = 0, c_C = alpha), sum_i w_i p_j(fibre_i) = 0 for 1 <= j < 2e and equals e * g0^2 at
j = 2e, where e = e_inf and g0 = leading coefficient of Z_A - Z_B.  Tested on ramified pencils:
char-0 pullbacks phi(x^k) (e_inf = k) and ramified accidental pencils from the (32,5,97) census.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: check_I2_ramified.py")
    try:
        with open('../raw_32_5_97.txt', encoding="utf-8") as _source:
            _rows = [_line for _line in _source if _line.strip() and not _line.startswith('#')]
    except OSError as _error:
        _sys.exit(f"usage: check_I2_ramified.py (run from the directory whose parent contains raw_32_5_97.txt: {_error})")
    if not _rows:
        _sys.exit("usage: check_I2_ramified.py (../raw_32_5_97.txt contains no census rows)")

import sys
from rt_lib import element_of_order, from_roots, pencil_alpha, psub, is_prime

def lag(fibres, cs, j, p):
    tot = 0
    for i, F in enumerate(fibres):
        w = 1
        for l in range(3):
            if l != i:
                w = w * (cs[i] - cs[l]) % p
        w = pow(w, p - 2, p)
        tot = (tot + w * sum(pow(x, j, p) for x in F)) % p
    return tot

def test(N, A, B, C, p, g=None, label=''):
    g = g or element_of_order(N, p)
    F = [[pow(g, a, p) for a in S] for S in (A, B, C)]
    ZA, ZB, ZC = (from_roots(f, p) for f in F)
    al = pencil_alpha(ZA, ZB, ZC, p)
    assert al is not None, 'not a pencil'
    d = len(A)
    U = psub(ZA, ZB, p)
    top = max(i for i, x in enumerate(U) if x)
    e = d - top
    g0 = U[top]
    vals = [lag(F, [1, 0, al], j, p) for j in range(1, 2 * e + 1)]
    ok = all(v == 0 for v in vals[:-1]) and vals[-1] == e * g0 * g0 % p
    print(f'{label} (N,d,p)=({N},{d},{p}) e_inf={e}: zero for j<2e: {all(v == 0 for v in vals[:-1])};'
          f' S_2e = {vals[-1]}, e*g0^2 = {e * g0 * g0 % p}; OK={ok}')
    return ok

q = 2 ** 40 - (2 ** 40 % 64) + 1
while not is_prime(q):
    q += 64
# char-0 pullbacks of E1 (mu_8, d = 2) by x^k to mu_{8k}
E1 = ([0, 1], [2, 6], [3, 4])
for k in (2, 4, 8):
    N = 8 * k
    A, B, C = ([x + 8 * t for x in S for t in range(k)] for S in E1)
    # x^k maps exponent e to k e mod 8k; preimage of exponent s (mod 8) is {s/k ...}: use exponents e with k e = s mod 8k
    A, B, C = ([e for e in range(N) if (k * e) % N in {k * s % N for s in S}] for S in E1)
    test(N, A, B, C, q, label=f'E1 pulled back by x^{k}')
# cubic on mu_16 pulled back by x^2 to mu_32
cub = ([0, 1, 8], [2, 9, 10], [3, 5, 7])
A, B, C = ([e for e in range(32) if (2 * e) % 32 in {2 * s for s in S}] for S in cub)
test(32, A, B, C, q, label='cubic pulled back by x^2')
# ramified accidental pencils at (32, 5, 97) from the census file (bitmasks), first few with e_inf > 1
path = '../raw_32_5_97.txt'
cnt = 0
p, g = 97, 28
for line in open(path):
    if line.startswith('#') or not line.strip():
        continue
    a, b, c = line.split()[:3]
    S = [[i for i in range(32) if int(h, 16) >> i & 1] for h in (a, b, c)]
    F = [[pow(g, x, p) for x in s] for s in S]
    ZA, ZB = from_roots(F[0], p), from_roots(F[1], p)
    U = psub(ZA, ZB, p)
    e = 5 - max(i for i, x in enumerate(U) if x)
    if e >= 2:
        test(32, *S, p, g=g, label='accidental')
        cnt += 1
        if cnt >= 6:
            break
