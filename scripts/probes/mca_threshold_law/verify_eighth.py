"""P2 rate 1/8: the 3+1 transverse attack and the planar cubic quartet on a 32-site quotient."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: verify_eighth.py")

from head_lp import first_failure_fast as first_failure, noncollinear_site_abstract

n = 2 ** 30
k = n // 8
B = 2 * n

# ---- 3 + 1: heads 0,1,2 collinear (pencil 0, L=J P(t), J Q(t) with t = X^{n/32}),
# fourth head transverse, equal to heads 0,1 on the P-fibres (zeros of L) and generic elsewhere.
P_f, Q_f, PQ_f = (0, 2, 16), (4, 18, 20), (6, 10, 14)
sites = []
for y in range(32):
    if y in P_f:      # heads 0,1,3 coincide; head 2 differs (one direction from either side)
        opts = [('hole', 2), ((0, 1, 3), 1), ((2,), 1)]
    elif y in Q_f:    # heads 0,2 coincide; 1 on the line, 3 off the line
        opts = [('hole', 3), ((0, 2), 2), ((1,), 2), ((3,), 2)]
    elif y in PQ_f:   # heads 1,2 coincide
        opts = [('hole', 3), ((1, 2), 2), ((0,), 2), ((3,), 2)]
    else:             # all distinct: owner on line -> 1 (line) + 1 (fourth); owner = fourth -> 3
        opts = [('hole', 4), ((0,), 2), ((1,), 2), ((2,), 2), ((3,), 3)]
    sites.append(opts)
s = n // 32
Rmax = k - 2 - 3 * s
e = first_failure(4, sites, 32, n, k, B, Rmax=Rmax, lo=n // 2)
print('3+1 transverse (cubic pencil on 32-quotient):', e, ' expected 679477248')

# ---- planar cubic quartet of mu_16 embedded in a 32-site quotient (even sites), odd sites generic
pairs = {(0, 1): (0, 2, 4), (0, 2): (5, 13), (0, 3): (14,), (1, 2): (6,), (1, 3): (7, 15), (2, 3): (8, 10, 12)}
sites = []
for y in range(32):
    blocks = None
    if y % 2 == 0:
        yy = y // 2
        for (a, b), ys in pairs.items():
            if yy in ys:
                blocks = [(a, b)] + [(h,) for h in range(4) if h not in (a, b)]
    if blocks is None:
        blocks = [(h,) for h in range(4)]
    sites.append(noncollinear_site_abstract(4, blocks))
e2 = first_failure(4, sites, 32, n, k, B, Rmax=k - 2 - 3 * s, lo=n // 2)
print('planar cubic quartet on 32-quotient at rate 1/8:', e2)
# same quartet at rate 1/8 on the 16-quotient is not admissible (3 n/16 > k-2)

# ---- 3+1 with the two special sites u,v (W_3 = W_2 there; all four points on the triple line)
P_f, Q_f, PQ_f = (0, 2, 16), (4, 18, 20), (6, 10, 14)
sites, caps = [], []
for y in range(32):
    if y in P_f:      opts = [('hole', 2), ((0, 1, 3), 1), ((2,), 1)]
    elif y in Q_f:    opts = [('hole', 3), ((0, 2), 2), ((1,), 2), ((3,), 2)]
    elif y in PQ_f:   opts = [('hole', 3), ((1, 2), 2), ((0,), 2), ((3,), 2)]
    else:             opts = [('hole', 4), ((0,), 2), ((1,), 2), ((2,), 2), ((3,), 3)]
    sites.append(opts); caps.append(s - (1 if y in (1, 3) else 0))
for _ in range(2):
    sites.append([('hole', 3), ((2, 3), 1), ((0,), 1), ((1,), 1)]); caps.append(1)
e3 = first_failure(4, sites, 32, n, k, B, Rmax=Rmax, lo=n // 2, caps=caps)
print('3+1 transverse with the two (2,3)-coincidences u,v:', e3, ' expected 679477248')
