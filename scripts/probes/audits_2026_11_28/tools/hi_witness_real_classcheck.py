#!/usr/bin/env python3
"""Independent class-level check of the P1 rate-1/4 saturated common-factor witness
at the REAL parameters (n = 2^30, k = 2^28, P1), written from the Lean definitions in
_P1RateQuarterScaleConstruction / _P1RateQuarterCommonFactor* (not from the repo probes).

Everything that depends on a domain point x only through its residue a = (index mod 16)
(i.e. through x^m = z^a) is checked on the 16 residues; the counting is done by classes.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: hi_witness_real_classcheck.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")

P = 2**30 * (2**128 + 192) + 1
N = 2**30; m = 2**26; k = 2**28; r = (m - 1) // 3; d = (m - 2) // 2
assert 3 * r + 1 == m and 2 * d == m - 2
inv = lambda a: pow(a % P, P - 2, P)

g = 303645430271030343624574566109998498685964493478
assert pow(g, 2**30, P) == 1 and pow(g, 2**29, P) != 1, "g order"
z = pow(g, m, P)
assert z == 357111556877444407914257742635116754287240874648
assert pow(z, 8, P) == P - 1
lam = (1 - z**2 - z**4 - z**6) * inv(2) % P
assert lam == 99794237287072257623133553212334614220838842719

def A(w): return (w - 1) * (w - z) * (w - pow(z, 8, P)) % P
def Bf(w): return (w - pow(z, 2, P)) * (w - pow(z, 9, P)) * (w - pow(z, 10, P)) % P
def Cf(w): return (w - pow(z, 3, P)) * (w - pow(z, 5, P)) * (w - pow(z, 7, P)) % P
# polynomial identity C = (1-lam) A + lam B on 4 points suffices (cubics)
for w in (0, 1, 2, 3, 5):
    assert Cf(w) == ((1 - lam) * A(w) + lam * Bf(w)) % P

def base(i, a):
    w = pow(z, a, P)
    return [0, (1 - lam) * A(w) % P, Cf(w)][i]

ordinaryLine = [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 0]
baseCore = [{0, 1, 3, 4, 5, 6, 7, 8}, {0, 1, 2, 8, 9, 10, 11, 12}, {2, 3, 5, 7, 9, 10, 13, 14}]
ordinarySafeSource = [2, 2, 0, 1, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0]

# 1. actual coincidence sets on residues 0..14 equal the Lean base cores
for i in range(3):
    actual = {a for a in range(15) if base(i, a) == base(ordinaryLine[a], a)}
    assert actual == baseCore[i], (i, actual)
# no residue in all three cores; pairwise intersections have 3 residues
assert not (baseCore[0] & baseCore[1] & baseCore[2])
assert all(len(baseCore[i] & baseCore[j]) == 3 for i in range(3) for j in range(i + 1, 3))
# 2. safe-source mismatch on residues 0..14
for a in range(15):
    s = ordinarySafeSource[a]
    assert a not in baseCore[s] and base(s, a) != base(ordinaryLine[a], a)
# 3. hole values at residues 15 and 13
hv15 = [base(i, 15) for i in range(3)]
hv13 = [base(i, 13) for i in range(3)]
assert hv15 == [0, 347297579018425152216873519749516351364382315364, 334882322071681334791617893574014967121315340569]
assert hv13 == [0, 233203260543127995690583097229908235731126990090, 101031111753530261830244986280745716342112414227]
assert len(set(hv15)) == 3 and len(set(hv13)) == 3 and 2 not in hv15 and 2 not in hv13
# transfer mismatch: residue 15, branch i, source 1 if i==0 else 0: needs hv15 distinct (done)
# 4. hole constants and label separation
c = {(15, i): (hv15[i] - 1) * inv(2 - hv15[i]) % P for i in range(3)}
c.update({(13, i): (hv13[i] - 1) * inv(2 - hv13[i]) % P for i in range(3)})
for key, val in c.items():
    assert val != 0 and pow(val, N, P) != 1, key       # unsafe labels lie outside mu_N
ident = {key: pow(val, m, P) * pow(z, key[0], P) % P for key, val in c.items()}
assert len(set(ident.values())) == 6                   # six disjoint mu_m-cosets
# -x for x in mu_N lies in mu_N since -1 = z^8 in mu_N
# 5. class counting
core_size = 8 * m + r + d
T = core_size + 1
assert T == 592794965 and N - T == 480946859
holes = d + 1
common_roots = 2 * d
safe = N - common_roots - d - 1          # exclude 2d common roots, d new holes, 1 old hole
labels = safe + 3 * holes
assert labels == N + 2
# amplified core sizes by residue bookkeeping
sizes = []
for i in range(3):
    s = 8 * m + r                                 # old core (8 residues x m fibres + r transfer)
    s -= d if 13 in baseCore[i] else 0           # new holes (residue 13) leave core 2
    s += (0 if 4 in baseCore[i] else d) + (0 if 11 in baseCore[i] else d)   # common roots join
    sizes.append(s)
assert sizes == [core_size] * 3, sizes
# degree budget of heads (X+gamma)*dir_i*L: 1 + 3m + 2d <= k-1
assert 1 + 3 * m + 2 * d == k - 1
# selected fibres fit: d sites per residue from m fibres; selection uses branches 0 and part of 1
assert d - r <= r and d <= m
# budget comparison at P1: B = floor(P/2^128) = N; N+2 > B
assert P // 2**128 == N and (N + 2) * 2**128 > P
print("REAL-PARAMETER CLASS CHECK PASSED: T =", T, "errors =", N - T, "labels =", labels)
