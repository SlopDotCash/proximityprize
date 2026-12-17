"""Integer rank certificates for squarefree restriction on the 256-point quotient."""
from fractions import Fraction
from itertools import combinations
from math import ceil, comb

from probe_padded_deep_mca import BLS, check

D = 2**22
K = 128*D
W = (BLS//2**128 + 1)*16779667
TABLE = {(132, False): [70, 77, 83], (132, True): [30, 33, 35],
         (133, False): [70, 77, 82, 88], (133, True): [30, 33, 35, 38]}


def moving(w, q):
    return comb(q+128, 129) + (w-2*q)*comb(q+128, 128)


def bound(w, repeated):
    if repeated:
        return comb(w+128, 129), w
    return max(((moving(w, q), q) for q in range(1, w//2+1)), default=(0, 0))


def replay(s, repeated):
    e = {132: 21383, 133: 22177}[s]
    rho = 4240000 if repeated else 253
    check(129*D-3*e >= K and 2*(D-2*e) > D-2, "affine class")
    check(D-2+2*(e+1)+127 <= 4240000 and 127+2*63 == 253, "incidence")
    floors = TABLE[s, repeated]
    saving = Fraction(0)
    previous = 0
    for j, floor in zip(range(s-129, 0, -1), floors, strict=True):
        for m in range(s, 257):
            check(comb(m-j, 129)*(s-127) >= comb(s-j, 129)*(m-127), "excess comparison")
        lhs = comb(s-j, 129)*(W-2*256*K)
        factor = 2*rho*(s-127)*D
        for w in range(floor):
            check(bound(w, repeated)[0]*factor < lhs, "all smaller ranks excluded")
        check(bound(floor, repeated)[0]*factor >= lhs, "first remaining integer")
        v, q = bound(floor-1, repeated)
        print(f"s={s} repeated={repeated} j={j} rank>={floor} "
              f"last excluded q={q} ratio={float(Fraction(v*factor, lhs)):.6f}")
        saving += Fraction(j*(floor-previous), j+1)
        previous = floor
    gain = ceil(saving)
    r = floors[-1]
    cost = Fraction(257-gain)
    if repeated:
        cost = Fraction(64*(r-gain), 63) + 257 - 2*r
    check(cost*e <= D, "physical degree test")
    print(f"  saved {gain}, at most {cost} times {e} holes, slack {D-cost*e}")


def unbounded_extras():
    population = 11626764440437983931573923101766351606
    floors = [51, 57, 61, 66]
    for s, cap in enumerate([16320, 18157, 19065, 19784, 20360], 129):
        previous = 0
        saving = Fraction(0)
        for j, floor in zip(range(s-129, 0, -1), floors):
            target = (population-256)*comb(s-j, 129)
            for w in range(floor):
                check(bound(w, False)[0]*K < target, "unbounded extras")
            check(bound(floor, False)[0]*K >= target, "first rank")
            saving += Fraction(j*(floor-previous), j+1)
            previous = floor
        blocks = 257-ceil(saving)
        check(D//blocks == cap, "unrestricted loss cap")
        print(f"s={s}, unbounded extras, at most {blocks} labels, {cap} losses per label")


def squarefree():
    # Formal binary forms: each evaluation is x + t*y. Their distinct
    # products recover the entire top homogeneous part by interpolation.
    from probe_mca_fiber_defects import rank
    for h in range(1, 9):
        vectors = []
        for sites in combinations(range(h+1), h):
            coeff = [1]
            for t in sites:
                coeff = [(a+t*b) % BLS for a, b in zip(coeff+[0], [0]+coeff)]
            vectors.append(coeff)
        check(rank(vectors) == h+1, "spanning squarefree products")
    print("Binary symmetric powers through degree 8 passed.")


if __name__ == "__main__":
    squarefree()
    unbounded_extras()
    for case in TABLE:
        replay(*case)
