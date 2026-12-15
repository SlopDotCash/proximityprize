"""Height adjustments using exact third-order MCA ranks. Requires C++17."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from probe_mca_third_quotient import BLS, BUDGET, N, controls, verify
from probe_mca_two_stage import rank_moments

CASES = (
    (8, 324497023, 6, (49, 46, 118, 2148), (600, 570, 1450, 27924)),
    (16, 215946738, 13, (56, 64, 179, 3302), (1200, 1308, 3861, 99060)),
)


def quarter_height(exe):
    """Use the two-stage proof and test the three quotient budgets separately."""
    from fractions import Fraction

    from probe_mca_third_quotient import population
    from probe_mca_two_stage import dilation, volume

    A = 487024917
    k = N//4
    D = k-1
    gamma = A-D
    primary = (53, 40, 96, 2260)
    early = (158, 126, 286, 6300)
    short = (6000, 4860, 10885, 90000)
    tall = (4800, 3744, 8708, 507000)
    groups = ((primary,), (early,), (short,), (tall,))
    assert k < A < N and 3*k >= N-A+1
    # Enlarge the tabulated restricted partition sums for the new index caps.
    import probe_mca_third_quotient as counts
    counts.COUNTS, counts.SUMS = counts.tables(max(group[0][1] for group in groups)+3)
    surplus = rank_moments(exe, groups, A, D)
    _, w0, v, h = primary
    q = w0+2
    p = volume(h, v, q)
    r = volume(600, 22, 12)
    l1 = dilation(h, v, q, early)
    l2 = max(dilation(600, 22, 12, a) for a in (short, tall))
    assert 12 >= 9+2
    p2 = 3*q*q*(h*(2*v-q)-v*v)+7*q**4//8
    p1 = 3*q*(h*(2*v-q)-v*v)+q**3
    p0 = 2*h*v-v*v
    theta = Fraction(k*N, A)
    b1 = 2*theta+1
    b2 = 3*theta**2+b1
    b3 = 4*theta**3+b2
    exc = 5*h+(p+p2)*b3+p1*b2+p0*b1+4*(l1*p+l2*r)*k**3
    room = BUDGET-(-(-exc.numerator//exc.denominator))
    assert room > 0
    print("quarter volumes", p, p2, p1, p0, r, "dilations", l1, l2, "room", room)

    def strip(profile, x, d, w, degree_floor=0):
        m, W, V, H = profile
        delta = max(d*D, degree_floor)
        debit = 0
        for i in range(1, min(H//x, V//d, W//w)+1):
            limit = min(V-i*d, (m*A-1-i*delta-(i-1)*gamma)//D)
            if limit < 0:
                break
            debit += population(H-i*x, limit, W-i*w)
        return gamma*debit

    tests = {early: [(601, 1, 3), (1, 23, 3), (1, 1, 10)], short: [], tall: [(1, 1, 5)]}
    scale = k+4
    pairs = cells = 0
    for w in (3, 4):
        for d in range(1, 23):
            if w > 3*d:
                continue
            pairs += 1
            first = None
            for x in range(d, 601):
                cells += 1
                a, b, t = max(x, 4)-1, max(d, 3)-1, w-2
                assert a >= b >= t > 0 and scale % 2 == 0
                assert scale*a >= max(N-A+1, k*(x-1)+x)
                assert scale*b >= k*(d-1)+d and scale*t >= k*(w-2)+w
                cost = scale**4*(24*t*t*(2*a*b-b*b)-24*a*t**3+7*t**4)
                if cost > 8*room and first is None:
                    first = x
            if first is not None:
                tests[short if w == 3 or d <= 8 else tall].append((first, d, w))
    assert (pairs, cells) == (43, 25338)
    for profile, triples in tests.items():
        debit, at = max((strip(profile, *z, 4*D if z == (1, 1, 5) else 0), z) for z in triples)
        print("quarter", profile, len(triples), "loss", debit, "at", at, "margin", surplus[profile]-debit)
        assert debit < surplus[profile]
    print("quarter-rate first failure >=", N-A+1)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions for this certificate.")
    assert N == 2**30 and BUDGET == BLS//2**128
    controls()
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "flags"
        source = Path(__file__).with_name("probe_mca_third_flags.cpp")
        subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        str(source), "-o", str(exe)], check=True)
        quarter_height(exe)
        for case in CASES:
            den, agreement, _, primary, auxiliary = case
            assert N % den == 0 and N//den < agreement <= N
            print(f"1/{den} A={agreement}")
            scores = rank_moments(exe, ((primary,), (auxiliary,)), agreement, N//den-1)
            verify(scores[auxiliary], case)


if __name__ == "__main__":
    main()
