"""Mixed third-jet slices for MCA. Run with python3 -B, without -O.

Recompute the auxiliary rank layers using the C++17 third-order verifier.
The sibling verifier supplies the integer counts and quotient budget.
See mca-multiplicity-transfer.md for the lifting and independence proof.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import subprocess
from functools import lru_cache
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

from probe_mca_third_quotient import BLS, CASES, N, jet_count, population, verify
from probe_sponsor_mca_shortened_jets import kernel_dimension

# Agreement, primary/auxiliary scalar heights, auxiliary rank moments.
TESTS = {
    8: (325074348, 1525, 24400, 441852462277, 182381374100301),
    16: (216513264, 3049, 106715, 19862904537165, 17824194670852583),
}


def auxiliary_rank(exe, profile, r0, r1):
    """The local layers are independent of the scalar height and agreement."""
    M, W, V, H = profile
    result = subprocess.run([exe], input=f"{M} {W} {V}\n",
                            text=True, capture_output=True, check=True)
    rows = result.stdout.splitlines()
    assert len(rows) == V+1
    mass = moment = 0
    for t, line in enumerate(rows):
        layer, count, rank = map(int, line.split())
        assert layer == t and count == jet_count(t, W+1)
        assert 0 <= rank <= (M+W)*count
        mass += rank
        moment += t*rank
    assert (mass, moment) == (r0, r1)
    return (H+1)*mass-moment


@lru_cache(maxsize=65536)
def space(d, r, a, c):
    """Ternary forms of degree d, input index in [a,r], output order >= c."""
    if d < 0 or r < 0 or max(a, c) > min(r, 2*d):
        return 0
    return kernel_dimension(d, a, 2*d-r, c)


def grade(d, r, a, c):
    """Rank of the output coefficient of weight exactly c on this space."""
    return space(d, r, a, c) - space(d, r, a, c+1)


def bounds(t, w, y, b):
    """Rank bounds using raw slices, mixed linear lifts, then conics and cubic."""
    cols = jet_count(t, w+1) - jet_count(t, y)
    rows = jet_count(t, b) - jet_count(t, y-t)
    assert b >= 1 and b > y-t and y <= w
    raw = mixed = full = 0
    for j in range(min(t, w//3)+1):
        d, r = t-j, w-3*j
        a, c = y-3*j, b-2*j
        start = space(d, r, a, c)
        raw += start
        mixed += start
        full += start
        for i in range(1, j+1):
            a += 3
            c -= 1
            if a-2*i > r or c < 0:
                break
            basic = grade(d, r, a, c)
            mixed += basic
            # One choice of (q,l) per (j,i). Never sum competing lifts.
            best = basic
            for q in range(min(d, r, c, i)+1):
                limit = min(2*(i-q), d-q)
                for ell in {min(limit, max(0, d-r)), limit}:
                    best = max(best, grade(d-q-ell, r-q, a-2*q-ell, c-q))
            full += best
    assert 0 <= raw <= mixed <= full <= cols
    return tuple(min(rows, cols-x) for x in (raw, mixed, full))


def direct(t, w, y, b, prime):
    """Independent sparse elimination of the original substitution matrix."""
    pivots = {}
    for i in range(t+1):
        for j in range(t-i+1):
            for k in range(t-i-j+1):
                if not y <= i+2*j+3*k <= w:
                    continue
                a = t-i-j-k
                # Expand (V-B+C-E)^a V^i B^j C^k. V exponent is implicit.
                v = {}
                for l in range(a+1):
                    for g in range(a-l+1):
                        for e in range(a-l-g+1):
                            if j+l+2*(k+g)+3*e >= b:
                                break
                            coef = (-1)**(l+e)*comb(a, l)*comb(a-l, g)*comb(a-l-g, e)
                            v[j+l, k+g, e] = coef % prime
                while v:
                    key = min(v)
                    scale = v[key]
                    if key not in pivots:
                        inv = pow(scale, -1, prime)
                        pivots[key] = {x: c*inv % prime for x, c in v.items()}
                        break
                    for x, c in pivots[key].items():
                        value = (v.get(x, 0)-scale*c) % prime
                        if value:
                            v[x] = value
                        else:
                            v.pop(x, None)
    return len(pivots)


def controls():
    """Exhaust small positive bands, then repeat sentinel blocks at large p."""
    count = better = slack = 0
    for t in range(1, 7):
        for w in range(1, 3*t+1):
            for y in range(w+1):
                for b in range(max(1, y-t+1), w+1):
                    raw, _, full = bounds(t, w, y, b)
                    actual = direct(t, w, y, b, 65537)
                    assert actual <= full <= raw
                    count += 1
                    better += full < raw
                    slack += actual < full
    assert (count, better, slack) == (4046, 911, 16)
    print(f"small blocks={count} improved={better} slack={slack}", flush=True)
    for args, expected in [((2, 4, 2, 4), (6, 6, 5, 5)),
                           ((2, 5, 2, 4), (6, 5, 5, 5)),
                           ((4, 5, 4, 4), (7, 7, 6, 6))]:
        for p in (97, 65537, 2**31-1, BLS):
            assert (*bounds(*args), direct(*args, p)) == expected


def certificate(case, exe):
    den, _, floor, primary, aux = case
    A, h, H, r0, r1 = TESTS[den]
    primary = (*primary[:3], h)
    aux = (*aux[:3], H)
    assert N % den == 0 and N//den < A <= N
    m, w, v, h = primary
    D = N//den - 1
    assert D*v < m*A < BLS and w+2 <= v <= h < BLS
    C = J = 0
    ranks = [0, 0, 0]
    for t in range(v+1):
        height = h+1-t
        count = jet_count(t, w+1)
        C += height*count
        J += height*t*count
        for y in range(t-m+1, w+1):
            for i, rank in enumerate(bounds(t, w, y, m+y-t)):
                ranks[i] += height*rank
    assert C == population(h, v, w)
    surplus = m*A*C-D*J-N*ranks[2]
    assert surplus > 0 >= m*A*C-D*J-N*ranks[0]
    print(f"1/{den} A={A} primary={C},{J} ranks={ranks} surplus={surplus}", flush=True)

    M, W, V, H = aux
    assert 0 < M*A < BLS and W+2 <= V <= H < BLS
    # The stage-zero global dimension uses positive parts. Retain every
    # old local layer, including those with no global columns.
    counts = [(H+1-t)*jet_count(t, W+1) for t in range(V+1)]
    ac, aj = sum(counts), sum(t*x for t, x in enumerate(counts))
    assert ac == population(H, V, W)
    ar = auxiliary_rank(exe, aux, r0, r1)
    correction = sum(max(0, D*t-M*A)*x for t, x in enumerate(counts))
    aux_surplus = M*A*ac-D*aj-N*ar + correction
    assert aux_surplus > 0
    print(f"  auxiliary rank={ar} correction={correction} surplus={aux_surplus}", flush=True)
    verify(aux_surplus, (den, A, floor, primary, aux))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("This certificate requires assertions.")
    controls()
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / "third"
        source = Path(__file__).with_name("probe_mca_third_rank.cpp")
        subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        str(source), "-o", str(binary)], check=True)
        for item in CASES:
            certificate(item, binary)
