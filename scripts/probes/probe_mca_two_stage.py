"""Exact third-order contact ranks at three rates and two-stage quarter MCA.

See mca-third-flags.md and mca-two-stage.md. Python 3 and a C++17 compiler.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fractions import Fraction
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from probe_mca_third_quotient import BLS, BUDGET, N, controls, moments, population, verify

K, A = N//4, 487250000
D, GAMMA = K-1, A-(K-1)
PRIMARY = (53, 40, 96, 1853)
EARLY = (140, 111, 254, 4600)
SHORT = (1200, 936, 2178, 18000)
TALL = (1200, 936, 2178, 600000)
LOWER_RATES = (
    (8, 324550000, 6, (49, 46, 118, 2061), (600, 570, 1450, 30000)),
    (16, 216150000, 13, (56, 64, 179, 2756), (1200, 1308, 3865, 48000)),
)


def direct_ranks(m, w, v):
    """Independent sum using the greedy products in the proof."""
    counts, ranks = [0]*(v+1), [0]*(v+1)
    for k in range(w//3+1):
        for j in range((w-3*k)//2+1):
            for i in range(w-3*k-2*j+1):
                h = w-i-2*j-3*k
                triples = min(i//2, h)
                conic = int(i > 2*triples and h > triples)
                mixed = min(j, (h-triples-conic)//2)
                available = h+2*triples+conic+mixed
                for s in range(v-i-j-k+1):
                    t = s+i+j+k
                    counts[t] += 1
                    ranks[t] += max(0, m-s-min(3*s, available))
    return list(zip(counts, ranks))


def rank_moments(binary, groups, agreement, degree):
    data = "".join("{} {} {}\n".format(*group[0][:3]) for group in groups)
    proc = subprocess.run([binary], input=data, text=True, capture_output=True, check=True)
    lines = iter(proc.stdout.splitlines())
    surplus = {}
    for group in groups:
        raw = [next(lines) for _ in range(group[0][2]+1)]
        if group[0][1] <= 64:
            assert direct_ranks(*group[0][:3]) == [
                tuple(map(int, line.split()[1:])) for line in raw]
        for profile in group:
            assert profile[:3] == group[0][:3]
            print("profile", profile)
            surplus[profile] = moments(iter(raw), profile, agreement, degree)
    assert next(lines, None) is None
    return surplus


def volume(h, v, q):
    assert h >= v >= q > 0 and q % 6 == 0
    p = 360*(2*h*v-v*v)*q**3-330*h*q**4+85*q**5
    assert p > 0 and p % 216 == 0
    return p//216


def dilation(h, v, q, aux):
    _, W, V, H = aux
    return max(-(-H//h), -(-V//v), -(-W//q))


def exception_budget():
    _, w, v, h = PRIMARY
    q = w+2
    p = volume(h, v, q)
    r = volume(600, 24, 12)
    l1 = dilation(h, v, q, EARLY)
    l2 = max(dilation(600, 24, 12, a) for a in (SHORT, TALL))
    assert (l1, l2) == (3, 1000)
    assert 12 >= 9+2 and 3*K >= N-A+1
    p2 = 3*q*q*(h*(2*v-q)-v*v)+7*q**4//8
    p1 = 3*q*(h*(2*v-q)-v*v)+q**3
    p0 = 2*h*v-v*v
    theta = Fraction(K*N, A)
    b1 = 2*theta+1
    b2 = 3*theta**2+b1
    b3 = 4*theta**3+b2
    exc = 5*h+(p+p2)*b3+p1*b2+p0*b1+4*(l1*p+l2*r)*K**3
    room = BUDGET-(-(-exc.numerator//exc.denominator))
    print("volumes", p, p2, p1, p0, r, "room", room)
    assert room > 0
    return room


def strip(h, d, w, profile, degree_floor=0):
    """Full-width debit with the available lower bound on weighted degree."""
    m, W, V, H = profile
    delta = max(d*D, degree_floor)
    total = 0
    for i in range(1, min(H//h, V//d, W//w)+1):
        limit = min(V-i*d, (m*A-1-i*delta-(i-1)*GAMMA)//D)
        if limit < 0:
            break
        total += population(H-i*h, limit, W-i*w)
    return GAMMA*total


def regular(h, d, w):
    """Eight times the degree bound after solving the highest-jet equation."""
    assert h >= d >= 1 and w in (3, 4)
    a, b, q = max(h, 4)-1, max(d, 3)-1, w-2
    scale = K+4
    assert a >= b >= q > 0 and scale % 2 == 0
    assert scale*a >= max(N-A+1, K*(h-1)+h)
    assert scale*b >= K*(d-1)+d and scale*q >= K*(w-2)+w
    return scale**4*(24*q*q*(2*a*b-b*b)-24*a*q**3+7*q**4)


def quarter(surplus):
    room = exception_budget()
    tests = {profile: [] for profile in (EARLY, SHORT, TALL)}
    for h, d, w in ((601, 1, 3), (1, 25, 3), (1, 1, 10)):
        tests[EARLY].append((strip(h, d, w, EARLY), h, d, w))
    tests[TALL].append((strip(1, 1, 5, TALL, 4*D), 1, 1, 5))
    pairs = cells = 0
    for w in (3, 4):
        for d in range(1, 25):
            if w > 3*d:
                continue
            pairs += 1
            first = None
            for h in range(d, 601):
                cells += 1
                if regular(h, d, w) > 8*room and first is None:
                    first = h
            if first is not None:
                profile = SHORT if w == 3 or d <= 8 else TALL
                tests[profile].append((strip(first, d, w, profile), first, d, w))
    print("low-index pairs", pairs, "triples", cells)
    for profile, values in tests.items():
        debit, h, d, w = max(values)
        print("height", profile[3], "tests", len(values), "max", debit, "at", h, d, w,
              "margin", surplus[profile]-debit)
        assert debit < surplus[profile]
    print("quarter-rate first failure >=", N-A+1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for this certificate.")
    assert BUDGET == BLS//2**128 and N == 2**30 and K < A < N
    controls()
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "flags"
        source = Path(__file__).with_name("probe_mca_third_flags.cpp")
        subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        str(source), "-o", str(exe)], check=True)
        quarter(rank_moments(exe, ((PRIMARY,), (EARLY,), (SHORT, TALL)), A, D))
        for case in LOWER_RATES:
            den, agreement, _, pri, aux = case
            assert N % den == 0 and N//den < agreement <= N
            scores = rank_moments(exe, ((pri,), (aux,)), agreement, N//den-1)
            verify(scores[aux], case)
