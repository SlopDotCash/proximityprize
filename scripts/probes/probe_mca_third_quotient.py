"""Third-order MCA quotient certificate. Integer ranks, exact degree costs.

Run python3 -B scripts/probes/probe_mca_third_quotient.py with a C++17 compiler.
The geometric inputs and the interpretation of each count are in mca-third-quotient.md.
"""
import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from math import comb
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from probe_mca_prolonged_jets import kernel
from probe_sponsor_mca_shortened_jets import BLS, BUDGET, N

# Rate denominator, agreement, scalar-height floor, primary and auxiliary profiles.
CASES = (
    (8, 325200000, 6, (49, 46, 118, 2028), (600, 570, 1453, 30000)),
    (16, 217000000, 13, (54, 58, 173, 3794), (1200, 1308, 3880, 48000)),
)


def moments(lines, profile, agreement, degree, control=False):
    m, w, v, h = profile
    assert 0 < degree*v < m*agreement < BLS and w+2 <= v <= h < BLS
    ncols = moment = ranks = 0
    for t in range(v+1):
        layer, count, rank = map(int, next(lines).split())
        assert layer == t and count == jet_count(t, w+1)
        assert 0 <= rank <= count*(m+w)
        if control:
            checked = 0
            for y in range(t-m+1, w+1):
                cols = count - jet_count(t, y)
                rows = jet_count(t, m+y-t) - jet_count(t, y-t)
                free = sum(kernel(t-j, y-3*j, w-3*j, (w-3*j)//2, m+y-t-2*j)
                           for j in range(min(t, w//3)+1))
                checked += min(cols-free, rows)
            assert checked == rank
        ncols += (h+1-t)*count
        moment += t*(h+1-t)*count
        ranks += (h+1-t)*rank
    assert ncols == population(h, v, w)
    surplus = m*agreement*ncols - degree*moment - N*ranks
    assert surplus > 0
    print(f"  moments={ncols} {moment} {ranks} surplus={surplus}", flush=True)
    return surplus


def read_profiles(binary, case):
    den, agreement, _, primary, auxiliary = case
    degree = N//den-1
    data = "".join(f"{m} {w} {v}\n" for m, w, v, _ in (primary, auxiliary))
    proc = subprocess.run([binary], input=data, text=True, capture_output=True, check=True)
    lines = iter(proc.stdout.splitlines())
    moments(lines, primary, agreement, degree, True)
    surplus = moments(lines, auxiliary, agreement, degree)
    assert next(lines, None) is None
    return surplus


def tables(limit):
    # c[j] counts partitions into parts 1, 2, 3 with sum < j.
    c = [0] + [1]*limit
    for d in (1, 2, 3):
        for j in range(d+1, limit+1):
            c[j] += c[j-d]
    sums = {}
    for step in (1, 2, 3):
        a, b = [0], [0]
        for i in range(1, limit+1):
            prev = max(0, i-step)
            a.append(c[i]+a[prev])
            b.append(a[prev]+b[prev])
        sums[step] = a, b
    return c, sums


COUNTS, SUMS = tables(max(aux[1]+pri[0]+3 for _, _, _, pri, aux in CASES))
TERMS = ((1, 1, -1), (1, 2, -1), (1, 3, -1), (2, 3, 1), (2, 4, 1),
         (2, 5, 1), (3, 6, -1))


def jet_count(t, j):
    return COUNTS[max(0, j)] + sum(
        sign*COUNTS[max(0, j-step*t-shift)] for step, shift, sign in TERMS)


def population(h, v, w):
    """Count all (scalar, four-jet) exponent vectors under the three caps."""
    if min(h, v, w) < 0:
        return 0
    t = min(h, v)
    size = COUNTS[w+1]*(t+1)*(2*h+2-t)//2
    for step, shift, sign in TERMS:
        j = max(0, w+1-shift)
        end = max(0, j-(t+1)*step)
        a, b = SUMS[step]
        size += sign*((h+1)*a[j]-b[j]-(h-t)*a[end]+b[end])
    return size


def controls():
    for h in range(12):
        for v in range(12):
            for w in range(16):
                actual = sum(h+1-t for t in range(min(h, v)+1) for i in range(t+1)
                             for j in range(t-i+1) for l in range(t-i-j+1)
                             if i+2*j+3*l <= w)
                assert actual == population(h, v, w)
    for t in range(12):
        assert jet_count(t, 3*t+1) == comb(t+3, 3)


def exceptions(case):
    den, agreement, floor, primary, auxiliary = case
    k = N//den
    _, w, v, h = primary
    _, W, V, H = auxiliary
    q = w+2
    assert h >= v >= q > 0 and q % 6 == 0
    lam = max(-(-W//q), -(-V//v), -(-H//h))
    assert W <= lam*q and H <= lam*h and V <= lam*v
    p = (360*(2*h*v-v*v)*q**3-330*h*q**4+85*q**5)
    assert p > 0 and p % 216 == 0 and q**4 % 8 == 0
    p //= 216
    lower = 3*q*q*(h*(2*v-q)-v*v)+7*q**4//8
    first = 3*q*(h*(2*v-q)-v*v)+q**3
    zero = 2*h*v-v*v
    theta = Fraction(k*N, agreement)
    assert h*theta >= N-agreement+1 and k*floor >= N-agreement+1 and k >= 24
    curve = 2*theta+1
    surface = 3*theta**2+curve
    singular = 4*theta**3+surface
    exc = (5*h+(p+lower)*singular+first*surface+zero*curve+4*lam*p*k**3)
    assert 0 < exc < BUDGET
    room = BUDGET - (-(-exc.numerator//exc.denominator))
    print(f"  norm volumes={p} {lower} {first} {zero} dilation={lam} room={room}")
    return room


def coefficient(k, w):
    """24 times the regular charge per unit of scalar height and jet degree."""
    t = k*(w-2)+4
    return 2*t**4 + 8*k*(2*w+1)*t**3 + 12*k**2*w*(w+1)*t**2


def loss(h, d, w, case):
    den, agreement, _, _, auxiliary = case
    degree = N//den-1
    gamma = agreement-degree
    m, W, V, H = auxiliary
    total = 0
    for i in range(1, min(H//h, V//d, W//w)+1):
        allowed = min(V, (m*agreement-1-(i-1)*gamma)//degree)-i*d
        if allowed < 0:
            break
        total += population(H-i*h, allowed, W-i*w)
    return total*gamma


def verify(surplus, case):
    den, agreement, floor, primary, _ = case
    room = exceptions(case)
    _, w0, v0, h0 = primary
    worst = 0
    arg = None
    pairs = 0
    for d in range(1, v0+1):
        for w in range(3, min(3*d, w0)+1):
            pairs += 1
            factor = d*coefficient(N//den, w)
            bound = 24*room//factor
            h = d if bound < floor else max(d, bound+1)
            if h > d:
                assert max(h-1, floor)*factor <= 24*room
            assert max(h, floor)*factor > 24*room
            if h <= h0:
                debit = loss(h, d, w, case)
                assert debit < surplus, (h, d, w, debit, surplus)
                if debit > worst:
                    worst, arg = debit, (h, d, w)
    print(f"  degree pairs={pairs} maximum loss={worst} at {arg} margin={surplus-worst}")
    print(f"  first failure >= {N-agreement+1}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for this certificate.")
    assert BUDGET == BLS//2**128 and N == 2**30
    controls()
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "third"
        source = Path(__file__).with_name("probe_mca_third_rank.cpp")
        subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        str(source), "-o", str(exe)], check=True)
        for case in CASES:
            assert N % case[0] == 0 and N//case[0] < case[1] <= N
            print(f"1/{case[0]} A={case[1]}")
            verify(read_profiles(exe, case), case)
