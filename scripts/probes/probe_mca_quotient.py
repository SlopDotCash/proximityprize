"""Integer certificates for MCA interpolation modulo a remaining product.

Run python3 -B scripts/probes/probe_mca_quotient.py. Uses one C++17 process
for the local rank sums and Python integers for all weighted accumulations.
See docs/research/proximity-gap/mca-quotient.md for the proof and scope.
"""
import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from math import isqrt
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from probe_mca_prolonged_jets import capped, rank
from probe_mca_toric_graph import volume4
from probe_sponsor_mca_shortened_jets import BLS, BUDGET, N

# Rate denominator, agreement, primary and auxiliary (m,w,a,v,h), dilation.
CASES = (
    (2, 731866522, (868, 394, 188, 1183, 1083973),
     (11718, 5319, 2538, 15974, 4680814), 14),
    (4, 488192247, (1512, 966, 474, 2749, 523933),
     (13608, 8694, 4266, 24748, 9016744), 18),
    (8, 326336848, (1234, 962, 428, 3000, 3961904),
     (11723, 9139, 4066, 28503, 13938395), 10),
    (16, 219208651, (1524, 1446, 588, 4977, 8443258),
     (14478, 13737, 5586, 47289, 29753002), 10),
)
SCALE = 2**20


def root(x):
    """Lower endpoint on the 1/SCALE grid for the positive fourth root."""
    y = isqrt(isqrt(int(x * SCALE**4)))
    assert y**4 <= x * SCALE**4 < (y+1)**4
    return y


def volume(h, v, w, a):
    assert h > v > w > 2*a > 0
    return volume4(h, v, w, a)


def bounds(den, agreement, primary, auxiliary, dilation):
    k = N // den
    assert N % den == 0 and 4 <= k < agreement <= N
    for m, w, a, v, h in (primary, auxiliary):
        assert 0 < (k-1)*v < m*agreement < BLS
        assert BLS > h > v > w+1 > 2*(a+1) > 2 and v < k
    _, w, a, v, h = primary
    _, W, L, V, H = auxiliary
    q = w+1
    assert H <= dilation*h and V <= dilation*v
    assert W <= dilation*q and L <= dilation*(a+1)
    u = Fraction(2*k*N, agreement)
    assert u*h >= N-agreement+1 and k*den >= N-agreement+1
    p = volume(h, v, q, a+1)
    first = 3*q*(h*(2*v-q)-v*v)+q**3
    zero = 2*h*v-v*v
    exceptional = 4*h + ((1+dilation)*p+first)*(u*u+u+1) + zero*(u+1)
    assert exceptional < BUDGET
    g = root((BUDGET-exceptional)/(4*k**3))
    total = exceptional + Fraction(4*k**3*g**4, SCALE**4)
    assert total <= BUDGET
    top = root(volume(H+4, V+3, W+3, L+1)) + 1
    bottom = root(volume(H+4-den, V+3, W+1, L-1))
    step = g+bottom-top
    assert 0 < step < top
    stop = (top+step-1)//step
    assert (stop-1)*step < top <= stop*step
    cost = sum((top-i*step)**4 for i in range(1, stop))
    loss = Fraction((agreement-k+1)*cost, 24*SCALE**4)
    print(f"1/{den} A={agreement} upper={top} lower={bottom} regular={g} stop={stop}")
    print(f"  quartic sum={cost} remaining budget={int(BUDGET-total)}", flush=True)
    return loss


def read_layers(lines, row, control=False):
    m, w, a, v, h = row
    count = moment = ranks = 0
    for t in range(v+1):
        i, columns, charge = map(int, next(lines).split())
        assert i == t and columns == capped(t, w+1, a)
        assert 0 <= charge <= (m+w)*columns
        if control or t in (0, 1, w//2, w, v//2, v):
            assert charge == sum(rank(t, s, m, w, a) for s in range(-w, m-t))
        count += (h+1-t)*columns
        moment += t*(h+1-t)*columns
        ranks += (h+1-t)*charge
    return count, moment, ranks


def verify(binary):
    controls = [(m, w, a, 13, 14) for m in (3, 8, 12) for w in range(1, 12)
                for a in range(w//2+1)]
    rows = controls + [row for case in CASES for row in case[2:4]]
    data = "".join(" ".join(map(str, row[:4]))+"\n" for row in rows)
    with subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True) as proc:
        proc.stdin.write(data)
        proc.stdin.close()
        for row in controls:
            read_layers(proc.stdout, row, True)
        for case in CASES:
            den, agreement = case[:2]
            loss = bounds(*case)
            for row, debit in zip(case[2:4], (0, loss), strict=True):
                c, t, r = read_layers(proc.stdout, row)
                surplus = row[0]*agreement*c - (N//den-1)*t - N*r
                assert surplus > debit
                print(f"  moments={c} {t} {r} surplus={surplus} margin={int(surplus-debit)}")
            print(f"  first failure >= {N-agreement+1}", flush=True)
        assert proc.stdout.read() == "" and proc.wait() == 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for this certificate.")
    assert BUDGET == BLS // 2**128 and N == 2**30
    assert tuple(case[0] for case in CASES) == (2, 4, 8, 16)
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "rank"
        source = Path(__file__).with_name("probe_mca_quotient_rank.cpp")
        subprocess.run(["c++", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                        "-O3", str(source), "-o", str(exe)], check=True)
        verify(exe)
