#!/usr/bin/env python3
"""s16_l08_cubic_twist.py -- the first step of the odd-degree chain on mu_n < F_p^x (lane 08).

Two-parameter sums        S(a,b)   = sum_{x in mu_n} e_p(a x + b x^3)        (real, -1 in mu_n)
linear energy             E_r      = (1/p)   sum_a     S(a,0)^(2r)          (`rEnergy mu_n r`)
system {1,3} count        J_r      = (1/p^2) sum_{a,b} S(a,b)^(2r)
twisted energy            E_r^(b)  = (1/p)   sum_a     S(a,b)^(2r)
                                   = sum over solutions of sum x = sum y of e_p(b (sum x^3 - sum y^3))
characteristic zero       E0_r     (every characteristic-zero solution of the linear equation
                                    satisfies the cubic one, so it is counted in all three)
Exact relations:  J_r = (1/p) sum_b E_r^(b),   E_r^(0) = E_r,   hence with W_r = E_r - E0_r and
W2_r = J_r - E0_r:
        W_r = p W2_r - sum_{b != 0} (E_r^(b) - E0_r).
E_r - J_r is the number of solutions of the linear equation that violate the cubic one.

The probe computes S(a,b) for all (a,b) by a two-dimensional FFT of the indicator of
{(x, x^3)} (float64; the moment sums are integers and are recovered by rounding, with the
rounding distance reported), and prints
  * W_r against n^(2r)/p and W2_r against n^(2r)/p^2 (is the two-parameter family equidistributed
    to the second order?),
  * mean, standard deviation, minimum and maximum over b != 0 of E_r^(b) - E0_r,
  * the largest S(a,b)^2/n on the axis b = 0, on the axis a = 0, and off the axes, with the
    values 2 ln(p/n) and 2 ln(p^2/n) expected for p/n and p^2/n independent Gaussian orbits,
  * the number of orbits off the axes with S^2/n above the on-axis maximum.

The last column is the factor lost by a POINTWISE lower bound on the twisted energies: from
E_r = p J_r - sum_{b != 0} E_r^(b) and E_r^(b) >= E0_r - delta for all b != 0 one gets only
W_r <= p W2_r + (p-1) delta, and with the true delta = max(0, -min_b (E^(b) - E0)) the right side is
"loss" times W_r (plus p W2_r).

Usage: python3 s16_l08_cubic_twist.py --n 32 --lo 900 --hi 2600 --count 12 --R 5
Needs numpy.
"""
import argparse
import math
import sys

import numpy as np

sys.path.insert(0, ".")
from s16_l08_dc_fluctuation import char0_energies, is_prime  # noqa: E402


def subgroup(n, p):
    for h in range(2, p):
        g = pow(h, (p - 1) // n, p)
        if pow(g, n // 2, p) == p - 1:
            return [pow(g, i, p) for i in range(n)]
    raise ValueError


def run(n, p, R, E0):
    G = subgroup(n, p)
    ind = np.zeros((p, p))
    for x in G:
        ind[x, pow(x, 3, p)] = 1.0
    S = np.fft.fft2(ind)
    assert float(np.max(np.abs(S.imag))) < 1e-6
    y = S.real ** 2 / n                      # y[a, b] = S(a,b)^2 / n
    out = []
    pw = np.ones((p, p))
    worst_round = 0.0
    for r in range(1, R + 1):
        pw *= y
        col = pw.sum(axis=0) * (n ** r) / p   # col[b] = E_r^(b)
        Er = col[0]
        Jr = col.sum() / p
        worst_round = max(worst_round, abs(Er - round(Er)), abs(Jr - round(Jr)))
        tw = col[1:] - E0[r]
        out.append((r, round(Er), round(Jr), float(tw.mean()), float(tw.std()), float(tw.min()), float(tw.max())))
    on_b0 = float(y[1:, 0].max())
    on_a0 = float(y[0, 1:].max())
    off = y[1:, 1:]
    off_max = float(off.max())
    n_above = int((off > max(on_b0, on_a0)).sum()) // n
    print("n=%d p=%d theta=%.3f  max S^2/n: axis b=0 %.2f, axis a=0 %.2f (2 ln(p/n)=%.2f); off axes %.2f"
          " (2 ln(p^2/n)=%.2f); off-axis orbits above the axis maximum: %d of %d; rounding distance %.1e"
          % (n, p, math.log(n) / math.log(p), on_b0, on_a0, 2 * math.log(p / n), off_max,
             2 * math.log(p * p / n), n_above, (p - 1) * (p - 1) // n, worst_round))
    for r, Er, Jr, mean, sd, mn, mx in out:
        if r == 1:
            continue
        W, W2 = Er - E0[r], Jr - E0[r]
        print("   r=%d E0=%d  W=E-E0=%d (n^2r/p=%.1f)  W2=J-E0=%d (n^2r/p^2=%.2f)  E-J=%d |"
              " twisted E^(b)-E0 over b!=0: mean=%.2f sd=%.1f min=%.1f max=%.1f  sd/W=%.3f"
              "  pointwise loss (p-1)max(0,-min)/W=%.1f"
              % (r, E0[r], W, n ** (2 * r) / p, W2, n ** (2 * r) / p ** 2, Er - Jr, mean, sd, mn, mx,
                 sd / W if W else float("nan"),
                 (p - 1) * max(0.0, -mn) / W if W else float("nan")))
        assert W >= 0 and W2 >= 0 and Er >= Jr
        # exact relation W = p W2 - sum_{b != 0} (E^(b) - E0)
        # (float64 tolerance: relative to the size of the summed twisted energies)
        tol = 1e-12 * (p - 1) * max(E0[r], float(np.max(np.abs(tw)))) + 1e-6 * abs(W) + 1.0
        assert abs(W - (p * W2 - mean * (p - 1))) < tol, (W, W2, mean, tol)
    return out


class _SingleValueAction(argparse.Action):
    """Store one value, refusing a repeated option.

    Plain ``store`` is last-wins, so a repeated option silently
    re-aims the run at the second value and drops the first. Each
    such option names one value, so a second spelling is ambiguous,
    not an override. Seen options are tracked on the parser, not the
    namespace, so ``vars(args)`` stays exactly the declared options.
    """

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(parser, "_seen_single_options", None)
        if seen is None:
            seen = set()
            parser._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, values)


def main():
    ap = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    ap.add_argument("--n", action=_SingleValueAction, type=int, default=32)
    ap.add_argument("--lo", action=_SingleValueAction, type=int, default=900)
    ap.add_argument("--hi", action=_SingleValueAction, type=int, default=2600)
    ap.add_argument("--count", action=_SingleValueAction, type=int, default=12)
    ap.add_argument("--R", action=_SingleValueAction, type=int, default=5)
    a = ap.parse_args()
    E0 = char0_energies(a.n, a.R)
    ps = [q for q in range(a.lo - a.lo % a.n + 1, a.hi, a.n) if q >= a.lo and is_prime(q)]
    if len(ps) > a.count:
        ps = [ps[i * len(ps) // a.count] for i in range(a.count)]
    print("# n=%d, primes %s, depths 2..%d" % (a.n, ps, a.R))
    for p in ps:
        run(a.n, p, a.R, E0)


if __name__ == "__main__":
    main()
