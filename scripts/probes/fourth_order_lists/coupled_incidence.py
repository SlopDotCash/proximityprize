"""Four-rate certificate combining full-tail ranks and coupled deletion charges.

Exact Python integers and Fractions throughout. All rank bounds are regenerated
by the C++ counter. Numerical profiles are candidate parameters, not assumed
ranks or assumed validity. See coupled-incidence.md for the proof boundary.
"""

import argparse
import hashlib
import json
import os
import sys
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, comb, factorial, prod
from pathlib import Path

if __package__:
    from . import filtered_incidence as fi
    from .full_planes import FullPlaneBoard, compile_counter
else:
    import filtered_incidence as fi
    from full_planes import FullPlaneBoard, compile_counter

# l, power-map parameter, residual total-degree caps at weights 4 and 8 onward.
# Source support is truncated automatically to floor(m*A/(k-1)).
PARAMETERS = (
    (39, 50, (20, 18, 14, 8), ()),
    (44, 49, (26, 24, 22, 18, 14, 8), (0, 4)),
    (64, 55, (33, 31, 28, 25, 22, 17, 10), (0, 5)),
    (67, 67, (41, 39, 36, 33, 29, 24, 17, 9), (21, 14, 7)),
)


def first(j, D, W, a, b):
    if D <= 0 or W <= 0:
        return F(0)
    H = sum((F(1, i) for i in range(1, j + 1)), F(0))
    value = a * W**j + j * b * D * W ** (j - 1) - H * b * W**j
    value -= sum(
        F((-1) ** i * comb(j, i), i) * (b - i * a) * max(0, W - i * D) ** j
        for i in range(1, j + 1)
    )
    return value / factorial(j)


def second(j, D, W, a, b, c, e):
    if D <= 0 or W <= 0:
        return F(0)
    H = sum((F(1, i) for i in range(1, j + 1)), F(0))
    value = (
        (a * e + c * b) * W ** (j - 1)
        + (j - 1) * b * e * D * W ** (j - 2)
        - H * b * e * W ** (j - 1)
    )
    value -= sum(
        F((-1) ** i * comb(j, i), i)
        * (b - i * a)
        * (e - i * c)
        * max(0, W - i * D) ** (j - 1)
        for i in range(1, j + 1)
    )
    return value / factorial(j)


def linear(A, d, w):
    pole = (
        F(A, fi.N)
        * (fi.volume(4, d, w) - first(4, max(d - 1, 1) - 1, w - 7, d - 1, w - 4))
        if w >= 7
        else 0
    )
    return max(fi.volume(3, d, w), pole)


def quadratic(d, w):
    value = fi.volume(5, d, w) - second(5, max(d - 1, 1) - 1, w - 8, d, w, d - 1, w - 4)
    assert value >= 0
    return value


def deletion(s, t, v, W):
    """Phi_4 in the chamber Fcap<=Ecap, linear in aggregate deleted degrees."""
    if s < 1 or t < 4:
        return F(0)
    E, C = max(1, 2 * (s - 1)), max(1, 2 * t - 7)
    assert C <= E, ("deletion chamber unsupported", s, t)
    # Positive directional coefficients justify using upper degree budgets.
    assert 3 * E - F(25, 12) * C >= 0
    return F(C * C, 24) * (C * (s * W + v * t) + (3 * E - F(25, 12) * C) * t * W)


def coupled_charge(
    den,
    A,
    primary,
    auxiliary,
    one,
    two,
    *,
    linear_bound=linear,
    quadratic_bound=quadratic,
):
    _m4, W4, v4, l, b = primary
    _, W, v, _ = auxiliary
    d0, w0 = v4 // l, W4 // l
    B = F((fi.N // den) * fi.N, A)
    j, jp = 10 * d0 + b * w0, 10 * v + b * W
    e = j - 10 - 3 * b
    old_deletion = F(
        j * jp * e * e * (e + 3 * (j + b)), prod(10 + i * b for i in range(5))
    )
    off = fi.hm.tq.base.charge(den, A, W4, v4, l, b, W, v) - old_deletion * B**3
    candidates = [(deletion(d0, w0, v, W) * B**3, ("empty", 0, 0, F(0)))]
    for q, limits in ((1, one), (2, two)):
        for w, top in enumerate(limits, 4 * q):
            for d in range((w + 3) // 4, top + 1):
                if d > d0 or w > w0:
                    continue
                assert (fi.N // den) * (d + 1) < fi.hm.tq.base.BLS
                multiplier = linear_bound(A, d, w) if q == 1 else quadratic_bound(d, w)
                if q == 2:
                    for s in range(4, w - 3):
                        for h in range((s + 3) // 4, d + 1 - (w - s + 3) // 4):
                            multiplier = max(
                                multiplier, linear(A, h, s) + linear(A, d - h, w - s)
                            )
                value = deletion(d0 - d, w0 - w, v, W) * B**3 + multiplier * B**4
                candidates.append(
                    (value, ("one" if q == 1 else "two", d, w, multiplier))
                )
    value, active = max(candidates)
    extras = (1 + W4 // l) * fi.N**2 if 0 in two else 0
    return off + value + extras, active, extras


def cuts_for(one, two):
    cuts = []
    for q, limits in ((1, one), (2, two)):
        for w, d in enumerate(limits, 4 * q):
            if d == 0:
                assert (q, w) == (2, 8)
                cuts.extend(((2, 8, 2, True), (12, 8, 2, False)))
            else:
                assert 4 * d >= w
                cuts.append((d + 1, w, q, False))
        w = 4 * q + len(limits)
        cuts.append(((w + 3) // 4, w, q, False))
    return cuts


class Certificate:
    def __init__(self, index, exe, primary_stride=8, auxiliary_stride=32):
        self.moments = lru_cache(maxsize=128)(self.moments)
        self.index = index
        _old_A, old_primary, aux, _, _ = fi.PROFILES[index]
        l, b, self.one, self.two = PARAMETERS[index]
        m4, W4, v4, _, _ = old_primary
        self.primary = (m4, W4, v4, l, b)
        self.aux = aux
        self.den = 2 ** (index + 1)
        self.k = fi.N // self.den
        self.D = self.k - 1
        self.first = FullPlaneBoard(m4, W4, v4, W4 // 4).recompute(exe, primary_stride)
        self.board = FullPlaneBoard(*aux).recompute(exe, auxiliary_stride)
        self.L = (self.D * self.first.moment + fi.N * self.first.r) // (
            self.first.z - 1
        ) + 1
        self.cuts = cuts_for(self.one, self.two)
        assert 4 <= l <= m4 and l**3 <= 108 * (l - 3) ** 2
        assert (
            b >= 10
            and 2 * v4 // l >= 2
            and 10 * (v4 // l) + b * (W4 // l) >= 10 + 4 * b
        )
        assert self.D * v4 < self.L
        assert (
            self.L * self.first.z - self.D * self.first.moment
            > fi.N * self.first.r + self.L
        )
        _m, W, v, _c = aux
        assert (
            max(l * (10 * v4 + b * W4), 2 * W + v + 1, 2 * W4 + v4 + 1, fi.N)
            < fi.hm.tq.base.BLS
        )

    def moments(self, v):
        _m, W, _, c = self.aux
        z = self.board.count(v, W, c)
        p = v * z - sum(self.board.count(t, W, c) for t in range(v))
        u = W * z - sum(self.board.count(v, w, c) for w in range(W))
        assert 0 <= u <= W * z
        return z, p, u

    def evaluate(self, A):
        assert 6 <= self.k < A < fi.N
        m4, _W4, _v4, l, _b = self.primary
        m, W, v, c = self.aux
        T = min(v, m * A // self.D)
        assert self.D * T <= m * A and T <= v
        self.board.v = T  # The rank on the larger support is a valid upper bound.
        z, p, u = self.moments(T)
        surplus = m * A * z - self.D * p + u - fi.N * self.board.r
        tests = []
        for d, w, q, sharp in self.cuts:
            gap = fi.gamma(A, self.D) + 8 if sharp else A - self.D + 4
            loss = fi.hm.loss(self.board, A, self.D, d, w, q, gap, shift=W)
            tests.append(
                {"cut": [d, w, q, sharp], "loss": loss, "margin": surplus - loss}
            )
        total, active, extras = coupled_charge(
            self.den, A, self.primary, (m, W, T, c), self.one, self.two
        )
        contact = m4 * A - self.L - (l - 1) * (A - self.D)
        worst = min(tests, key=lambda x: x["margin"])
        valid = worst["margin"] > 0 and contact >= 0 and total < fi.hm.tq.base.BLS
        return {
            "valid": valid,
            "rate": self.den,
            "A": A,
            "safe_errors": fi.N - A,
            "first_failure_at_least": fi.N - A + 1,
            "primary": self.primary,
            "rank_support": self.aux,
            "source_support": (m, W, T, c),
            "one": self.one,
            "two": self.two,
            "primary_L": self.L,
            "primary_contact_margin": contact,
            "source_dimension": m * A * z - self.D * p + u,
            "source_surplus": surplus,
            "jet_count": z,
            "degree_moment": p,
            "weight_moment": u,
            "cuts": tests,
            "critical_cut": worst,
            "total_charge": str(total),
            "total_charge_ceiling": ceil(total),
            "budget": fi.hm.tq.base.BLS,
            "active_charge": list(active[:3]) + [str(active[3])],
            "extras": extras,
        }

    def solve(self):
        m4, _, _, l, _ = self.primary
        lower = (self.L - (l - 1) * self.D + m4 - l) // (m4 - l + 1)
        upper = fi.PROFILES[self.index][0]
        assert self.evaluate(upper)["valid"]
        # Search is a candidate generator only. Final correctness uses explicit checks,
        # and no claim of global optimality or monotonicity of this predicate is made.
        while lower < upper:
            mid = (lower + upper) // 2
            if self.evaluate(mid)["valid"]:
                upper = mid
            else:
                lower = mid + 1
        result = self.evaluate(upper)
        assert result["valid"]
        result["previous"] = self.evaluate(upper - 1)
        result["primary_rank"] = self.first.audit
        result["auxiliary_rank"] = self.board.audit
        result["gain_over_base"] = fi.PROFILES[self.index][0] - upper
        return result



def _plain_int(value):
    """argparse type: plain decimal spelling only (optional '-', ASCII digits)."""
    text = value[1:] if value.startswith("-") else value
    if not text or not text.isascii() or not text.isdigit():
        raise argparse.ArgumentTypeError(
            f"expected plain decimal integer, got {value!r}")
    return int(value)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--rates", nargs="+", type=_plain_int, choices=(2, 4, 8, 16), default=[2, 4, 8, 16]
    )
    p.add_argument("--primary-stride", type=_plain_int, default=8)
    p.add_argument("--auxiliary-stride", type=_plain_int, default=32)
    p.add_argument("--work-dir", type=Path, default=None)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    if min(args.primary_stride, args.auxiliary_stride) <= 0:
        p.error("strides must be positive")
    if len(set(args.rates)) != len(args.rates):
        p.error("--rates must not repeat a rate")
    if args.work_dir is not None and (
            not args.work_dir.is_dir() or not os.access(args.work_dir, os.W_OK | os.X_OK)):
        p.error(f"--work-dir is not a writable directory: {args.work_dir}")
    if args.output is not None:
        # The output is written (and sources hashed) only after each
        # solve; refuse an unwritable path, or one naming a source
        # file it would clobber, before compiling anything.
        if args.output.is_symlink() or not args.output.parent.is_dir():
            p.error(f"--output is not a regular report path: {args.output}")
        if args.output.exists():
            if (not args.output.is_file() or args.output.stat().st_nlink > 1
                    or not os.access(args.output, os.W_OK)):
                p.error(f"--output must be a writable file without aliases: {args.output}")
        elif not os.access(args.output.parent, os.W_OK | os.X_OK):
            p.error(f"--output parent is not writable: {args.output}")
        sources = {f.resolve() for f in Path(__file__).parent.glob("*")
                   if f.suffix in (".py", ".cpp")}
        if args.output.resolve() in sources:
            p.error("--output must not overwrite a probe source file")
    records = []
    with compile_counter(args.work_dir) as exe:
        for den in args.rates:
            print(
                f"Regenerating both rank bounds for rate 1/{den}",
                file=sys.stderr,
                flush=True,
            )
            cert = Certificate(
                den.bit_length() - 2, exe, args.primary_stride, args.auxiliary_stride
            )
            result = cert.solve()
            records.append(result)
            print(json.dumps(result), flush=True)
            if args.output:
                hashes = {
                    f.name: hashlib.sha256(f.read_bytes()).hexdigest()
                    for f in sorted(Path(__file__).parent.glob("*"))
                    if f.suffix in (".py", ".cpp")
                }
                args.output.write_text(
                    json.dumps(
                        {"certificates": records, "source_sha256": hashes}, indent=2
                    )
                    + "\n"
                )


if __name__ == "__main__":
    main()
