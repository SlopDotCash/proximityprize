#!/usr/bin/env python3
"""Arithmetic of the arbitrary six-head bound and the four-cubic exclusion."""
# SPDX-License-Identifier: MIT OR Apache-2.0
from argparse import Action, ArgumentParser
from collections import Counter
from itertools import combinations
from math import comb, prod

if __package__:
    from .probe_list_quotients_transfer import P2, certify
else:
    from probe_list_quotients_transfer import P2, certify


S = 2**26
N = 16 * S
K = N // 2
T = 21 * S // 2 + 1


def cubics():
    """Normalize one point of the first fiber to 1 and exhaust the two pole sets."""
    z = pow(certify(P2), (P2 - 1) // 16, P2)
    sites = tuple(pow(z, i, P2) for i in range(16))
    assert pow(z, 8, P2) == P2 - 1 and len(set(sites)) == 16
    values = {sum(1 << i for i in a): tuple(prod(x - sites[i] for i in a) % P2
                                            for x in sites)
              for a in combinations(range(16), 3)}
    reciprocals = {b: tuple(pow(y, -1, P2) if y else 0 for y in f) for b, f in values.items()}
    count = Counter()
    for a, f in values.items():
        if not (a & 1):
            continue
        for b, inv in reciprocals.items():
            if a & b:
                continue
            hits = Counter(u * v % P2 for u, v in zip(f, inv, strict=True) if u and v)
            assert max(hits.values()) <= 3
            count[sum(h == 3 for h in hits.values())] += 1
    assert sum(count.values()) == comb(15, 2) * comb(13, 3)
    assert count == {0: 29958, 1: 72}
    print("Four-cubic test, extra full fibers", sorted(count.items()))


def check():
    assert N == 2**30 and P2 // 2**128 == 2 * N
    e = N - T
    assert 5 * (e + 1) + 1 + e // 2 < (63 * S) // 2
    assert 6 * (T - 1) == 63 * S
    assert 4 * 63 * S - 10 * (N - (31 * S // 10 + 1)) > 15 * (K - 1)
    layouts = []
    for D in range(8):
        cap = (8 - D) * S - 1
        # A tetrahedron cannot have enough determinant zeros, and any
        # nonzero triangle coordinate minor has to use all 2D of them.
        assert 4 * (T - 1) > N + 3 * cap + 3 * D * S + 3 * 16 * 6 * 2048
        assert 3 * (T - 1) > N + 2 * cap + (2 * D - 1) * S + 2 * 16 * 3 * 2048
        # Five collinear.
        assert 56 - 3 * D + 3 * (D + 2) < 63
        assert 15 * (D + 3) > 20 * D
        for blanks in range(17):
            q, rem = divmod(16 - blanks + 2 * D, 3)
            if rem or 6 * q + blanks + 5 * (8 - D) < 63:
                continue
            assert D + blanks <= 7 and q >= D + 3
            regular = 6 * q + 3 * blanks
            assert (regular + 3 * (8 - D)) * S - 2 < 63 * S
        for n3 in range(17):
            for n4 in range(17 - n3):
                if 4 * (D + 3) <= 3 * n3 + 4 * n4 and 3 * n3 + 6 * n4 <= 6 * D:
                    layouts.append((D, n3, n4))
    assert layouts == [(6, 12, 0), (7, 12, 1), (7, 14, 0)]
    assert 7 % 2 == 1  # Pairwise sums of four omission counts cannot all be 7.
    print("Four-collinear cases", layouts)
    for g in range(1, 2049):
        m = 1 if g == 1 else 3 * g
        assert 3 * m + 3 - 4 * g >= 2 and m + 1 >= 2 * g
        deficit = S // 2 - 2 - max(0, 2 * m - 4 * g)
        assert S - 2 * deficit > 2 * g
    cubics()
    print("Earlier overflow excluded in the stated class. First failure", N - T + 1)


def solver_check():
    """Optional second check of the integer implications."""
    import z3
    d, b, q, a, h, j, g, m, y, z = z3.Ints("degree blanks q raw hits roots g m n3 n4")
    total = [0 <= d, d <= 7, 0 <= b, b <= 16, q >= 0, h >= 63 * S, a >= 0, j >= 0,
             j <= (8 - d) * S - 1, h <= a * S + 5 * (8 - d) * S]
    ordinary = [*total, 3 * q == 16 - b + 2 * d, a == 6 * q + b]
    cases = [
        ("five collinear", [*total, a == 3 * q + 16 + 2 * d, 15 * q <= 20 * d]),
        ("large degree and blanks", [*ordinary, d + b > 7]),
        ("four collinear", [0 <= d, d <= 7, y >= 0, z >= 0, y + z <= 16,
                            3*y + 4*z >= 4*(d+3), 3*y + 6*z <= 6*d,
                            *[z3.Or(d != i, y != t, z != u) for i, t, u in
                              [(6, 12, 0), (7, 12, 1), (7, 14, 0)]]]),
        ("no four collinear", [*ordinary, g >= 1, m >= 1, z3.Or(g == 1, m >= 3*g),
                                z3.Or(h <= (a+2*b)*S + 3*j,
                                      z3.And(j <= (8-d)*S-m-1,
                                             h <= (a+2*b)*S + 3*j + 4*g))]),
    ]
    for name, constraints in cases:
        solver = z3.Solver()
        solver.add(*constraints)
        assert solver.check() == z3.unsat
        print("Integer exclusion", name)


class _SingleFlagAction(Action):
    """Store ``True``, refusing a repeated flag.

    Plain ``store_true`` silently accepts the flag twice, so a
    duplicated flag in a scripted invocation is indistinguishable
    from a single deliberate one. The flag names one switch, so a
    second spelling is ambiguous, not an override.
    """

    def __init__(self, option_strings, dest, default=False, required=False,
                 help=None):
        super().__init__(
            option_strings=option_strings, dest=dest, nargs=0,
            const=True, default=default, required=required, help=help,
        )

    def __call__(self, parser, namespace, values, option_string=None):
        if getattr(namespace, "_seen_single_flags", None) is None:
            namespace._seen_single_flags = set()
        if self.dest in namespace._seen_single_flags:
            parser.error(f"argument {option_string}: may only be given once")
        namespace._seen_single_flags.add(self.dest)
        setattr(namespace, self.dest, True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--smt", action=_SingleFlagAction, help="check integer contradictions with Z3")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Use Python without -O")
    check()
    if args.smt:
        solver_check()
