"""Exact grade-by-grade weight-eleven certificates; see graded-eleven.md.

The existing cone counter and Newton-state generator are reused. All new
mathematical checks raise explicit errors; inherited checks require normal
Python. No optimizer or external package is needed for replay.
"""

import argparse
import json
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import ceil
from pathlib import Path
from unittest.mock import patch
from . import early_eleven as early, late_eleven as late, degree_26_half as old26

nr, sig, ep = late.nr, late.signed, late.ep
N, D, M = 2**30, 2**29 - 1, 10**9
DATA = Path(__file__).with_suffix(".json")


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def restore(r, p, d):
    """Restore every possible singleton multiplicity group, exactly once."""
    slack = d - r - sum(p)
    absent = [j for j in range(1, slack + 1) if j not in p]
    for n in range(len(absent) + 1):
        for extra in combinations(absent, n):
            if sum(extra) <= slack:
                yield tuple(sorted(p + extra))


@cache
def joint_states(r, p, centres, zero_mask):
    """Newton states with all chosen mean tests imposed simultaneously."""
    lam, ds, pairs = nr.params(p)
    losses = late.hh.BANDS[r] + (0,) * (1 + sum(p))
    result = set()
    for U, V, charges, chain in nr.configs(ds, pairs):
        u = 0
        v = sum(lam[i] * V[i] for i in range(len(ds)))
        faces = [(u, v)]
        for t, s, ct in chain:
            pl = sum(lam[i] * ct[i] for i in range(len(ds)))
            if sum(ct) == 1:
                faces.extend((u + t * z, v - s * z) for z in range(1, pl))
            u += pl * t
            v -= pl * s
            faces.append((u, v))
        loss = [max(losses[h + a] - b for a, b in faces) for h in range(r + 1)]
        cuts = [(h, v) for h, v in enumerate(loss) if h == 0 or v != loss[h - 1]]
        for aa in product(*(range(U[i], ds[i] + 1 - V[i]) for i in range(len(ds)))):
            if any(
                zero_mask >> bit & 1 and aa[j] + V[j] == ds[j] - 1
                for bit, j in enumerate(centres)
            ):
                continue
            full = tuple(int(aa[i] + V[i] == ds[i]) for i in range(len(ds)))
            cc = (
                tuple(
                    aa[i] * (aa[j] - (i == j)) + z for (i, j), z in zip(pairs, charges)
                )
                + full
            )
            cc += tuple(
                0 if zero_mask >> bit & 1 else full[j] * aa[j]
                for bit, j in enumerate(centres)
            )
            x = sum(lam[i] * aa[i] for i in range(len(ds)))
            result.update((x + h + r - v, h, cc) for h, v in cuts)
    return result


@cache
def rank_debits(d, q, sp, mu):
    """Exact finite rank increments before the convex tangent relaxation."""
    m, W, v, c, *caps = sp
    shifted = (W - 11, v - d, c - q, *[h - mu for h in caps])
    top = sig.counts((m, *shifted))[3]
    values = tuple(top - sig.counts((m - g, *shifted))[3] for g in range(d + 12))
    require(
        values[0] == 0
        and all(values[g] - values[g - 1] <= values[1] for g in range(1, len(values))),
        "concave rank debits",
    )
    return values


def signed_margin(A, d, q, r, p, mu, row):
    """Recheck every state, including simultaneous centred-group alternatives."""
    require(
        len(row) in (3, 4) and (len(row) == 3 or row[3] == "exact"), "signed method"
    )
    sp, j, coeff = row[:3]
    centres = tuple(j) if isinstance(j, list) else (() if j == -1 else (j,))
    require(len(coeff) == 2 ** len(centres), "signed branch count")
    f, Y, z = sig.profile(d, 11, q, tuple(sp), mu if len(sp) > 4 else 0)
    require(0 < z < Y, "rank increment")
    lam, ds, pairs = nr.params(p)
    require(
        len(set(centres)) == len(centres)
        and all(0 <= j < len(ds) and ds[j] >= 2 for j in centres),
        "centred groups",
    )
    debits = (
        rank_debits(d, q, tuple(sp), mu)
        if len(row) == 4
        else tuple(z * g for g in range(d + 12))
    )
    gaps = []
    total = 0
    for zero_mask, co in enumerate(coeff):
        require(
            all(type(v) is int and v >= 0 for v in co), "nonnegative integer prices"
        )
        require(len(co) == len(pairs) + len(ds) + len(centres) + 1, "price length")
        H = co[-1]
        require(M * z <= H * Y <= M * Y, "content price")
        prices = list(co[len(pairs) : len(pairs) + len(ds)])
        bill = (N - A + D) * sum(prices)
        for (i, k), v in zip(pairs, co):
            bill += D * ds[i] * (ds[k] - (i == k)) * v
            prices[i] += (ds[k] - (i == k)) * v
            prices[k] += (ds[i] - (i == k)) * v
        for bit, j in enumerate(centres):
            val = co[len(pairs) + len(ds) + bit]
            bill += D * ds[j] * val
            prices[j] += ds[j] * val
        require(
            all(v <= H * shift_variable for v, shift_variable in zip(prices, lam)),
            "height prices",
        )
        states = joint_states(r, p, centres, zero_mask)
        if len(centres) <= 1:
            require(
                states == sig.states(r, p, centres[0] if centres else -1, zero_mask),
                "independent state reconstruction",
            )
        require(all(0 <= g <= d + 11 for g, _, _ in states), "bounded contact order")
        intercept = max(
            0,
            max(
                -(-M * debits[g] // Y) - h * H - sum(a * b for a, b in zip(cc, co[:-1]))
                for g, h, cc in states
            ),
        )
        require(
            all(
                (intercept + h * H + sum(a * b for a, b in zip(cc, co[:-1]))) * Y
                >= M * debits[g]
                for g, h, cc in states
            ),
            "local signed domination",
        )
        bill += (d - r - sum(p)) * D * H + N * intercept
        gaps.append((M * f - Y * bill) // (M * Y))
        total += len(states)
    return min(gaps), total


class Replay:
    def __init__(self, A):
        self.A = A
        self.G = A - D + 4
        Z, S, J, K, ell = nr.setup(nr.SPEC)
        self.source = Z, S + nr.m * (A - nr.A) * Z, J, K, ell
        _, self.earlyrows, over = early.ex.certificates()
        self.short = early.prices(nr) | early.prices(late.hh)
        self.long = early.prices(sig) | over
        self.rows26 = {
            (r, tuple(p)): row for r, p, row in json.loads(old26.DATA.read_text())
        }
        self.rows27 = late.load_rows(
            json.loads(Path(late.__file__).with_suffix(".json").read_text())["27"]
        )
        sk, _, _ = early.ex.certificates()
        self.skip = {(r, p) for r, p in sk if r + sum(p) <= 25}
        with patch.multiple(nr, A=early.A, G=early.G, alpha=F(early.A, N)):
            self.new = early.moments(self.skip, over)
        require(Counter(r for r, p in self.new) == {10: 10, 11: 12}, "early routing")
        self.extra = json.loads(DATA.read_text())
        self.report = []

    @cache
    def interval(self, d, mu):
        Z, S, J, K, ell = self.source
        L = early.mass(d, mu)
        U = max(1, self.G - S // L + 1000)
        slope = N * (ell * Z - J * ell**2 / 2)
        require(slope > 0, "positive variance coefficient")
        V = (
            self.G * L - S + (self.A + 1) * Z + N * F(K * ell, 12) + 100 * nr.m * Z
        ) / slope
        V = F(max(1, -(-V.numerator * 10**10 // V.denominator)), 10**10)
        T = (
            S
            + (int(N * ell * V) - self.A) * Z
            - N * (J * ell**2 * V / 2 + F(K * ell, 12))
        )
        require(0 < U < self.G and 0 < V < F(1, 144), "interval range")
        floors = ((S - (self.G - U) * L) // (nr.m * Z), (T - self.G * L) // (nr.m * Z))
        require(min(floors) > 0, "interpolation intervals")
        return U, V, L, floors

    def curve(self, d, mu, B, Q):
        U, V, L, _ = self.interval(d, mu)
        gap = (B - 2 - Q * N * V - U) // 1
        if gap > 0:
            return int(gap), 2
        Z, S, J, K, ell = self.source
        if S > self.G * L:
            return 1, 1
        margins = []
        for sections in range(2, 65):
            if Q == 0:
                return (1, sections) if B - 2 > U else (int(gap), 0)
            price = (B - 2 - U - 1000) / (N * Q)
            V = F(min(60000000, price.numerator * 10**10 // price.denominator), 10**10)
            if V <= 0:
                return int(gap), 0
            T = (
                S
                + (int(N * ell * V) - self.A) * Z
                - N * (J * ell**2 * V / 2 + F(K * ell, 12))
            )
            new = max(0, self.G - T // L + 1000)
            if new >= U:
                return int(gap), 0
            require(
                0 < V < F(1, 144) and B - 2 - Q * N * V > U, "iterated variance forcing"
            )
            require(T > (self.G - new) * L, "iterated interpolation")
            margins.append((B - 2 - Q * N * V - U) // 1)
            if new == 0:
                return int(min(margins)), sections
            U = new
        return int(gap), 0

    def candidates(self, d, r, p):
        for dd, rr, pp, row in self.extra:
            if (rr, tuple(pp)) == (r, p):
                yield row
        if d <= 25 and (r, early.stripped(p)) in self.skip | self.new:
            yield early.change(d, r, p, self.earlyrows, self.new)
        for bank in (self.rows26, self.rows27):
            row = bank.get((r, p))
            if row is not None and all(co[-1] <= M for co in row[2]):
                yield row
        lam, ds, pairs = nr.params(p)
        for sp in (
            (100000, 80000, 134800, 16000, 474000),
            (100000, 84026, 135988, 16964, 480000),
            (100000, 82000, 134800, 17000, 469000),
            (100000, 82000, 134544, 16800, 467817),
        ):
            for den in (2, 3):
                co = [
                    M * lam[i] // ((2 if ds[i] >= 11 else den) * (ds[i] - 1))
                    if i == j and ds[i] > 1
                    else 0
                    for i, j in pairs
                ]
                yield sp, -1, [co + [0] * len(ds) + [M]]

    def degree(self, d, search=False):
        moment_rows = states = branches = signedstates = 0
        mingap = 10**30
        minsign = 10**30
        failed = []
        used = []
        retained = set()
        maximum_sections = 2
        for t in range(3, d + 1):
            for r in range(3, min(11, t) + 1):
                for p in nr.parts(t - r):
                    retained.add((r, p))
                    ss = nr.data(r, p)
                    co = (self.short if t <= 21 else self.long).get(
                        (r, p)
                    ) or nr.default(p, ss)
                    B, Q, k = nr.row(r, p, co, ss)
                    require(Q >= 0, "variance price")
                    states += k
                    low = max(3 * d, 3 * t + 2 * r)
                    U, V, _, _ = self.interval(d, low)
                    gap, sections = self.curve(d, low, B, Q)
                    if sections:
                        maximum_sections = max(maximum_sections, sections)
                        moment_rows += 1
                        mingap = min(mingap, gap)
                        continue
                    for pp in restore(r, p, d):
                        for mu in range(
                            max(3 * d, 3 * (r + sum(pp)) + 2 * r), 3 * d + 23
                        ):
                            U, V, _, _ = self.interval(d, mu)
                            gap, sections = self.curve(d, mu, B, Q)
                            if sections:
                                maximum_sections = max(maximum_sections, sections)
                                mingap = min(mingap, gap)
                                continue
                            best = -(10**30)
                            bestrow = None
                            candidates = list(self.candidates(d, r, pp))
                            candidates += [
                                row + ["exact"]
                                for row in candidates
                                if len(row) == 3 and isinstance(row, list)
                            ]
                            for row in candidates:
                                try:
                                    val, nn = signed_margin(
                                        self.A, d, 1, r, pp, mu, row
                                    )
                                except (ArithmeticError, AssertionError):
                                    continue
                                if val > best:
                                    best, bestrow = val, row
                                if val > 0:
                                    val2, nn2 = signed_margin(
                                        self.A, d, 2, r, pp, mu, row
                                    )
                                    if val2 > 0:
                                        minsign = min(minsign, val, val2)
                                        branches += 2
                                        signedstates += nn + nn2
                                        used.append([d, r, list(pp), mu, row])
                                        break
                            else:
                                failed.append(
                                    [d, r, list(pp), mu, int(gap), best, bestrow]
                                )
        # Ordinary partitions independently recover exactly the retained set.
        ordinary = {
            (r, early.stripped(pp))
            for r in range(3, 12)
            for t in range(r, d + 1)
            for pp in early.partitions(t - r)
        }
        require(ordinary == retained, "all full and retained partitions")
        factor = max(4, maximum_sections)
        charge = ceil(ep.GRAPH * ep.phi(d, 11, factor * nr.v, factor * nr.W)) + 2 * d
        require(factor * max(nr.v, nr.W) < D + 1 - 2600, "summed section degrees")
        require(charge < late.pr.REMAINING, "population budget")
        info = dict(
            agreements=self.A,
            degree=d,
            retained=len(retained),
            moment_rows=moment_rows,
            moment_states=states,
            signed_comparisons=branches,
            signed_states=signedstates,
            minimum_moment=int(mingap),
            minimum_signed=minsign,
            maximum_sections=maximum_sections,
            charge=charge,
            failed=failed,
        )
        self.report.append(info)
        print(json.dumps(info), flush=True)
        if not search:
            require(not failed, ("unresolved degree", d, len(failed)))
        return used


def verify(hits, degrees=(22, 23, 24), search=False):
    require(__debug__, "Imported baseline checks require assertions enabled")
    require(722000000 <= hits <= 722349000, "marking range")
    require(all(22 <= d <= 27 for d in degrees), "degree range")
    require(
        6 * hits >= N and 10 * (hits - D - 1) >= N and 4 * nr.v < D + 1 - 2600,
        "geometric guards",
    )
    require(late.hh.bands(11) == (63, 170), "weight-eleven loss bands")
    ctr = sig.dp.cached_counter()
    with (
        patch.object(ep.hl, "count", ctr),
        patch.object(sig.dp.h.tc, "count", ctr),
        patch.multiple(
            nr, A=hits, G=hits - D + 4, alpha=F(hits, N), BANDS=late.hh.BANDS
        ),
        patch.multiple(sig, A=hits, G=hits - D + 4),
        patch.object(sig.tr, "BANDS", late.hh.BANDS),
    ):
        # Source and curvature are certified at their original marking first.
        with patch.multiple(
            nr, A=722000000, G=722000000 - D + 4, alpha=F(722000000, N)
        ):
            replay = Replay(hits)
        used = []
        for d in degrees:
            used.extend(replay.degree(d, search))
    return replay.report, used


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--hits", type=int, default=722298000)
    parser.add_argument("--degrees", type=int, nargs="+", default=[22, 23, 24])
    parser.add_argument("--search", action="store_true")
    parser.add_argument("--report")
    parser.add_argument("--used")
    args = parser.parse_args()
    report, used = verify(args.hits, args.degrees, args.search)
    if args.report:
        Path(args.report).write_text(json.dumps(report, indent=2) + "\n")
    if args.used:
        Path(args.used).write_text(json.dumps(used) + "\n")
    print(
        "These are equation-stratum bounds; no complete production list or MCA threshold is claimed."
    )


if __name__ == "__main__":
    main()
