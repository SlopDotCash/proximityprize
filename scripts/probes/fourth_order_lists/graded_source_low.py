"""Grade-aware moment support, plus a larger signed source at weight ten."""

from fractions import Fraction as F
from unittest.mock import patch

from . import fibre_low_weight as low
from . import switching_contact as sc
from .graded_source_half import A, check


def run():
    u = low.af.e.u
    s = low.af.s
    nr = s.nr
    old_schedule = nr.schedule
    cd = low.cd
    old_cd = cd.schedule
    old_check = u.nw.check_row
    old_verify = s.verify
    prices = {}
    records = {}
    signed = []

    def track(r, p, row):
        result = old_check(r, p, row)
        prices[r, p] = (F(result[0]), F(row[2], u.M))
        return result

    def by_grade(src, curves, L, hits, m, safety=10000, limit=200):
        if m != low.SOURCE8[0]:
            return old_cd(src, curves, L, hits, m, safety=safety, limit=limit)
        d = next(d for d in (21, 22) if L == cd.mass(low.SOURCE8, d, 8, 1, 3 * d))
        check(hits == A and safety == 2000, "graded schedule marking")
        grouped = {}
        omitted = {(8, p) for dd, p, *_ in u.DIRECT if d == dd}
        for (r, p), curve in prices.items():
            if (r, p) in omitted or r + sum(p) > d:
                continue
            mu = max(3 * d, 3 * (r + sum(p)) + 2 * r)
            grouped.setdefault(mu, []).append(curve)
        check(
            sum(map(len, grouped.values())) == {21: 790, 22: 984}[d], "partition cover"
        )
        check(
            set(curves) == {c for group in grouped.values() for c in group},
            "curve cover",
        )
        best = []
        cases = []
        for grade, group in sorted(grouped.items()):
            mass = cd.mass(low.SOURCE8, d, 8, 1, grade)
            seq = old_cd(src, group, mass, hits, m, safety=2000)
            check(bool(seq) and seq[-1][1] == 0, ("graded moment", d, grade))
            cases.append([grade, len(group), mass, seq])
            if len(seq) > len(best):
                best = seq
        records[d] = cases
        print("graded weight8", d, len(cases), len(best), flush=True)
        # Only the number of sections of the longest schedule is charged.
        return best

    def revised(source, B, Q, L, *args, **kwargs):
        out = old_schedule(source, B, Q, L, *args, **kwargs)
        if out or args or kwargs or Q != 29 or L != nr.mass(25, 87):
            return out
        mass = cd.mass(low.SOURCEM, 25, 9, 1, 87)
        src = cd.source(low.SOURCEM, A)
        seq = old_cd(src, [(B, Q)], mass, A, low.SOURCEM[0], safety=1000)
        check(bool(seq), "19-root schedule")
        records["19"] = {"rows": seq, "source": src, "B": B, "Q": Q, "mass": mass}
        return seq

    def verify(hits):
        old = s.old
        base = old.comparisons

        def extend(un, rows):
            for key, row in rows.items():
                w, d, q, r, p, mu = key
                if (w, d, r, p) != (10, 24, 8, (1,) * 8 + (2,) * 4):
                    continue
                sp = [200000, 168052, 271976, 33928]
                alt = [sp, *row[1:]]
                margin = min(old.signed(d, w, q, r, p, mu, alt))
                if margin > 0:
                    rows[key] = alt
                    signed.append((key, alt, margin))
            print("altered signed", len(signed), [r[2] for r in signed], flush=True)
            return base(un, rows)

        with patch.object(old, "comparisons", extend):
            return old_verify(hits)

    sc.HITS = A
    with (
        patch.object(u.nw, "check_row", track),
        patch.object(cd, "schedule", by_grade),
        patch.object(nr, "schedule", revised),
        patch.object(s, "verify", verify),
    ):
        result = sc.low_part()
    check(set(records) == {21, 22, "19"}, "all shifts")
    check(len(signed) == 10 and min(v for _, _, v in signed) > 0, "ten signed rows")
    result["graded_ranges"] = records
    result["larger_signed"] = signed
    return result
