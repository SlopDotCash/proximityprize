#!/usr/bin/env python3
"""Complete sixteenth-rate continuation using product contact and degree bridges.
Imports established lattice/endgame kernels; previous files remain unchanged.
Scope: n=2^30, k=2^26, injective prime-field grid, p>=BLS, positive finite
width and original full nonjoint supports. Written geometric inputs remain.
"""

if __package__:
    from . import probe_ten_degree_bridge_03g as ten_bridge
    from . import probe_degree_ladder_sections_03g as ladders
    from . import probe_sixteenth_combined_endgame as p
    from . import probe_multisection_prices_03f as retained
else:
    import probe_ten_degree_bridge_03g as ten_bridge
    import probe_degree_ladder_sections_03g as ladders
    import probe_sixteenth_combined_endgame as p
    import probe_multisection_prices_03f as retained


def main():
    p.configure(213571000)
    c = p.c
    # New degree bridge plus coverage-preserving ordinary range changes.

    p.routing_controls()
    ten_bridge.A = c.A
    ten_bridge.bridge()
    for ix, row in enumerate(c.UNIFORM):
        name, m, W, H, L, U, cs = row
        if name == "primary":
            H = 5700
        if name == "early":
            H = 10800
        if name == "ten":
            cs = [
                (4, 4, 10, 8, 1, 5 * c.D // 3),
                (4, 4, 10, 9, 1, 2 * c.D),
                (4, 4, 10, 13),
            ]
        if name == "base":
            newcs = []
            for x, y, w, t, *opts in cs:
                a, eta = opts + [1, c.A - c.D][len(opts) :]
                if t == 8 and eta == c.A - c.D:
                    newcs.extend(
                        (x, y, w, tt, a, ee)
                        for tt, ee in ((8, 5 * c.D // 3), (9, 2 * c.D), (10, c.A - c.D))
                    )
                elif (w, t, a) == (6, 28, 2):
                    newcs.append((x, y, w, 29, a))
                else:
                    newcs.append((x, y, w, t, *opts))
            cs = newcs
        if name == "nine2":
            cs = [(3, 3, 9, 16, 2)]
        if name == "quadratic":
            cs = [(3, 3, 8, 21, 2), (3, 3, 7, 25, 2)]
        if name in ("short8", "short8d", "short6", "short7", "short6d", "early_height"):
            inc = {
                "short8": 6,
                "short8d": 8,
                "short6": 0,
                "short7": 0,
                "short6d": 5,
                "early_height": 0,
            }[name]
            temp = []
            for x, y, w, t, *opts in cs:
                if t == 4 and not opts:
                    temp.extend(
                        (x + inc, y, w, tt, 1, ee)
                        for tt, ee in (
                            (4, 4 * c.D // 3),
                            (8, 5 * c.D // 3),
                            (9, 2 * c.D),
                            (10, c.A - c.D),
                        )
                    )
                else:
                    temp.append((x + inc, y, w, t, *opts))
            cs = temp
        c.UNIFORM[ix] = (name, m, W, H, L, U, cs)
    c.g0 = (5700, (80 * c.A - 1) // c.D, 94)
    c.NINE_END = 16
    c.SIGNED_INTERVALS.append((22, 15, 121150, 15 * c.D, 16 * c.D))
    old = c.mixed
    row = c.SIGNED_BODIES[25]
    new = (row[0], 20, *row[2:])
    idx = len(c.SIGNED_BODIES)
    c.SIGNED_BODIES.append(new)
    c.SIGNED_INTERVAL_CAP[new] = c.SIGNED_INTERVAL_CAP[row]
    c.REBATES[new] = c.REBATES[row]
    c.SIGNED_INTERVALS.append((idx, 20, 1731865, 20 * c.D, 24 * c.D))
    ten = next(r for r in c.UNIFORM if r[0] == "ten")
    _, m, W, H, L, U, _ = ten
    tu = (H, (m * c.A - 1) // c.D, W)
    c.require(
        all(x <= y for x, y in zip(ten_bridge.SOURCE, (*tu, L, U))),
        "Ten section lies inside the ordinary envelope",
    )
    c.require(c.D % 3 == 0 and c.A - c.D > 2 * c.D, "integer degree windows")
    base = next(row[-1] for row in c.UNIFORM if row[0] == "base")
    for x, y, w, a in ((4, 4, 10, 2), (3, 3, 9, 3)):
        for t, allowance in ((8, 5 * c.D // 3), (9, 2 * c.D), (10, c.A - c.D)):
            c.require((x, y, w, t, a, allowance) in base, "three-piece Base routing")

    def price(k, A, g, u, ten_last=L):
        val = old(k, A, g, u)
        if 5 <= g[2] <= 8:
            val = min(val, c.plain_price(k, g, u))
        if g == c.g2 and u == tu:
            val = min(val, retained.price(k, A, g, u, ten_last))
        return val

    c.mixed = price
    # One exact index-eight row closes the degree-12 lower endpoint.
    new8 = (8, 3, 1350, 58783, 52456, 11512, 10000000000, 1863, 4)
    new8idx = len(c.SIGNED_BODIES)
    c.SIGNED_BODIES.append(new8)
    c.SIGNED_INTERVAL_CAP[new8] = 23278
    c.REBATES[new8] = 140
    c.SIGNED_INTERVALS.append((new8idx, 12, 160700, 12 * c.D, 21 * c.D))
    c.signed_intervals()
    rr = [r for r in c.SIGNED_INTERVALS if r[0] == idx]
    c.require(
        len(rr) == 1 and rr[0][3] <= 20 * c.D and rr[0][4] >= 24 * c.D,
        "new full quadratic window",
    )
    fees = p.linear.verify_sections(c.A)
    p.install_terminal_prices(fees)
    # New dense linear row has a different source and slope.
    p.linear.SOURCE = (16000000000, 611088, 226836, 51436, 102740)
    p.linear.SECTIONS = [(8, 20, 4, 7068, 25)]
    H, V, W, L, U = p.linear.SOURCE
    q0 = 241280
    i = 7068
    w = 8
    d = 20
    z = 4
    c.require(
        H - 1350 >= max(V, q0 + W) and q0 > i > 0 and max(H, q0 * c.A) < c.P,
        "new linear affine/characteristic chamber",
    )
    N, J = c.population(H, V, W, L, U)
    minimum = None
    for h in (d, 1350):
        Np, Jp = c.population(H - h, V - d, W - w, L - 1, U - z)
        E = N - Np
        for g in range((q0 + i - 1) // i + 1):
            q = q0 - i * g
            K = c.rankj(q, W, L, H, U) - c.rankj(q - g, W - w, L - 1, H - h, U - z)
            c.require(
                E > 0 and K >= 0 and (q > 0 or K == 0),
                "new linear quotient/contact exhaustion",
            )
            for delta in (20 * c.D, 25 * c.D):
                value = (
                    E * ((q0 - i) * c.A + i * c.D - i * delta)
                    + Np * delta
                    - c.D * (J - Jp)
                    - c.n * K
                )
                c.require(value > 0, ("new linear section", h, g, delta, value))
                minimum = value if minimum is None else min(minimum, value)
    f = {(8, 20): retained.price(c.k, c.A, (1350, 20, 8), (H, V, W), L)}
    print("NEW LINEAR", f, "minimum", minimum, flush=True)
    c.require(
        next(row[-1] for row in c.UNIFORM if row[0] == "eight") == [(3, 3, 8, 25)],
        "ordinary tail for the additional linear row",
    )
    p.install_terminal_prices(f)
    qfee = c.plain_price(c.k, (646, 20, 7), (14300000000, 1731865, 670784))
    original_single = c.single
    original_interval = c.interval_graph

    def single(k, A, h, d, w, a):
        fee = original_single(k, A, h, d, w, a)
        if (d, w, a) == (20, 7, 2) and 20 <= h <= 646:
            fee = min(fee, qfee)
        return fee

    def interval(h, d):
        c.require(d == 20 and 430 <= h <= 646, "degree-20 interval range")
        return min(original_interval(h, d), qfee) if h < c.LOW_START else qfee

    c.single = single
    c.interval_graph = interval
    print("EXTRA QUADRATIC FEE", qfee, flush=True)

    ladders.ROWS = tuple(
        (*row[:4], 540, *row[5:]) if row[:2] == (8, 23) else row for row in ladders.ROWS
    )
    extra = ladders.verify(c.A)
    prior = c.single

    def new_single(k, A, h, d, w, a):
        value = prior(k, A, h, d, w, a)
        for ww, dd, z, hm, fee, margin, need, checks in extra:
            if a == 1 and (w, d) == (ww, dd) and d <= h <= hm:
                options = [fee, p.linear.sparse_complement(k, A, h, d, w, z)]
                if w == 9:
                    options.append(fees[w, d])
                value = min(value, max(options))
        return value

    c.single = new_single
    # One exact quadratic all-tail class replaces the Base cutoff at degree 28.
    H, V, W, L, U = (2000000000, 154154, 59797, 12529, 25012)
    q0 = 60320
    i = 1593
    w = 6
    d = 28
    z = 4
    c.require(
        H - 1350 >= max(V, q0 + W) and q0 > i > 0 and max(H, q0 * c.A) < c.P,
        "degree-28 source chamber",
    )
    N, J = c.population(H, V, W, L, U)
    for h in (d, 1350):
        Np, Jp = c.population(H - h, V - d, W - w, L - 2, U - z)
        E = N - Np
        c.require(Np - i * E >= 0, "quadratic complete degree tail")
        for g in range((q0 + i - 1) // i + 1):
            q = q0 - i * g
            R = c.rankj(q, W, L, H, U) - c.rankj(q - g, W - w, L - 2, H - h, U - z)
            c.require(
                E > 0 and R >= 0 and (q > 0 or R == 0),
                "degree-28 quotient/contact exhaustion",
            )
            val = (
                E * ((q0 - i) * c.A + i * c.D - i * d * c.D)
                + Np * d * c.D
                - c.D * (J - Jp)
                - c.n * R
            )
            c.require(val > 0, ("degree-28 quadratic", h, g, val))
    fee28 = c.plain_price(c.k, (1350, 28, 6), (H, V, W))
    before28 = c.single

    def final_single(k, A, h, d, w, a):
        val = before28(k, A, h, d, w, a)
        if (w, d, a) == (6, 28, 2):
            val = min(val, fee28)
        return val

    c.single = final_single
    # All index-seven quadratic actual degrees below the new cutoff.
    H, V, W, L, U = (2000000000, 154154, 59797, 12529, 25012)
    q0 = 60320
    i = 1650
    c.require(
        H - 1350 >= max(V, q0 + W) and q0 > i > 0 and max(H, q0 * c.A) < c.P,
        "index-seven source chamber",
    )
    N, J = c.population(H, V, W, L, U)
    q7fees = {}
    for d in range(3, 25):
        for h in (d, 1350):
            Np, Jp = c.population(H - h, V - d, W - 7, L - 2, U - 4)
            E = N - Np
            c.require(Np - i * E >= 0, "index-seven tail slope")
            for g in range((q0 + i - 1) // i + 1):
                q = q0 - i * g
                R = c.rankj(q, W, L, H, U) - c.rankj(q - g, W - 7, L - 2, H - h, U - 4)
                c.require(
                    E > 0 and R >= 0 and (q > 0 or R == 0),
                    "index-seven quotient/contact exhaustion",
                )
                val = (
                    E * ((q0 - i) * c.A + i * c.D - i * 24 * c.D)
                    + Np * 24 * c.D
                    - c.D * (J - Jp)
                    - c.n * R
                )
                c.require(val > 0, ("quadratic bridge", d, h, g, val))
        q7fees[d] = c.plain_price(c.k, (1350, max(d, 10), 7), (H, V, W))
    c.require(q7fees[20] <= qfee, "old degree-20 fee covers both source alternatives")
    q7before = c.single

    def with_q7(k, A, h, d, w, a):
        val = q7before(k, A, h, d, w, a)
        if (
            w == 7
            and a == 2
            and d in q7fees
            and (
                (d <= 19 and h >= c.LOW_START)
                or (21 <= d <= 23 and h >= 360)
                or d == 24
            )
        ):
            val = min(val, q7fees[d])
        return val

    c.single = with_q7
    caps = c.check_uniform()
    # This coverage interval is proved by ten_bridge, not by an ordinary strip debit.
    for ix, row in enumerate(c.UNIFORM):
        if row[0] == "ten":
            c.UNIFORM[ix] = (*row[:-1], [*row[-1], (4, 4, 10, 10, 1, 3 * c.D)])
    c.finish(caps)

    c.require(
        (len(c.POPULATION_CASES), len(c.COUNT_CASES)) == (604, 183717),
        "independent replay inventory",
    )
    for cap in c.COUNT_CASES:
        c.require(
            c.count(*cap) == c.alternative_population(*cap),
            "independent strip/graph count",
        )
    print(
        "PASS independent populations/moments",
        len(c.POPULATION_CASES),
        "strip/graph counts",
        len(c.COUNT_CASES),
        flush=True,
    )


if __name__ == "__main__":
    main()
