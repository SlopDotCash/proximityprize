#!/usr/bin/env python3
"""Exact sixteenth-rate endgame retaining the actual last-degree routing.
Production rank/count arithmetic is shared with the earlier standalone kernel.
"""

import argparse

if __package__:
    from . import probe_sixteenth_scaled_windows as p
    from . import probe_linear_combined_sections as linear
else:
    import probe_sixteenth_scaled_windows as p
    import probe_linear_combined_sections as linear
c = p.c


def configure(A):
    p.configure(A)
    c.LOW_END = 646
    for idx, row in enumerate(c.UNIFORM):
        name, m, W, H, L, U, corners = row
        if name == "primary":
            H = 5600
        if name == "early":
            H = 10400
        if name == "early_height":
            H = 9900
        if name == "middle":
            H = 4000000
        if name == "ten":
            m, W, H, L, U = 192000, 13843 * 16, 8000000000, 3448 * 16, 6834 * 16
        if name in ("quadratic", "nine2"):
            m, W, H, L, U = [4 * x for x in (m, W, H, L, U)]
        if name == "nine2":
            H = 3200000000
        if name == "nine":
            corners = [(3, 3, 9, 19)]
        if name == "eight":
            corners = [(3, 3, 8, 25)]
        if name == "seven":
            corners = [(3, 3, 7, 29)]
        if name == "short8":
            corners = [(624, 3, 8, 4), (560, 3, 9, 16), (551, 16, 9, 16)]
        if name == "short8d":
            corners = [(541, 21, 8, 21), (533, 22, 8, 22), (525, 23, 8, 23)]
        if name == "short7":
            corners = [(646, 3, 7, 4)]
        if name == "short9":
            m, W, H, L, U = [4 * x for x in (m, W, H, L, U)]
        c.UNIFORM[idx] = (name, m, W, H, L, U, corners)
    c.g0 = (5600, (80 * A - 1) // c.D, 94)
    for idx in (17, 19, 20, 23, 24, 25):
        old = c.SIGNED_BODIES[idx]
        new = (*old[:2], c.LOW_END, *old[3:])
        c.SIGNED_BODIES[idx] = new
        c.SIGNED_INTERVAL_CAP[new] = c.SIGNED_INTERVAL_CAP[old]
        c.REBATES[new] = c.REBATES[old]
    c.SIGNED_INTERVALS.extend(
        (27, d, V, d * c.D, 21 * c.D)
        for d, V in [
            (13, 165000),
            (14, 160000),
            (15, 154154),
            (16, 154154),
            (17, 154154),
        ]
    )
    qualified = {
        "ten",
        "quadratic",
        "nine",
        "eight",
        "seven",
        "nine2",
        "short8",
        "short8d",
        "short7",
        "short6",
        "short6d",
        "short9",
    }
    sources = {
        (H, (m * A - 1) // c.D, W)
        for name, m, W, H, L, U, cs in c.UNIFORM
        if name in qualified
    }
    c.require(c is linear.c, "shared kernel")
    # A cubic Base or leading-coefficient payment must never inherit the cheaper price.
    c.require(
        c.g2 not in sources
        and all(
            (H, (m * A - 1) // c.D, W) not in sources
            for name, m, W, H, L, U, cs in c.UNIFORM
            if name not in qualified
        ),
        "unqualified cap collision",
    )
    ordinary = c.mixed

    def routed_price(k, A, g, u):
        price = ordinary(k, A, g, u)
        # Index-nine signed products have last degree two. Uniform
        # degree-three products are routed to Base before these sources.
        if g[2] == 9 or (g == c.g2 and u in sources):
            c.require(
                (k + 1) * (g[0] - 1) >= c.n - A + 1 and g[2] >= 5,
                "proper-section persistence",
            )
            price = min(price, c.plain_price(k, g, u))
        return price

    c.mixed = routed_price


def routing_controls():
    # Degree >=3 products at indices 9 and 10 are handled by Base;
    # the two closed intervals overlap at 8D. All other non-Base
    # high-index sections used in this proof have last degree <=2.
    c.require(c.FRONTIER_MODE, "Ten restricted to last degree one")
    base = next(r[-1] for r in c.UNIFORM if r[0] == "base")
    c.require(
        (4, 4, 10, 8, 2) in base and (3, 3, 9, 8, 3) in base,
        "large-degree Base routing",
    )
    c.require(
        (4, 4, 10, 4, 1, 4 * c.D // 3) in base
        and (3, 3, 9, 4, 2, 4 * c.D // 3) in base,
        "low-degree Base routing",
    )
    c.require(4 * c.D + 3 * (4 * c.D // 3) + 2 >= 8 * c.D, "closed Base overlap")
    for w in range(3, 11):
        for last in range(1, w // 3 + 1):
            if w <= 8:
                c.require(last <= 2, "low-index last-degree exhaustion")
            if w >= 9 and last >= 3:
                c.require(last == 3 and w in (9, 10), "only routed cubic products")
    # The complementary proper-section window ends where an all-class
    # uniform source begins; no all-tail extrapolation is permitted.
    thresholds = {
        name: cs
        for name, m, W, H, L, U, cs in c.UNIFORM
        if name in ("seven", "eight", "nine")
    }
    for w, d, z, i, upper in linear.SECTIONS:
        c.require(
            thresholds[{7: "seven", 8: "eight", 9: "nine"}[w]] == [(3, 3, w, upper)]
            and d <= upper,
            "signed/uniform join",
        )
    print("PASS last-degree routing and all four section/uniform joins", flush=True)


def install_terminal_prices(fees):
    ordinary = c.single
    dense = {(w, d): z for w, d, z, i, end in linear.SECTIONS}

    def terminal(k, A, h, d, w, power):
        old = ordinary(k, A, h, d, w, power)
        if power == 1 and (w, d) in fees:
            c.require(d <= h <= 1350, "actual factor height in dense section")
            alternative = max(
                fees[w, d], linear.sparse_complement(k, A, h, d, w, dense[w, d])
            )
            return min(old, alternative)
        return old

    c.single = terminal


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--agreement", type=int, default=213590000)
    parser.add_argument(
        "--only", choices=["all", "uniform", "signed", "controls"], default="all"
    )
    args = parser.parse_args()
    configure(args.agreement)
    routing_controls()
    if args.only == "uniform":
        c.check_uniform()
        return
    if args.only in ("all", "controls"):
        c.controls()
        linear.controls()
        fees = linear.verify_sections(c.A)
        install_terminal_prices(fees)
    if args.only == "controls":
        return
    c.signed_intervals()
    if args.only == "signed":
        return
    caps = c.check_uniform()
    c.finish(caps)
    for caps in c.COUNT_CASES:
        c.require(
            c.count(*caps) == c.alternative_population(*caps), "independent strip count"
        )
    print(
        "independent populations",
        len(c.POPULATION_CASES),
        "strip/graph counts",
        len(c.COUNT_CASES),
        flush=True,
    )


if __name__ == "__main__":
    main()
