#!/usr/bin/env python3
"""Replay the finite first-order profiles in short-contact-profiles.md.

All counts use exact arithmetic. The algebraic and geometric implications
are written in that note and its cited predecessors.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from fractions import Fraction

if __package__:
    from . import probe_split_contact_intervals as second
    from . import probe_split_contact_weights as first
else:
    import probe_split_contact_intervals as second
    import probe_split_contact_weights as first

base, alt = first.base, second.alt
N = 2**30

# Error count, (band, multiplicity, derivative cap) for a uniform quadratic
# comparison, and upper endpoints before the last in each nonlinear degree.
PROFILES = {
    2: (323513943, (10, 290000, 98574), {
        2: (6942736485, 8568235263, 10326770827, 12768676343),
        3: (3536832514, 5786597072, 8216525691, 10841894637),
        4: (4493485860, 6915615340, 11321403276),
        5: (9471786771,)}),
    4: (555064234, (9, 340280, 152129), {
        2: (2936373241, 3890294894, 5668513512),
        3: (2076062106, 3383028834, 5147996583),
        4: (3964532738, 6236608902),
        5: (5255325645,), 6: (6271232601,)}),
    8: (713799711, None, {
        2: (1638300469, 2063485424, 2771603782),
        3: (1589125292, 2777653193),
        4: (2640918315,), 5: (3425402532,)}),
    16: (822354717, (10, 693868, 318799), {
        2: (824392966, 1314823660),
        3: (1163594107,), 4: (1729423372,), 5: ()}),
}

SPLIT = (16, 11, ((2, 4),))
SECANT = (4, 9, ((1, 7),), -1)
# Right edge in thousandths of band, derivative cap, base order,
# individual penalties, global prices, tangent point.
ROWS = {
    (2, 10, ((1, 2), (2, 1), (4, 1)), -1): [
        (1000, 31680, 633600, {"root01": 13259, "root10": 26906, "root20": 55383},
         {"disc2": 9325512, "content": 36596428212}, 424045362122570)],
    (2, 10, ((2, 4),), -1): [
        (716, 44000, 202732, {"sep": 9292, "root03": 1697},
         {"disc0": 133690207, "content": 1046071985}, 103675689916361),
        (778, 53000, 227330, {"sep": 11274}, {}, 111373431550274),
        (781, 53000, 230034, {"sep": 11093}, {}, 114323054980874),
        (782, 53000, 229950, {"sep": 11086}, {}, 114296696515143),
        (1000, 53000, 220435, {"sep": 9943}, {}, 113122323131325)],
    (4, 9, ((1, 5), (2, 1)), -1): [
        (1000, 43200, 203102, {"root10": 28485},
         {"disc0": 1960226631, "content": 14641444856}, 97694575240409)],
    (8, 10, ((1, 2), (2, 3)), 3): [
        (470, 95000, 232719, {"sep": 13721, "root10": 238, "red1": 6074},
         {"disc0": 2951083107, "disc1": 3234020965, "res10": 282937858,
          "content": 3422658938}, 60951197066067),
        (476, 95000, 235620, {"sep": 14620, "root10": 1562, "red1": 5367},
         {"disc0": 1921039152, "disc1": 2103188877, "res10": 182149725,
          "content": 3380493597}, 60923786389430),
        (1000, 95000, 238423, {"sep": 16138, "root10": 2180, "red1": 4032},
         {"disc0": 933674294, "disc1": 1021266150, "res10": 87591856,
          "content": 2130124157}, 60904996563468)],
    (16, 10, ((1, 2), (2, 1), (4, 1)), -1): [
        (1000, 90000, 619151, {"root00": 32446, "root10": 75580, "root20": 150877},
         {"disc0": 48753461174, "res10": 7730839914, "content": 261017011259},
         133923090218311)],
    (*SPLIT, 0): [
        (1000, 85000, 261987, {}, {"content": 57388712136, "Bpole0": 12437599421},
         65861402017977)],
    (*SPLIT, 1): [
        (1000, 85000, 363615, {"root00": 23944},
         {"disc1": 4070527784, "content": 92327588093, "Bpole1": 16839653834},
         89802910016651)],
    (*SPLIT, 2): [
        (1000, 85000, 384537, {"root00": 24180},
         {"disc0": 54035656169, "disc1": 4110679155, "content": 60579455576,
          "Bpole1": 18011885390}, 91801355456558)],
    (*SPLIT, 3): [
        (1000, 85000, 218780, {},
         {"disc0": 29967537998, "content": 59935075672, "Bpole1": 9989179333},
         54999411566813)],
    (*SPLIT, 4): [
        (1000, 85000, 204394, {"red0": 17018},
         {"disc0": 8980907474, "content": 8980908662}, 45101644049077)],
}


def high(q, d, t, top, degree, stock, h0, smt, failures):
    ends = PROFILES[q][2]
    assert set(ends) == set(first.BOARDS[q]) == set(range(2, h0 + 1))
    count = 0
    margins = []
    for v, entries in first.BOARDS[q].items():
        rows = [r[1:5] for r in entries]
        if q == 2 and v == 4:
            rows.insert(0, (744, 7506, 163, 1))
        if v == 2:
            if q == 2:
                rows.insert(2, (45000, 144426, 4689, 0))
            if q == 8:
                rows.insert(1, (75000, 187078, 13356, 0))
            if q == 16:
                rows[0] = (160000, 381970, 40199, 0)
        lo = first.CUT[q] * d - 2 if v == 2 else v * (d - 1)
        assert len(rows) == len(ends[v]) + 1
        for (h, a, b, c), hi in zip(rows, (*ends[v], top)):
            assert lo <= hi <= top and h >= v and min(a, b, c) >= 0
            assert v * (b + c)**2 <= (h - v + 1) * (2*(b + c) + 1)
            prices = []
            for o in range(degree + v + 1):
                order = max(0, a - b*max(o-1, 0) - c*max((o+1)//2, o-v))
                prices.append(alt.rank(order, h) - alt.rank(order-o, h-v))
            price = max(prices)

            def width(D):
                return a*t - b*(D-d+1) - c*(D-v*(d-1))

            assert width(hi)-hi >= h*(d-1)
            assert stock-degree*(degree+1) > v*((width(lo)-1)//d) + h*degree

            def surplus(D):
                return alt.lower(width(D), h, d, D, v) - 8*d*N*price

            alt.check_range(lo, hi, surplus, True, smt)
            for D in (lo, hi):
                assert base.source(d, width(D), h, D, v) == surplus(D) + 8*d*N*price
                margins.append(surplus(D))
                after = alt.lower(width(D)-a, h, d, D, v) - 8*d*N*price
                if after <= 0:
                    failures.add(("high", D, surplus(D), after))
            count += 1
            lo = hi + 1
        assert lo == top + 1
    return count, min(margins)


def uniform(q, b, d, t, stock):
    lo, hi = b*d-2, (b+1)*d-3
    override = PROFILES[q][1]
    if override and b == override[0]:
        _, r, h = override
    else:
        r = 50000

        def score(cap):
            cost = base.contact(r, cap) - base.contact(r, cap-2)
            diff = base.contact(r, cap-2) - base.contact(r-1, cap-2)
            slots = base.source(d, r*t, cap, (lo+hi)//2, 2)
            return Fraction(slots - 8*d*N*cost, diff)

        h = max(range(500, r+1, 500), key=score)
    assert r*t-hi >= h*(d-1)
    assert stock > 2*((r*t-1)//d) + h*b
    origin = alt.rank(r, h) - alt.rank(r, h-2)
    delta = alt.rank(r, h-2) - alt.rank(r-1, h-2)
    assert delta > 0
    for o in range(b+3):
        assert alt.rank(r, h) - alt.rank(r-o, h-2) <= origin + o*delta
    return r, h, origin, delta


def secant(d, t, r, h, smt, failures):
    """One unweighted case uses a secant through o = 5 and 6."""
    _, b, profile, shared = SECANT
    lo, hi = b*d-2, (b+1)*d-3
    prices = {"content": 9, "disc0": 1}
    assert max(6*o-alt.dot(prices, f) for o, f, _ in first.marks(profile, shared, b)) == 20
    assert max(6*o-alt.dot(prices, f) for o, f, _ in second.sites(profile, shared, b)) == 20
    step = alt.rank(r-5, h-2)-alt.rank(r-6, h-2)
    origin = alt.rank(r, h)-alt.rank(r-5, h-2)-5*step
    assert step > 0
    for o in range(b+3):
        assert alt.rank(r, h)-alt.rank(r-o, h-2) <= origin + o*step
    for scale, start, slope in second.resources(profile, shared, d, t, b):
        def surplus(D):
            units = 20*N*scale + alt.dot(prices, start) + D*alt.dot(prices, slope)
            return 6*scale*(alt.lower(r*t, h, d, D, 2)-8*d*N*origin)-8*d*step*units
        alt.check_range(lo, hi, surplus, True, smt)
    for D in (lo, hi):
        for costs in first.resources(profile, shared, b, d, D, t):
            units = 20*N + alt.dot(prices, costs)

            def surplus_at(hits):
                return 6*(base.source(d, r*hits, h, D, 2)-8*d*N*origin)-8*d*step*units
            assert surplus_at(t) > 0
            if surplus_at(t-1) <= 0:
                failures.add(("secant", D, surplus_at(t), surplus_at(t-1)))


def weighted(key, layers, d, t, stock, degree, smt, failures):
    """Direct tangent arithmetic and independently generated affine vertices."""
    _, b, _, shared = key
    lo = b*d-2
    for edge, h, a, penalties, prices, point in ROWS[key]:
        hi = b*d-3 + d*edge//1000
        assert lo <= hi < (b+1)*d-2
        assert h >= 2 and min([a, *penalties.values(), *prices.values()]) >= 0
        assert all(k == "sep" or k.startswith(("root", "red")) for k in penalties)
        assert all(k == "content" or k.startswith(("disc", "res", "Bpole")) for k in prices)

        def charge(o, fixed, hit):
            m = max(0, a-base.weighted(penalties, hit))
            return base.contact(m, h)-base.contact(m-o, h-2)-base.weighted(prices, fixed)
        bound = max(charge(*row) for row in first.marks(layers, shared, b))
        other = None
        for o, hit, miss in second.sites(layers, shared, b):
            assert alt.dot(penalties, miss) == 0
            assert alt.dot(prices, hit) == alt.dot(prices, miss)
            order = max(0, a-alt.dot(penalties, hit))
            cost = alt.rank(order, h)-alt.rank(order-o, h-2)-alt.dot(prices, hit)
            other = cost if other is None else max(cost, other)
        assert other == bound
        for D in (lo, hi):
            for row in first.resources(layers, shared, b, d, D, t):
                W = a*t-alt.dot(penalties, row)
                total = N*bound+alt.dot(prices, row)
                assert W-D >= h*(d-1) and (stock-4*degree**2-h*degree)*d > 2*W

                def surplus_at(w):
                    return base.source(d, w, h, D, 2)-8*(w-point)**2-8*d*total
                assert surplus_at(W) > 0
                if surplus_at(W-a) <= 0:
                    failures.add(("tangent", D, surplus_at(W), surplus_at(W-a)))
        for scale, start, slope in second.resources(layers, shared, d, t, b):
            bias, loss = scale*a*t-alt.dot(penalties, start), alt.dot(penalties, slope)
            assert loss >= 0 and bias-loss*hi >= scale*(hi+h*(d-1))
            assert 2*(bias-loss*lo) < scale*d*(stock-4*degree**2-h*degree)

            def surplus(D):
                at = alt.lower(point, h, d, D, 2)
                derivative = alt.lower(point+1, h, d, D, 2)-at-8
                payment = scale*N*bound + alt.dot(prices, start) + D*alt.dot(prices, slope)
                return scale*at + derivative*(bias-loss*D-scale*point)-8*d*payment
            alt.check_range(lo, hi, surplus, True, smt)
        lo = hi+1
    assert lo == (b+1)*d-2


def quadratics(q, d, t, stock, degree, smt, failures):
    cases = special = 0
    checked = set()
    for b in range(2, first.CUT[q]):
        lo, hi = b*d-2, (b+1)*d-3
        r, h, origin, delta = uniform(q, b, d, t, stock)
        assert set(base.profile_sizes(b-2)) == set(alt.all_profiles(b-2))
        for original in alt.all_profiles(b-2):
            key = (q, b, original)
            layers = list(second.refinements(key))
            if key == SPLIT:
                layers = [(tuple((2, v) for v in (j, 4-j) if v), j) for j in range(5)]
            assert layers == (list(first.refinements(original)) if key in first.SPLITS or key == SPLIT
                              else [(original, -1)])
            for profile, shared in layers:
                ext = (*key, shared)
                cases += 1
                if ext == SECANT:
                    secant(d, t, r, h, smt, failures)
                    continue
                if ext in ROWS:
                    checked.add(ext)
                    weighted(ext, profile, d, t, stock, degree, smt, failures)
                    special += 1
                    continue
                if ext in first.SPECIAL:
                    first.special(ext, profile, d, t, degree, stock)
                    second.special(ext, profile, d, t, stock, degree, smt)
                    special += 1
                    continue
                if shared >= 0:
                    prices = first.DIVIDED[ext]
                    cap = b
                else:
                    prices, = [p for rate, band, p in first.PRICES[original]
                               if rate in (0, q) and band in (0, b)]
                    cap = 11
                items = tuple(prices.items())
                intercept = first.bias(profile, shared, cap, items)
                assert intercept == second.intercept(profile, shared, cap, items)
                for scale, start, slope in second.resources(profile, shared, d, t, cap):
                    def surplus(D):
                        required = alt.lower(r*t, h, d, D, 2) - 8*d*N*origin
                        resources = alt.dot(prices, start) + D*alt.dot(prices, slope)
                        paid = scale*N*intercept + resources
                        return 10**6*scale*required - 8*d*delta*paid
                    alt.check_range(lo, hi, surplus, True, smt)
                for D in (lo, hi):
                    need = base.source(d, r*t, h, D, 2) - 8*d*N*origin
                    for costs in first.resources(profile, shared, cap, d, D, t):
                        charge = intercept*N + base.weighted(prices, costs)
                        assert 10**6*need > 8*d*delta*charge
    assert checked == {key for key in ROWS if key[0] == q}
    return cases, special


def verify(q, smt):
    failures = set()
    errors = PROFILES[q][0]
    num, r0, h0, divisor, start, price = first.CONFIG[q]
    d, t, stock = N//q-1, N-errors, N//divisor
    gain = (num*N+99999)//100000 - t
    top = r0*t - 1
    degree = top//(d-1)
    assert gain > 0 and h0*stock + degree <= N
    assert base.primary(top+1, h0, d) == alt.raw(top+1, h0, d)
    surplus = base.primary(top+1, h0, d) - N*alt.rank(r0, h0)
    assert surplus > 0
    bands, minimum = high(q, d, t, top, degree, stock, h0, smt, failures)
    cases, special = quadratics(q, d, t, stock, degree, smt, failures)
    M = N-(h0-1)*stock-degree
    assert M > max(degree, start-1+(2*start-4)*d, Fraction(N-d, t-d))
    pieces = 0
    for b in range(start, degree+1):
        lo, hi = b*d-1, min(top, (b+1)*d-2)
        base.linear(q, d, t, top+1, degree, b, M, Fraction(price, 10000))
        pieces += alt.check_linear(d, t, lo, hi, b, M, degree, price, smt)
    dimension = ((10000+price)*N + 10000*degree)//20000
    nullity = M-dimension
    assert nullity > 1
    integral = (M-1)//(nullity-1)
    assert nullity+1 > (12*degree+2)*integral+5 and 6*d*M*M < 2**157
    assert t*M*(M-2) > N*(M-2) + M*(M-1)*d
    print(f"1/{q} | {errors:,} | +{gain:,} | {surplus:,} | {bands} | "
          f"{cases} ({special} weighted) | {pieces} | {minimum:,}")
    expected = {2: ("tangent", 5788542159), 4: ("secant", 2415919093),
                8: ("tangent", 1406064905), 16: ("high", 805306354)}
    (kind, weight, before, after), = failures
    assert (kind, weight) == expected[q] and before > 0 >= after
    print(f"    {kind} at D={weight:,} goes from {before} to {after} with one more error")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--smt", action="store_true", help="also check intervals in Z3")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert first.N == second.N == N and second.radial_blocks() == 252
    print("rate | errors | gain | primary surplus | high bands | quadratic cases "
          "| linear pieces | least scaled high surplus")
    for denominator in (2, 4, 8, 16):
        verify(denominator, args.smt)
