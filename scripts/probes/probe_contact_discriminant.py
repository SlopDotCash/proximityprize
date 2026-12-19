#!/usr/bin/env python3
"""Exact replay for contact-discriminant.md, including all inherited profiles."""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt

if __package__:
    from . import probe_contact_branches as branch
else:
    import probe_contact_branches as branch

N, first, second = branch.N, branch.first, branch.second
prior, base, alt = branch.prior, branch.base, branch.alt

# Each endpoint uses a single comparison with the actual split populations.
TARGET = {
    8: ((714302884, 1435000, 3570016, 302684), (714302915, 90000000, 223903279, 18983685)),
    16: ((823352009, 10950000, 17262457, 0), (823352014, 85000000, 134000769, 0)),
}
INPUT = {8: (713960326, 713960360), 16: (822441853, 822441858)}
SECANT = (16, 12, ((1, 10),), -1)
PARAMS = {8: (14, 6, 150, 11, 9085), 16: (10, 6, 100, 13, 5923)}
SPLIT = {(8, 10, ((1, 3), (2, 2))), (16, 10, ((2, 4),))}
FOCUS = {(8, 10, ((1, 2), (2, 3)), 3), (16, 11, ((1, 1), (2, 4)), 4),
         (16, 12, ((1, 2), (2, 4)), 4)}

BOARDS = {8: {2: [(29708, 74548, 6306, 0, 1664204306), (92964, 230626, 16485, 0, 2352355941),
         (6635, 16770, 1030, 0, 2924679909), (30208, 68877, 2776, 0, 5017548705),
         (92964, 245833, 7136, 0, -1)],
     3: [(73796, 386484, 0, 43545, 1061236622), (8916, 36247, 2414, 0, 1560432321),
         (73796, 255751, 13332, 0, 2917498041), (2822, 6664, 254, 0, -1)],
     4: [(61181, 286114, 12048, 902, 2430678268), (1734, 7843, 338, 0, 2798959747),
         (2723, 6406, 234, 0, -1)],
     5: [(52250, 258601, 8529, 0, 3593625882), (10104, 23302, 709, 0, -1)],
     6: [(45594, 232692, 6059, 0, 4758763294), (45594, 200326, 4373, 0, -1)]},
 16: {2: [(8218, 18157, 1584, 0, 1318862653), (3317, 7876, 430, 0, -1)],
      3: [(110695, 424896, 29386, 3696, 922843403), (9312, 36290, 2493, 0, 1110302740),
          (110695, 326758, 17865, 0, 2164159291), (13270, 29353, 1527, 0, -1)],
      4: [(91772, 391646, 19032, 0, 1710934723), (13666, 24947, 1049, 0, -1)],
      5: [(6937, 28554, 1075, 0, -1)],
      6: [(68391, 326778, 9767, 0, -1)]}}

EXTRA = {(8, 10, ((1, 1), (2, 3)), -1): [(1000, 216311, 445089, {'root00': 46172, 'root11': 36894},
                                  {'content': 135045801518, 'disc1': 64976471686}, 140556319578149)],
 (8, 10, ((1, 3), (2, 2)), 0): [(1000, 216311, 666458, {},
                                 {'Bpole1': 60383742316,
                                  'content': 301918447907,
                                  'disc0': 30192134828,
                                  'disc1': 30191607487},
                                 239552854519420)],
 (8, 10, ((1, 3), (2, 2)), 1): [(1000, 151417, 821372,
                                 {'root01': 12744, 'root10': 12092, 'root20': 97463},
                                 {'content': 192454508795,
                                  'disc0': 48109450733,
                                  'pole1': 38641724752},
                                 267404536026761)],
 (8, 10, ((1, 3), (2, 2)), 2): [(1000, 216311, 476730, {'red1': 28094},
                                 {'content': 67361445067,
                                  'disc1': 40333050997,
                                  'pole1': 13629063383,
                                  'res10': 13074924230},
                                 146075738554372)],
 (16, 8, ((2, 3),), -1): [(1000, 345723, 1314421, {'root00': 345723},
                           {'content': 1370962443585, 'disc0': 550277760919}, 247614767516221)],
 (16, 9, ((1, 2), (5, 1)), -1): [(1000, 114876, 888922, {'root00': 11778, 'root10': 11778},
                                  {'content': 276259850143,
                                   'disc0': 94164558220,
                                   'pole1': 94164558220},
                                  219675982663634)],
 (16, 9, ((3, 1), (4, 1)), -1): [(1000, 164110, 1309889, {'root00': 237384, 'root10': 84997},
                                  {'content': 717940076016, 'pole1': 187550961663},
                                  301106135177201)],
 (16, 10, ((2, 4),), 0): [(1000, 227339, 799802, {},
                           {'Bpole0': 103989709375, 'content': 463877677572}, 200303747921666)],
 (16, 10, ((2, 4),), 1): [(1000, 227339, 1025230, {'root00': 69751},
                           {'Bpole1': 138155442888, 'content': 521311546942, 'pole0': 1, 'top': 1},
                           252079496675510)],
 (16, 10, ((2, 4),), 2): [(1000, 227339, 985863, {'root00': 12584},
                           {'Bpole1': 103874841561,
                            'content': 363701363177,
                            'disc0': 390845275649,
                            'disc1': 84942479255,
                            'pole0': 39610375484},
                           244789953877786)],
 (16, 10, ((2, 4),), 3): [(1000, 324770, 988464, {'root00': 84822},
                           {'Bpole1': 160492088790, 'content': 1011598780336, 'disc0': 481476266371},
                           227629722861731)],
 (16, 10, ((2, 4),), 4): [(1000, 324770, 798806, {'red0': 66234, 'root00': 43640, 'sep': 18810},
                           {'content': 55349495704, 'disc0': 40774729166, 'top': 853594},
                           154754147174498)],
 (16, 12, ((1, 2), (2, 4)), 3): [(1000, 306211, 624102, {},
                                  {'Bpole2': 86534519438,
                                   'content': 676728938471,
                                   'disc0': 129801779157,
                                   'disc1': 288448398127,
                                   'pole1': 14422419906,
                                   'res10': 129801779157},
                                  156301153114722)],
 (16, 12, ((1, 6), (2, 1)), -1): [(1000, 214347, 723001, {},
                                   {'content': 439402208099,
                                    'disc0': 44000245310,
                                    'pole1': 73333742184},
                                   181069641042823)],
 (16, 12, ((1, 7), (2, 1)), -1): [(1000, 306211, 889005, {'root10': 53236},
                                   {'content': 901362242928,
                                    'disc0': 75113520244,
                                    'pole1': 83714654669},
                                   219071438843433)],
 (16, 12, ((1, 8), (2, 1)), -1): [(1000, 306211, 785095, {'root10': 34487},
                                   {'content': 901779380616,
                                    'disc0': 64507389996,
                                    'pole1': 82818171998},
                                   194306271008923)],
 (16, 12, ((2, 4),), 3): [(1000, 306211, 668413, {},
                           {'Bpole1': 105083300086, 'content': 630243894597, 'disc0': 315249900258},
                           167398650708642)],
 (16, 12, ((3, 1), (4, 1)), -1): [(1000, 150042, 1147139, {'root00': 216632, 'root10': 277756},
                                   {'content': 520306565633}, 234729785223723)]}

SPECIAL = {(8, 10, -1): [(1000, 100000, 371501, {'root20': 19321},
                {'content': 114430052462,
                 'disc0': 26997010453,
                 'disc2': 57215026798,
                 'pole1': 14303756671,
                 'res20': 30218016233},
                127143910141148)],
 (8, 10, 0): [(1000, 100000, 210077, {'red': 11084, 'root00': 1238},
               {'content': 6158644152, 'delta': 2314266120, 'disc0': 3670159391, 'disc1': 5443160673},
               65614811804547)],
 (8, 10, 1): [(1000, 100000, 234539, {'red': 20026},
               {'content': 4025261449,
                'disc0': 1987286685,
                'disc1': 5390050020,
                'pole1': 1134254445,
                'top': 380070},
               68176537217613)],
 (8, 10, 2): [(1000, 100000, 219713, {'red2': 17415},
               {'content': 8390232250,
                'disc0': 2208723300,
                'disc1': 9430219878,
                'pole1': 1965157093,
                'res10': 1326025298},
               71873613829617)],
 (16, 11, -2): [(1000, 155000, 637114, {'root00': 18795},
                 {'content': 285098156050,
                  'disc1': 173480430351,
                  'disc2': 173480430351,
                  'pole1': 28913405058,
                  'pole2': 28913405058,
                  'res10': 31317194401,
                  'res20': 31317194401},
                 158120911708332)],
 (16, 11, -1): [(1000, 155000, 482529, {'root20': 32683},
                 {'content': 275289643647,
                  'disc2': 115427297447,
                  'pole1': 28856824362,
                  'res10': 6681807028,
                  'res20': 57713648724},
                 113034180095725)],
 (16, 11, 0): [(1000, 155000, 295784, {'red': 6829},
                {'content': 38040205544,
                 'delta': 9179186243,
                 'disc1': 14983728183,
                 'res10': 6527653782},
                71159511370342)],
 (16, 11, 1): [(1000, 155000, 306892, {},
                {'content': 53476978589,
                 'delta': 13978898312,
                 'disc0': 6084077793,
                 'disc1': 20968347469,
                 'res10': 13369244647},
                76772828372581)],
 (16, 11, 2): [(1000, 155000, 280320, {},
                {'content': 39639110467,
                 'delta': 10652476424,
                 'disc1': 26426072168,
                 'res10': 16183833526},
                70125579083876)],
 (16, 11, 3): [(1000, 155000, 405477, {'root10': 62943},
                {'content': 90577824567,
                 'delta': 41080289772,
                 'disc0': 322346447,
                 'disc1': 22644456142,
                 'res10': 22644456142},
                84539129435632)],
 (16, 12, -2): [(1000, 155000, 567589, {'root00': 20336},
                 {'content': 255109077901,
                  'disc0': 48541185310,
                  'disc1': 145623555930,
                  'disc2': 145623555930,
                  'pole1': 24270592655,
                  'pole2': 24270592655,
                  'res10': 19565684877,
                  'res20': 19565684877},
                 139260252034078)],
 (16, 12, -1): [(1000, 155000, 391847, {'root20': 24568},
                 {'content': 266493645901,
                  'disc0': 44915758359,
                  'disc2': 89831516718,
                  'pole1': 22457879180,
                  'res20': 44915758359},
                 92254971537418)],
 (16, 12, 0): [(1000, 155000, 284146, {'red': 10085},
                {'content': 39505355529,
                 'delta': 7033168903,
                 'disc0': 8009358984,
                 'disc1': 13327786472,
                 'res10': 5318427488},
                66269183857837)],
 (16, 12, 1): [(1000, 155000, 276040, {},
                {'content': 50581896282,
                 'delta': 11582219918,
                 'disc0': 5886749804,
                 'disc1': 15506719787,
                 'pole1': 933305045,
                 'res10': 6820054848,
                 'top': 509148457},
                69054815110772)],
 (16, 12, 2): [(1000, 155000, 259062, {'red2': 4355},
                {'content': 36904828680,
                 'delta': 8546179260,
                 'disc0': 595810269,
                 'disc1': 14382190761,
                 'pole1': 3595547690,
                 'res10': 2999737422,
                 'top': 275553219},
                63886143608399)],
 (16, 12, 3): [(1000, 155000, 280749, {'red2': 1601},
                {'content': 36850457822,
                 'delta': 11750570441,
                 'disc0': 12195993259,
                 'disc1': 24717564902,
                 'pole1': 3135651272,
                 'res10': 3114617826},
                69822621630357)]}


def marks(layers, k, b):
    """Global costs and individual costs, using the layer discriminants for v."""
    for o, static, hit in base.marks(layers, b+2):
        lsum = 0
        for i in range(1, len(layers)):
            l = hit[f"root{i}0"]
            v = isqrt(static[f"disc{i}"]-l*(l-1))
            static[f"pole{i}"] = max(l*o-2*v, static[f"pole{i}"])
            lsum += l
        hit["red"] = max(0, o-1-lsum)
        if k >= 2:
            hit["red2"] = max(0, o-1-2*lsum)
        if k >= 0 and (k < 2 or b >= 11):
            static["delta"] = lsum*max(0, 2*(o-1)-(2+k)*lsum)
        if (k >= 1 and o % 2 == 0 and static["content"] == 0
                and lsum == hit["root00"] == static["disc0"] == 1 and static["disc1"] == 0):
            static["pole1"] = o+1
        if k == 1 and o == 4 and lsum == 2 and static["disc1"] == 2:
            # The residual is a unit (repeated tangent), or vanishes.
            assert static["delta"] == 0
            yield o, dict(static, disc1=3), hit
            static["delta"] = 2
        yield o, static, hit


def sites(layers, k, b):
    """Independent site generation, reading v from the positive root charges."""
    for o, hit, miss in alt.all_sites(layers, b+2):
        sizes = [(hit[f"root{i}0"], sum(hit[f"root{i}{j}"] > 0 for j in range(n)))
                 for i, (_, n) in enumerate(layers)]
        for i, (l, z) in enumerate(sizes[1:], 1):
            key = f"pole{i}"
            hit[key] = miss[key] = max(hit[key], l*(o+2)-2*z)
        lsum = sum(l for l, _ in sizes[1:])
        for j in range(1, 3 if k >= 2 else 2):
            key = "red" if j == 1 else "red2"
            hit[key], miss[key] = max(0, o-1-j*lsum), 0
        if k in (0, 1) or b >= 11 and k >= 2:
            hit["delta"] = miss["delta"] = max(0, 2*lsum*(o-1)-(k+2)*lsum**2)
        if k > 0 and not hit["content"] and sizes == [(1, 2), (1, 1)]:
            hit["pole1"] = miss["pole1"] = 2*(o//2)+1
        if k == 1 and o == 4 and sizes[1] == (2, 2):
            yield o, dict(hit, delta=2), dict(miss, delta=2)
            hit["disc1"] = miss["disc1"] = 3
        yield o, hit, miss


def augment(cost, layers, b, k, d):
    """A linear map of the scaled resource data, applicable to slopes with d=0."""
    p = sum(a for _, a in layers[1:])
    total = sum(cost[f"root{i}0"] for i in range(1, len(layers)))
    cost["red"] = cost["sep"]-total
    if k >= 2:
        cost["red2"] = cost["red"]-total
    if k >= 0 and (k < 2 or b >= 11):
        cost["delta"] = (p*(2*cost["sep"]-(k+2)*total)
                         + (2*(b-1)-(k+2)*p)*(total-p*d))


def population(d, width, h, b, degree, left):
    """Each comparison works for the actual population on either component."""
    full, split = left
    assert full-degree*(degree+1) > 2*((width-1)//d)+h*b
    if split:
        assert split-degree*(degree+1) > (width-1+h)//d+h*(b-2)


def active_high(d, t, h, a, beta, degree, left, smt):
    """Only the first eighth-rate high band needs the improved populations."""
    b = 11
    lo, hi = b*d-2, (b+1)*d-3
    assert h >= 2 and beta >= 0 and 2*beta**2 <= (h-1)*(2*beta+1)

    def cost(o):
        m = max(0, a-beta*max(o-1, 0))
        return alt.rank(m, h)-alt.rank(m-o, h-2)

    high_cost = max(cost(o) for o in range(b+3))

    def width(D):
        return a*t-beta*(D-d+1)

    population(d, width(lo), h, b, degree, left)
    assert width(hi)-hi >= h*(d-1)

    def surplus(D):
        return alt.lower(width(D), h, d, D, 2)-8*d*N*high_cost

    alt.check_range(lo, hi, surplus, True, smt)
    after = base.source(d, width(lo)-a, h, lo, 2)-8*d*N*high_cost
    assert surplus(lo) > 0 >= after
    return [(lo, surplus(lo), after)]


def secants(d, t, h, r, degree, left, smt):
    """One secant on each side of the mean-order upper bound of four."""
    _, b, profile, _ = SECANT
    lo, hi = b*d-2, (b+1)*d-3
    assert h >= 2 and r*t-hi >= h*(d-1)
    population(d, r*t, h, b, degree, left)
    cut = lo+(6*N-90*d)//18
    assert lo < cut < hi and cut == 827675980
    controls = []
    for j, low, high in [(3, lo, cut), (4, cut+1, hi)]:
        price = {"content": 18, "disc0": 1}
        bound = 4*j-6
        assert max(j*o-alt.dot(price, fixed) for o, fixed, _ in
                   base.marks(profile, b+2)) == bound
        assert max(j*o-alt.dot(price, hit) for o, hit, _ in
                   alt.all_sites(profile, b+2)) == bound
        step = alt.rank(r-j, h-2)-alt.rank(r-j-1, h-2)
        origin = alt.rank(r, h)-alt.rank(r-4, h-2)
        assert step > 0
        for o in range(b+3):
            assert alt.rank(r, h)-alt.rank(r-o, h-2) <= origin+(o-4)*step

        def surplus(D):
            excess = 90*d + 18*(D-lo) - 6*N
            return j*(alt.lower(r*t, h, d, D, 2)-8*d*N*origin)-8*d*step*excess

        alt.check_range(low, high, surplus, True, smt)
        for D in (low, high):
            for row in base.resources(d, D, t, profile, b):
                assert base.weighted(price, row) == 90*d+18*(D-lo)
        D = cut if j == 3 else cut+1
        loss = j*(base.source(d, r*t, h, D, 2)-base.source(d, r*(t-1), h, D, 2))
        assert loss >= surplus(D) > 0
        controls.append((D, surplus(D), surplus(D)-loss))
    return controls


def high(q, d, t, top, degree, stock, smt):
    m, h0, _, cut, _ = PARAMS[q]
    assert set(BOARDS[q]) == set(range(2, h0+1)) and top == m*t-1
    count = 0
    for v, entries in BOARDS[q].items():
        lo = (cut+int(q == 8))*d-2 if v == 2 else v*(d-1)
        for h, a, b, c, end in entries:
            hi = top if end == -1 else end
            assert lo <= hi <= top and h >= v and min(a, b, c) >= 0
            assert v*(b+c)**2 <= (h-v+1)*(2*(b+c)+1)
            cap = degree
            prices = []
            for o in range(cap+v+1):
                local = max(0, a-b*max(o-1, 0)-c*max((o+1)//2, o-v))
                prices.append(alt.rank(local, h)-alt.rank(local-o, h-v))
            price = max(prices)

            def width(D):
                return a*t - b*(D-d+1) - c*(D-v*(d-1))

            assert width(hi)-hi >= h*(d-1)
            assert stock-degree*(degree+1) > v*((width(lo)-1)//d)+h*cap

            def surplus(D):
                return alt.lower(width(D), h, d, D, v) - 8*d*N*price

            alt.check_range(lo, hi, surplus, True, smt)
            for D in (lo, hi):
                assert base.source(d, width(D), h, D, v) == surplus(D)+8*d*N*price
            count += 1
            lo = hi+1
        assert lo == top+1
    return count


def weighted(key, layers, d, t, stock, degree, smt):
    """Direct tangent arithmetic and independently generated affine vertices."""
    _, b, k = key
    rows = SPECIAL[key]
    lo = b*d-2
    for edge, h, a, penalties, prices, point in rows:
        hi = b*d-3 + d*edge//1000
        assert lo <= hi < (b+1)*d-2
        assert h >= 2 and min([a, *penalties.values(), *prices.values()]) >= 0
        assert all(k == "sep" or k.startswith(("root", "red")) for k in penalties)
        assert all(k in ("content", "top", "delta") or k.startswith(("disc", "res", "pole"))
                   for k in prices)

        def charge(o, fixed, hit):
            m = max(0, a-base.weighted(penalties, hit))
            return base.contact(m, h)-base.contact(m-o, h-2)-base.weighted(prices, fixed)
        bound = max(charge(*row) for row in marks(layers, k, b))
        other = None
        for o, hit, miss in sites(layers, k, b):
            assert alt.dot(penalties, miss) == 0
            assert alt.dot(prices, hit) == alt.dot(prices, miss)
            order = max(0, a-alt.dot(penalties, hit))
            cost = alt.rank(order, h)-alt.rank(order-o, h-2)-alt.dot(prices, hit)
            other = cost if other is None else max(cost, other)
        assert other == bound
        for D in (lo, hi):
            for row in base.resources(d, D, t, layers, b):
                augment(row, layers, b, k, d)
                W = a*t-alt.dot(penalties, row)
                total = N*bound+alt.dot(prices, row)
                assert W-D >= h*(d-1) and (stock-4*degree**2-h*b)*d > 2*W

                def surplus_at(w):
                    return base.source(d, w, h, D, 2)-8*(w-point)**2-8*d*total
                assert surplus_at(W) > 0
        for scale, start, slope in alt.vertices(layers, d, t, b):
            augment(start, layers, b, k, d*scale)
            augment(slope, layers, b, k, 0)
            bias, loss = scale*a*t-alt.dot(penalties, start), alt.dot(penalties, slope)
            assert loss >= 0 and bias-loss*hi >= scale*(hi+h*(d-1))
            assert 2*(bias-loss*lo) < scale*d*(stock-4*degree**2-h*b)

            def surplus(D):
                at = alt.lower(point, h, d, D, 2)
                derivative = alt.lower(point+1, h, d, D, 2)-at-8
                payment = scale*N*bound + alt.dot(prices, start) + D*alt.dot(prices, slope)
                return scale*at + derivative*(bias-loss*D-scale*point)-8*d*payment
            alt.check_range(lo, hi, surplus, True, smt)
        lo = hi+1
    assert lo == (b+1)*d-2


def quadratics(q, d, t, degree, stock, smt):
    count = varied = cursor = 0
    last = PARAMS[q][3]
    checked, expanded = set(), set()
    for b in range(2, last):
        if b == 12:
            r, h = 150000, 96000
            origin = alt.rank(r, h)-alt.rank(r, h-2)
            delta = alt.rank(r, h-2)-alt.rank(r-1, h-2)
            assert delta > 0 and r*t-((b+1)*d-3) >= h*(d-1)
            assert stock > 2*((r*t-1)//d)+h*b
            for o in range(b+3):
                assert alt.rank(r, h)-alt.rank(r-o, h-2) <= origin+o*delta
            terms = r, h, origin, delta
        else:
            terms = prior.uniform(q, b, d, t, stock)
        assert set(base.profile_sizes(b-2)) == set(alt.all_profiles(b-2))
        for original in alt.all_profiles(b-2):
            key = q, b, original
            stages = first.refinements(original) if key in SPLIT else branch.refined(key)
            for profile, shared in stages:
                ext = q, b, original, shared
                count += 1
                j = None
                if b == 12:
                    j = branch.INDEX[cursor]
                    cursor += 1
                    assert (j == -1) == (ext in branch.EXTRA)
                if ext == SECANT:
                    continue
                if ext in FOCUS:
                    (_, a), (_, p) = original
                    assert shared == p and profile == original and a+2*p == b-2
                    end = 3 if b == 10 else 4
                    assert end == 3 or (end+2)*p > 2*(b-1)
                    cases = list(range(-(p//2), end))
                    count += len(cases)-1
                    varied += len(cases)
                    for k in cases:
                        sub = q, b, k
                        layers = original if k >= 0 else ((1, a), (2, -k), (2, p+k))
                        weighted(sub, layers, d, t, stock, degree, smt)
                        expanded.add(sub)
                elif ext in EXTRA or ext in branch.EXTRA:
                    rows = EXTRA[ext] if ext in EXTRA else branch.EXTRA[ext]
                    branch.weighted(ext, profile, d, t, stock, degree, rows, smt, set())
                    if ext in EXTRA:
                        checked.add(ext)
                    varied += 1
                elif ext in prior.ROWS:
                    prior.weighted(ext, profile, d, t, stock, degree, smt, set())
                    varied += 1
                elif ext in first.SPECIAL:
                    first.special(ext, profile, d, t, degree, stock)
                    second.special(ext, profile, d, t, stock, degree, smt)
                    varied += 1
                else:
                    branch.ordinary(q, b, d, t, profile, shared, original, terms, j, smt)
    assert checked == {key for key in EXTRA if key[0] == q}
    assert expanded == {key for key in SPECIAL if key[0] == q}
    assert cursor == (len(branch.INDEX) if q == 16 else 0)
    return count, varied


def verify(q, budget, smt):
    errors, h, r, beta = TARGET[q][budget-1]
    r0, h0, divisor, cut, price = PARAMS[q]
    d, t, stock = N//q-1, N-errors, N//divisor
    _, _, _, _, start, _ = first.CONFIG[q]
    top = r0*t-1
    degree = top//(d-1)
    assert h0*stock+degree <= N
    assert base.primary(top+1, h0, d) == alt.raw(top+1, h0, d)
    surplus = base.primary(top+1, h0, d) - N*alt.rank(r0, h0)
    assert surplus > 0
    dimension = ((10000+price)*N + 10000*degree)//20000
    M = dimension+10**6
    full = budget*N-(h0-2)*stock-degree
    assert M <= N-(h0-1)*stock-degree and full-M >= stock
    assert budget == 1 or full >= 2*M
    left = full, full-M if budget == 1 else 0
    bands = high(q, d, t, top, degree, stock, smt)
    if q == 8:
        controls = active_high(d, t, h, r, beta, degree, left, smt)
        bands += 1
    else:
        assert beta == 0
        controls = secants(d, t, h, r, degree, left, smt)
    cases, special = quadratics(q, d, t, degree, stock, smt)
    assert M > max(degree, start-1+(2*start-4)*d, Fraction(N-d, t-d))
    pieces = 0
    for b in range(start, degree+1):
        lo, hi = b*d-1, min(top, (b+1)*d-2)
        base.linear(q, d, t, top+1, degree, b, M, Fraction(price, 10000))
        pieces += alt.check_linear(d, t, lo, hi, b, M, degree, price, smt)
    nullity = M-dimension
    assert nullity > 1
    integral = (M-1)//(nullity-1)
    assert nullity+1 > (12*degree+2)*integral+5 and 6*d*M*M < 2**157
    assert t*M*(M-2) > N*(M-2)+M*(M-1)*d
    gain = errors-INPUT[q][budget-1]
    assert gain > 0 and degree == 37
    assert (bands, cases, special, pieces) == {8: (17, 205, 14, 36), 16: (10, 468, 40, 33)}[q]
    assert controls and all(before > 0 >= after for _, before, after in controls)
    print(f"1/{q} | {budget}n | {errors:,} | +{gain:,} | {surplus:,} | {M:,} | {bands} | "
          f"{cases} ({special}) | {pieces}", flush=True)
    for D, before, after in controls:
        print(f"   D={D:,} scaled surplus {before} becomes {after} with one more error")


def secant_limit():
    """An obstruction at the first successor of the larger sixteenth-rate row."""
    d, t = N//16-1, N-823352015
    D = 827675981
    assert 3*t < D+2*(d-1) and 90*d+18*(D-12*d+2) == 6*N+12
    # The upper estimate for the source uses the worst rounding on its
    # positive term. Each of the other monomial sums is at least its parabola.
    def excess(r, h):
        W = r*t
        cost = (N*alt.rank(r, h) - (N-3)*alt.rank(r-4, h-2)
                - 3*alt.rank(r-5, h-2))
        return alt.parabola(W, h, d)-alt.parabola(W-D, h-2, d)+(h+1)*d*d-8*d*cost

    # On each piece the polynomial has total degree at most three before
    # cancellation. Check the quadratic interpolant on a unisolvent triangle.
    def recover(function):
        f = function(0, 0)
        a = (function(2, 0)-2*function(1, 0)+f)//2
        c = (function(0, 2)-2*function(0, 1)+f)//2
        b = function(1, 1)-function(1, 0)-function(0, 1)+f
        u, v = function(1, 0)-f-a, function(0, 1)-f-c
        for x in range(4):
            for y in range(4-x):
                assert function(x, y) == a*x*x+b*x*y+c*y*y+u*x+v*y+f
        return a, b, c, u, v, f

    # For h < floor(r/2), take samples based at (50,10) and translate back.
    a, b, c, u, v, f = recover(lambda x, y: excess(x+50, y+10))
    linear_r = u-100*a-10*b
    linear_h = v-50*b-20*c
    constant = f-50*u-10*v+2500*a+500*b+100*c
    assert a < 0 and 4*a*c > b*b
    assert linear_r < 0 and linear_h < 0 and 4*linear_r+2*linear_h+constant < 0
    for parity in (0, 1):
        coeff = recover(lambda x, y: excess(4+parity+2*x, 2+x+y))
        a, b, c, u, v, f = coeff
        assert a < 0 and 4*a*c > b*b and max(u, v, f) < 0
    print('Sixteenth-rate secant impossible at 823,352,015 errors for every r and h')


def lower_local(o, m, h, eta):
    if o == 4:
        return 2*m*m+4*m*h-4*m-4*h+6
    assert o == 5
    return (2*m*m+6*m*h-h*h-6*m-9*h+12
            +(eta*h+1)*(2*h-m)/2-(eta*h)**2/4)


def obstruction(errors, cap=None):
    """Positive definiteness in the two local orders and the exact Schur complement."""
    eta = Fraction(355907089, 10**9)
    mix = Fraction(282259853, 10**9)
    D = N//8-1
    MINIMUM = 11*D-2
    t = N-errors
    x = 4*t-(MINIMUM-D+1)
    y = MINIMUM-D+1-3*t
    assert min(x, y) > 0 and t > D
    unit = 4*D*N

    def source(w, h):
        return alt.parabola(w, h, D)-alt.parabola(w-MINIMUM, h-2, D)+(h+1)*D*D

    # The positive rounding allowance is for the first monomial count.
    k = source(0, 0)
    j = (source(0, 2)-2*source(0, 1)+k)//2
    b = source(1, 1)-source(1, 0)-source(0, 1)+k
    l = source(1, 0)-8-k
    u = source(0, 1)-j-k
    for w in range(4):
        for h in range(4-w):
            assert source(w, h) == 8*w*w+b*w*h+j*h*h+l*w+u*h+k
    assert b > 0 and 2*b+l > 0
    assert x+y == t and 0 < mix < 1

    # The matrix of the quadratic terms in the two order variables.
    a = 2*mix-Fraction(8*x*x, unit)
    c = 2*(1-mix)-Fraction(8*y*y, unit)
    cross = -Fraction(8*x*y, unit)
    det = a*c-cross*cross
    assert a > 0 and det > 0

    def minimized(h):
        v = mix*(4*h-4)-Fraction(x*(b*h+l), unit)
        w = (1-mix)*(6*h-6-(eta*h+1)/2)-Fraction(y*(b*h+l), unit)
        z = (mix*lower_local(4, 0, h, eta)+(1-mix)*lower_local(5, 0, h, eta)
             - Fraction(j*h*h+u*h+k, unit))
        return z-(c*v*v-2*cross*v*w+a*w*w)/(4*det)

    curvature = minimized(4)-2*minimized(3)+minimized(2)
    for o in (4, 5):
        for m in range(o):
            def diff(h):
                return 2*alt.rank(m, h)-lower_local(o, m, h, eta)
            assert diff(3) >= diff(2) >= 0
            assert diff(4)-2*diff(3)+diff(2) >= 0
    assert minimized(2) > 0
    if cap is not None:
        assert cap >= 2 and curvature < 0 and minimized(cap) > 0
    else:
        assert curvature > 0 and minimized(3) > minimized(2)
    print(f"Eighth-rate high test impossible at {errors:,} errors for "
          + (f"2 <= h <= {cap:,}" if cap is not None else "every h >= 2"))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--smt", action="store_true", help="also check intervals in Z3")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert first.N == second.N == N and second.radial_blocks() == 252
    assert branch.local_checks() == 308
    secant_limit()
    obstruction(714302916, 2*N//11)
    obstruction(714302917)
    print("rate | budget | errors | gain | primary surplus | M | high intervals | "
          "quadratic cases (weighted) | linear intervals")
    for denominator in (8, 16):
        for s in (1, 2):
            verify(denominator, s, args.smt)
