#!/usr/bin/env python3
"""Exact replay for contact-branches.md. Supply --smt for real interval checks."""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from math import isqrt

if __package__:
    from . import probe_short_contact_profiles as prior
else:
    import probe_short_contact_profiles as prior

N, first, second, base, alt = prior.N, prior.first, prior.second, prior.base, prior.alt

# Primary order, derivative cap, divisor for L, start of high quadratic
# comparison, and linear excess in ten-thousandths.
PARAMS = {2: (27, 6, 400, 12, 9700),
 4: (15, 6, 150, 10, 9250),
 8: (14, 6, 150, 11, 9200),
 16: (10, 5, 100, 13, 8500)}

# Right-hand entries choose one interval, a secant, or a tangent schedule.
CRITICAL = {2: ((324047924, (140000, 542842, 24752, 0)), (324048141, (112000000, 434264489, 19801600, 0))),
 4: ((555064479, (850000, 380009)), (555064643, (260000000, 116238132))),
 8: ((713958974,
      [(250, 216311, 492329, {'red1': 42379},
        {'content': 18147369303,
         'disc0': 14203807872,
         'disc1': 24344113961,
         'pole1': 5055131851,
         'res10': 30042387},
        141581835402296),
       (375, 216311, 489872, {'red1': 42219},
        {'content': 17726960512,
         'disc0': 14144266337,
         'disc1': 24213384519,
         'pole1': 5011339558,
         'res10': 46439065},
        140123782535649),
       (437, 216311, 488178, {'red1': 42109},
        {'content': 20591679971, 'disc0': 13699344505, 'disc1': 23777182458, 'pole1': 5038918976},
        139258264368080),
       (500, 216311, 486157, {'red1': 41762},
        {'content': 11129392085, 'disc0': 10586827811, 'disc1': 21300201641, 'pole1': 5356686915},
        138716081026093),
       (1000, 216311, 482021, {'red1': 40743}, {'disc1': 12981035904, 'pole1': 6490517952},
        137935979102721)]),
     (713959798,
      [(250, 63773150, 145145506, {'red1': 12494000},
        {'content': 1577397310612094,
         'disc0': 1234566130579036,
         'disc1': 2115928214640392,
         'pole0': 3,
         'pole1': 439371822499202,
         'res10': 2618439063030},
        41740206312033832),
       (375, 63773150, 144421224, {'red1': 12446856},
        {'content': 1541195028891015,
         'disc0': 1229390165433615,
         'disc1': 2104564782084497,
         'pole0': 1,
         'pole1': 435565554003933,
         'res10': 4043508643014},
        41310344972477296),
       (437, 63773150, 143921698, {'red1': 12414299},
        {'content': 1789433182146342,
         'disc0': 1190668707062410,
         'disc1': 2066608347604781,
         'pole0': 2,
         'pole1': 437969820271189},
        41055175520131144),
       (500, 63773150, 143326136, {'red1': 12312010},
        {'content': 966905826663759,
         'disc0': 920188335018412,
         'disc1': 1851356283396788,
         'pole0': 2,
         'pole1': 465583974189189,
         'top': 1},
        40895348959688792),
       (1000, 63773150, 142723472, {'red1': 12049657},
        {'content': 74,
         'disc0': 57,
         'disc1': 1135211059198349,
         'pole0': 2,
         'pole1': 567605529599135,
         'res10': 2},
        40837227959546400)])),
 16: ((822440776,
       [(125, 315218, 679924, {'red1': 59267},
         {'content': 120323232945, 'disc1': 107420310328, 'res10': 68867637258}, 146504909874047),
        (250, 315218, 667492, {'red1': 55697},
         {'content': 107443840817, 'disc1': 100160962733, 'res10': 57110875720}, 144494784580446),
        (500, 315218, 656979, {'red1': 48241},
         {'content': 102174673381, 'disc1': 86818031155, 'res10': 31373248975}, 144866254259812),
        (1000, 315218, 666428, {'red1': 48727},
         {'content': 102174673381, 'disc1': 88542117366, 'res10': 32034492338}, 146219669090155)]),
      (822441152,
       [(125, 61265857, 132142997, {'red1': 11518754},
         {'content': 4546064650216057,
          'disc0': 27,
          'disc1': 4057613092617782,
          'pole0': 1,
          'res10': 2601376400288003},
         28473020737103320),
        (250, 61265857, 129726463, {'red1': 10824849},
         {'content': 4059327299843804,
          'disc0': 5,
          'disc1': 3783393843849757,
          'pole0': 1,
          'pole1': 2,
          'res10': 2157283792805434,
          'top': 1},
         28082279474928000),
        (500, 61265857, 127683282, {'red1': 9375768},
         {'content': 3859741909090786,
          'disc0': 5,
          'disc1': 3279371484543744,
          'pole0': 1,
          'res10': 1185053844626684,
          'top': 1},
         28154495864414124),
        (1000, 61265857, 129520314, {'red1': 9470205},
         {'content': 3859741909090786, 'disc0': 11, 'disc1': 3344514037021521, 'res10': 1210038089639162},
         28417650856479244)]))}

# High intervals use (h, a, b, c, end), with -1 denoting the primary upper endpoint.
BOARDS = {2: {2: [(2526, 8095, 375, 0, 6988925082), (4656, 15039, 574, 0, 9215367751),
         (34861, 109511, 3098, 0, 13309087864), (7729, 22919, 492, 0, 18113286629),
         (34861, 112002, 1710, 0, -1)],
     3: [(1041, 8730, 316, 0, 3483282009), (27673, 214947, 7556, 0, 4957873847),
         (4166, 34240, 1096, 0, 5695566541), (27673, 200820, 6308, 0, 7302234296),
         (1140, 8237, 245, 0, 8124367915), (27673, 167884, 4604, 0, 10716333615),
         (8520, 26784, 832, 0, 10891255687), (7729, 23418, 539, 0, 15950460092),
         (27673, 90538, 1450, 0, -1)],
     4: [(22943, 274578, 0, 10693, 4547307768), (744, 7506, 163, 0, 6697069271),
         (22943, 191242, 4101, 0, 10529409828), (942, 7216, 156, 0, 11366103163),
         (1041, 6597, 124, 0, 16226830374), (22943, 115321, 1835, 0, -1)],
     5: [(19593, 185313, 3388, 0, 9212467590), (744, 6769, 127, 0, 9233590269),
         (19593, 169379, 2676, 0, 15239458198), (2979, 25704, 395, 0, 16035470567),
         (19593, 138008, 1871, 0, -1)],
     6: [(17097, 204067, 0, 5184, 6838062648), (17097, 165031, 2308, 0, 13846733417),
         (17097, 148691, 1797, 0, -1)]},
 4: {2: [(51500, 144249, 10033, 0, 3042184789), (3020, 8603, 515, 0, 3956462886),
         (2624, 7591, 322, 0, 6271960571), (2624, 6315, 198, 0, -1)],
     3: [(7333, 35966, 2070, 0, 2265932080), (7729, 34710, 1775, 0, 3386886910),
         (10104, 30035, 1316, 0, 5503356963), (9312, 26101, 827, 0, -1)],
     4: [(5750, 31155, 1178, 0, 4033944455), (2130, 6801, 232, 0, 7032405955), (9312, 23285, 635, 0, -1)],
     5: [(1239, 6966, 198, 0, 5731573412), (7333, 24497, 647, 0, -1)],
     6: [(1140, 6363, 148, 0, 7421642096), (7729, 22609, 556, 0, -1)]},
 8: {2: [(29708, 74548, 6306, 0, 1719149935), (92964, 233353, 16637, 0, 2374598392),
         (6635, 16770, 1030, 0, 2944967707), (30208, 68877, 2776, 0, -1)],
     3: [(73796, 392974, 0, 43654, 1064635491), (8916, 36247, 2414, 0, 1593656945),
         (11687, 31893, 1778, 0, 3009635878), (2822, 6664, 254, 0, -1)],
     4: [(1734, 7843, 338, 0, 2837260881), (2723, 6406, 234, 0, -1)],
     5: [(52250, 263186, 8565, 0, 3637717976), (10104, 23302, 709, 0, -1)],
     6: [(45594, 236908, 6088, 0, 4811120069), (45594, 206637, 4453, 0, -1)]},
 16: {2: [(8218, 18157, 1584, 0, 1368745223), (3317, 7876, 430, 0, -1)],
      3: [(9312, 36290, 2493, 0, 1184534238), (13270, 29353, 1527, 0, -1)],
      4: [(7729, 31462, 1461, 0, 2070547614), (13666, 24947, 1049, 0, -1)],
      5: [(6937, 28554, 1075, 0, -1)]}}

# New weighted comparisons, keyed by rate denominator, band, profile and shared degree.
EXTRA = {(2, 10, ((1, 2), (2, 1), (4, 1)), -1): [(1000, 39561, 791220,
                                          {'root01': 16557, 'root10': 33600, 'root20': 69161},
                                          {'content': 57058590033, 'disc1': 1083514, 'top': 10753458},
                                          529114441246008)],
 (2, 10, ((1, 5), (3, 1)), -1): [(1000, 80738, 725452, {'root04': 16331, 'root10': 85973},
                                  {'content': 75565953978, 'disc0': 4215396277, 'top': 13981505515},
                                  488942750532452)],
 (2, 10, ((1, 6), (2, 1)), -1): [(1000, 80738, 494474, {'root05': 1509, 'root10': 48709},
                                  {'content': 48434949350, 'disc0': 4543421660}, 338791778531544)],
 (2, 10, ((2, 4),), 0): [(1000, 80738, 387927, {}, {'Bpole0': 4880193294, 'content': 21960869822},
                          290826176588771)],
 (2, 10, ((2, 4),), 1): [(1000, 80738, 695515, {'root00': 30895, 'root12': 45383},
                          {'Bpole1': 1185180244,
                           'content': 67000109132,
                           'pole0': 4942227484,
                           'top': 21980531757},
                          480471783759390)],
 (2, 10, ((2, 4),), 2): [(1000, 56516, 603072, {},
                          {'content': 38947425391,
                           'disc0': 32486185093,
                           'disc1': 32486185093,
                           'top': 9781852248},
                          452119229911352)],
 (2, 10, ((2, 4),), 3): [(1000, 80738, 701434, {'root02': 53500, 'root10': 43909},
                          {'Bpole1': 3123428532, 'content': 73014351983, 'top': 25092950837},
                          473565050017239)],
 (2, 10, ((2, 4),), 4): [(1000, 80738, 357245, {'red0': 14528, 'root03': 2247},
                          {'content': 8409342840, 'disc0': 5981977135}, 221819691475732)],
 (16, 11, ((3, 3),), -1): [(1000, 220652, 948598, {'root00': 306315},
                            {'content': 764151678326, 'disc0': 234754772967}, 169858161770449)],
 (16, 12, ((1, 1), (2, 4)), 4): [(1000, 306211, 659933, {'red1': 47976},
                                  {'content': 124364110573, 'disc1': 85798177541, 'res10': 31091027643},
                                  143295121958348)],
 (16, 12, ((1, 2), (2, 4)), 4): [(1000, 306211, 692460, {'red1': 45692, 'root10': 30755, 'sep': 15387},
                                  {'content': 110716469219,
                                   'disc0': 27249378306,
                                   'disc1': 27249378306,
                                   'top': 81456877},
                                  132927477569497)],
 (16, 12, ((1, 3), (2, 3)), 3): [(1000, 306211, 608211, {'red1': 46157},
                                  {'content': 134643296574,
                                   'disc0': 21779057770,
                                   'disc1': 73258516637,
                                   'pole1': 25739729433},
                                  128782254413951)],
 (16, 12, ((1, 4), (2, 3)), 3): [(1000, 306211, 642912, {'red1': 42835},
                                  {'content': 267085433350,
                                   'disc0': 17331681086,
                                   'disc1': 96729314853,
                                   'pole1': 39698816884},
                                  137121384727306)],
 (16, 12, ((2, 4),), 4): [(1000, 306211, 758993, {'red0': 61989},
                           {'content': 122304728748, 'disc0': 122304728749}, 162064217005502)],
 (16, 12, ((2, 5),), 4): [(1000, 306211, 629482, {'red0': 51148},
                           {'Bpole1': 29289608137,
                            'content': 87868824412,
                            'disc0': 87868824412,
                            'disc1': 18876071},
                           132899215809749)],
 (16, 12, ((2, 5),), 5): [(1000, 306211, 638932, {'red0': 65632},
                           {'content': 37104540813, 'disc0': 55613566353, 'pole0': 9254512770},
                           133274688988679)]}

SPLITS = ((2, 10, ((2, 4),)),
 (16, 12, ((1, 1), (2, 4))),
 (16, 12, ((1, 2), (2, 4))),
 (16, 12, ((1, 3), (2, 3))),
 (16, 12, ((1, 4), (2, 3))),
 (16, 12, ((2, 4),)),
 (16, 12, ((2, 5),)))

# Uniform band twelve. Prices are in ten-millionths, and -1 selects EXTRA instead.
PRICES = [{'content': 50000000, 'top': 0}, {'top': 20000000}, {'content': 20000000, 'disc0': 5000000},
 {'content': 20000000, 'disc0': 2500000}, {'content': 20000000, 'disc0': 10000000},
 {'content': 20000000,
  'freq': -8000000,
  'pole1': 2000000,
  'pole2': 6000000,
  'res10': 8000000,
  'res20': 4000000,
  'root10': 8000000,
  'root20': 8000000},
 {'content': 28000000,
  'freq': -8000000,
  'pole1': 2000000,
  'pole2': 6000000,
  'pole3': 7333333,
  'res10': 8000000,
  'res20': 4000000,
  'res30': 2666667,
  'root10': 8000000,
  'root20': 8000000,
  'root30': 8000000,
  'top': 5867633},
 {'content': 37333333,
  'disc2': 14000000,
  'freq': -8000000,
  'pole1': 2000000,
  'pole2': 6000000,
  'res10': 8000000,
  'res20': 4000000,
  'root10': 8000000,
  'root20': 8000000},
 {'all0': 2142173,
  'content': 33719078,
  'freq': -15827750,
  'pole1': 4172250,
  'pole2': 9167464,
  'res10': 5827750,
  'root00': 7857827,
  'root10': 11543403},
 {'content': 20000000, 'disc1': 20000000, 'res10': 10000000},
 {'content': 19400000,
  'disc1': 19600000,
  'freq': -4000000,
  'pole1': 400000,
  'pole2': 7200000,
  'res10': 9600000,
  'root00': 2800000,
  'root10': 4000000},
 {'Bpole1': 6666667, 'content': 18333333, 'res10': 3333333},
 {'Bpole2': 5384615,
  'content': 34230769,
  'disc2': 2307692,
  'pole0': 1538462,
  'pole1': 1923077,
  'res10': 5000000},
 {'Bpole2': 5000000,
  'content': 38750000,
  'disc1': 20000000,
  'disc2': 5000000,
  'pole1': 2500000,
  'res10': 7500000,
  'res20': 5000000},
 {'content': 41143202,
  'disc1': 17314079,
  'freq': -14628157,
  'pole1': 2685921,
  'res10': 7314079,
  'root10': 14628157},
 {'all0': 2500000, 'content': 17500000, 'freq': -10000000, 'pole1': 10000000, 'root00': 7500000},
 {'content': 20000000,
  'disc0': 8000000,
  'freq': -6000000,
  'pole1': 2000000,
  'pole2': 6000000,
  'res10': 8000000,
  'res20': 4000000,
  'root10': 6000000,
  'root20': 6000000},
 {'content': 38000000,
  'disc0': 8000000,
  'disc2': 14000000,
  'freq': -6000000,
  'pole1': 2000000,
  'pole2': 6000000,
  'res10': 8000000,
  'res20': 4000000,
  'root10': 6000000,
  'root20': 6000000},
 {'content': 20000000,
  'disc0': 9285714,
  'disc1': 19285714,
  'freq': -8571429,
  'pole1': 714286,
  'res10': 9285714,
  'root10': 8571429},
 {'content': 20000000,
  'disc0': 9230769,
  'disc1': 19230769,
  'freq': -8461538,
  'pole1': 769231,
  'pole2': 6923077,
  'res10': 9230769,
  'root10': 8461538,
  'root20': 8461538},
 {'content': 20000000, 'disc0': 10000000, 'disc1': 20000000, 'res10': 10000000},
 {'Bpole1': 6666667, 'content': 40000000, 'disc0': 6666667, 'res10': 3333333},
 {'Bpole2': 6666667,
  'content': 40000000,
  'disc0': 6666667,
  'pole1': 3333333,
  'res10': 6666667,
  'res20': 3333333},
 {'Bpole2': 5000000,
  'content': 42500000,
  'disc0': 7500000,
  'disc1': 20000000,
  'disc2': 5000000,
  'pole1': 2500000,
  'res10': 7500000,
  'res20': 5000000},
 {'content': 20000000, 'disc0': 3333333, 'disc1': 13333333, 'pole1': 6666667, 'res10': 3333333},
 {'content': 45882353,
  'disc0': 7647059,
  'disc1': 17647059,
  'freq': -5294118,
  'pole1': 2352941,
  'res10': 7647059,
  'root10': 5294118},
 {'content': 20000000, 'disc0': 5000000, 'pole1': 5000000, 'res10': 5000000},
 {'content': 55000000, 'disc0': 5000000, 'disc1': 15000000, 'pole1': 5000000, 'res10': 5000000},
 {'content': 36000000, 'disc0': 4000000, 'pole1': 6000000, 'pole2': 7333333},
 {'content': 19347826, 'disc0': 19565217, 'pole0': 434783, 'pole1': 5217391, 'res10': 7826087},
 {'content': 33333333, 'disc0': 18000000, 'disc1': 14000000, 'pole0': 2000000, 'pole1': 6000000},
 {'all0': 2857143,
  'content': 27142857,
  'disc0': 20000000,
  'freq': -20000000,
  'pole1': 8571429,
  'root00': 14285714,
  'top': 10629538},
 {'Bpole0': 5179049, 'content': 10358098}, {'Bpole1': 5714286, 'content': 31428571, 'pole0': 1428571},
 {'Bpole1': 5079903, 'content': 15239710, 'disc0': 20000000, 'disc1': 4440676, 'pole0': 2380145},
 {'all0': 10000000, 'content': 10000000, 'disc0': 20000000, 'freq': -30000000},
 {'content': 20000000, 'freq': -10000000, 'pole0': 10000000, 'root00': 10000000},
 {'all0': 2000000,
  'content': 30500000,
  'freq': -10000000,
  'pole0': 10000000,
  'pole1': 10000000,
  'root00': 2000000}]

INDEX = (0, 0, 1, 5, 6, 7, 5, 5, 5, 8, 9, 10, 10, 10, 9, 10, 11, 12, 13, 10, -1, 9, 5, 5, 5, 9, 14, 15, 8, 15, 15,
 15, 15, 15, 15, 1, 4, 16, 17, 5, 5, 8, 18, 19, 19, 20, 21, 22, 23, 19, -1, 18, 16, 8, 24, 15, 15, 15, 15,
 15, 15, 1, 9, 16, 16, 10, 25, 19, 21, 22, 19, -1, 24, 16, 24, 24, 24, 24, 15, 2, 26, 16, 16, 27, 21, 22,
 23, -1, 24, 24, 24, 24, 24, 2, 26, 28, 27, 24, 24, 24, 2, 24, 27, 24, 24, 3, 24, 24, 3, 24, 3, 3, 1, 24,
 8, 8, 24, 15, 15, 15, 15, 15, 15, 4, 29, 30, 29, 29, 31, 4, 29, 29, 32, 33, 34, 29, -1, 32, 33, 34, 34,
 -1, -1, 1, 24, 24, 15, 15, 35, 29, 35, 36, 37, 37, 36, 36, 36, 36, 36, 36, 36, 36)


def local_checks():
    """Check B+S T_X on all radial blocks, and both branch inequalities."""
    tested = 0
    for order in range(15):
        for i in range((order+1)//2):
            for j in range(order-2*i):
                # A,B,T columns at ordinary degree i+j, fixed slope power j+1.
                cols = [k for k in range(3) if 0 <= j+1-k <= i+j]
                # The first s binomial rows force this linear form. If s
                # covers the columns the square consecutive minor is a unit.
                s = min(3, order-i-j)
                row = [int(k == 1)+(i+1)*int(k == 2) for k in cols]
                if s < len(cols):
                    assert (s == 1 and row == [1]*len(cols)) or (s == 2 and row == cols)
                tested += 1
        for m in range(1, 11):
            for gain in range(m+1):
                # gain = min(m, ord(u)-m) on a branch of multiplicity m.
                if gain:
                    assert max(2, 2*m-1)*gain >= m+gain
                low = max(0, order-2)*m
                shared = max(low, (order+2)*m-2*(m+gain)) if gain < m else low
                assert shared >= order*m-2*gain
    return tested


FOCUS = {8: (8, 10, ((1, 2), (2, 3)), 3), 16: (16, 11, ((1, 1), (2, 4)), 4)}


def high(q, d, t, top, degree, stock, active, row, smt, failures):
    m, h0, _, cut, _ = PARAMS[q]
    assert set(BOARDS[q]) == set(range(2, h0+1)) and top == m*t-1
    count = 0
    for v, entries in BOARDS[q].items():
        lo = cut*d-2 if v == 2 else v*(d-1)
        extra = (q, v) == (2, 2)
        if extra:
            lo = 11*d-2
            entries = [(*row, 12*d-3), *entries]
        for index, (h, a, b, c, end) in enumerate(entries):
            hi = top if end == -1 else end
            assert lo <= hi <= top and h >= v and min(a, b, c) >= 0
            assert v*(b+c)**2 <= (h-v+1)*(2*(b+c)+1)
            special = extra and index == 0
            L, cap = (active, 11) if special else (stock, degree)
            assert not special or (v == 2 and hi == 12*d-3)
            prices = []
            for o in range(cap+v+1):
                local = max(0, a-b*max(o-1, 0)-c*max((o+1)//2, o-v))
                prices.append(alt.rank(local, h)-alt.rank(local-o, h-v))
            price = max(prices)

            def width(D):
                return a*t - b*(D-d+1) - c*(D-v*(d-1))

            assert width(hi)-hi >= h*(d-1)
            assert L-degree*(degree+1) > v*((width(lo)-1)//d)+h*cap

            def surplus(D):
                return alt.lower(width(D), h, d, D, v) - 8*d*N*price

            alt.check_range(lo, hi, surplus, True, smt)
            for D in (lo, hi):
                assert base.source(d, width(D), h, D, v) == surplus(D)+8*d*N*price
                if special:
                    after = alt.lower(width(D)-a, h, d, D, v)-8*d*N*price
                    if after <= 0:
                        failures.add(("high", D, surplus(D), after))
            count += 1
            lo = hi+1
        assert lo == top+1
    return count


def marks(profile, shared, cap):
    for o, fixed, hit in first.marks(profile, shared, cap):
        for i, _, common in first.layer_types(profile, shared):
            l = hit[f"root{i}0"]
            v = isqrt(fixed[f"disc{i}"]-l*(l-1))
            if common:
                fixed[f"pole{i}"] = max(l*o-2*v, fixed[f"pole{i}"])
            else:
                fixed[f"Bpole{i}"] = max(0, o-1)*l+int(o > 0)*v
        yield o, fixed, hit


def sites(profile, shared, cap):
    for o, hit, miss in second.sites(profile, shared, cap):
        for i, n, common in second.classes(profile, shared):
            l = hit[f"root{i}0"]
            vertical = sum(hit[f"root{i}{j}"] > 0 for j in range(n))-l
            if common:
                k = f"pole{i}"
                cost = max(hit[k], (l-vertical)*o + vertical*(o-2))
            else:
                k = f"Bpole{i}"
                cost = (l-vertical)*max(0, o-1) + vertical*o
            hit[k] = miss[k] = cost
        yield o, hit, miss


@cache
def band_twelve(profile, shared, index):
    prices = PRICES[index]
    assert all(value >= 0 or k == "freq" for k, value in prices.items())
    scale = 10**7
    lhs = max(scale*o-base.weighted(prices, fixed)-min(0, base.weighted(prices, hit))
              for o, fixed, hit in marks(profile, shared, 12))
    rhs = max(scale*o-min(alt.dot(prices, x), alt.dot(prices, y))
              for o, x, y in sites(profile, shared, 12))
    assert lhs == rhs
    return lhs


def weighted(key, layers, d, t, stock, degree, rows, smt, failures):
    """Direct tangent arithmetic and independently generated affine vertices."""
    _, b, _, shared = key
    lo = b*d-2
    for edge, h, a, penalties, prices, point in rows:
        hi = b*d-3 + d*edge//1000
        assert lo <= hi < (b+1)*d-2
        assert h >= 2 and min([a, *penalties.values(), *prices.values()]) >= 0
        assert all(k == "sep" or k.startswith(("root", "red")) for k in penalties)
        assert all(k in ("content", "top") or k.startswith(("disc", "res", "Bpole", "pole")) for k in prices)

        def charge(o, fixed, hit):
            m = max(0, a-base.weighted(penalties, hit))
            return base.contact(m, h)-base.contact(m-o, h-2)-base.weighted(prices, fixed)
        bound = max(charge(*row) for row in marks(layers, shared, b))
        other = None
        for o, hit, miss in sites(layers, shared, b):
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
                assert W-D >= h*(d-1) and (stock-4*degree**2-h*b)*d > 2*W

                def surplus_at(w):
                    return base.source(d, w, h, D, 2)-8*(w-point)**2-8*d*total
                assert surplus_at(W) > 0
                if key in FOCUS.values() and surplus_at(W-a) <= 0:
                    failures.add(("tangent", D, surplus_at(W), surplus_at(W-a)))
        for scale, start, slope in second.resources(layers, shared, d, t, b):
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


def refined(key):
    original = key[2]
    if key not in SPLITS and key != prior.SPLIT:
        stages = list(second.refinements(key))
    else:
        a, b = dict(original).get(1, 0), dict(original)[2]
        stages = [(tuple((m, r) for m, r in ((1, a), (2, j), (2, b-j)) if r), j)
                  for j in range(b+1)]
    if key in SPLITS or key in first.SPLITS or key == prior.SPLIT:
        assert stages == list(first.refinements(original))
    else:
        assert stages == [(original, -1)]
    return stages


def ordinary(q, b, d, t, profile, shared, original, terms, j, smt):
    r, h, origin, delta = terms
    lo, hi = b*d-2, (b+1)*d-3
    if b == 12:
        assert q == 16 and j >= 0
        cap, scale, prices = b, 10**7, PRICES[j]
        intercept = band_twelve(profile, shared, j)
    else:
        if shared >= 0:
            prices = first.DIVIDED[q, b, original, shared]
            cap = b
        else:
            prices, = [p for rate, band, p in first.PRICES[original]
                       if rate in (0, q) and band in (0, b)]
            cap = 11
        scale = 10**6
        items = tuple(prices.items())
        intercept = first.bias(profile, shared, cap, items)
        assert intercept == second.intercept(profile, shared, cap, items)
    for coeff, start, slope in second.resources(profile, shared, d, t, cap):
        def margin(D):
            required = alt.lower(r*t, h, d, D, 2) - 8*d*N*origin
            resources = alt.dot(prices, start) + D*alt.dot(prices, slope)
            return scale*coeff*required - 8*d*delta*(coeff*N*intercept + resources)
        alt.check_range(lo, hi, margin, True, smt)
    for D in (lo, hi):
        need = base.source(d, r*t, h, D, 2) - 8*d*N*origin
        for costs in first.resources(profile, shared, cap, d, D, t):
            charge = intercept*N + base.weighted(prices, costs)
            assert scale*need > 8*d*delta*charge


def quadratics(q, d, t, degree, stock, active, selected, smt, failures):
    count = varied = cursor = 0
    last = 11 if q == 2 else PARAMS[q][3]
    checked = set()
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
            for profile, shared in refined((q, b, original)):
                ext = q, b, original, shared
                count += 1
                j = None
                if b == 12:
                    j = INDEX[cursor]
                    cursor += 1
                    assert (j == -1) == (ext in EXTRA)
                if ext == prior.SECANT:
                    r, h = selected
                    assert active > 2*((r*t-1)//d)+h*b
                    assert r*t-((b+1)*d-3) >= h*(d-1)
                    prior.secant(d, t, r, h, smt, failures)
                    continue
                if ext in EXTRA or ext == FOCUS.get(q):
                    focal = ext == FOCUS.get(q)
                    rows = selected if focal else EXTRA[ext]
                    L = active if focal else stock
                    weighted(ext, profile, d, t, L, degree, rows, smt, failures)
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
                    ordinary(q, b, d, t, profile, shared, original, terms, j, smt)
    assert checked == {key for key in (*EXTRA, *FOCUS.values()) if key[0] == q}
    assert cursor == (len(INDEX) if q == 16 else 0)
    return count, varied


def verify(q, budget, smt):
    errors, selected = CRITICAL[q][budget-1]
    r0, h0, divisor, cut, price = PARAMS[q]
    d, t, stock = N//q-1, N-errors, N//divisor
    _, _, _, _, start, _ = first.CONFIG[q]
    top = r0*t-1
    degree = top//(d-1)
    assert h0*stock+degree <= N
    assert base.primary(top+1, h0, d) == alt.raw(top+1, h0, d)
    surplus = base.primary(top+1, h0, d) - N*alt.rank(r0, h0)
    assert surplus > 0
    M = N-(h0-1)*stock-degree
    active = stock if budget == 1 else 2*N-(h0-2)*stock-degree
    assert budget == 1 or active >= 2*M
    failures = set()
    bands = high(q, d, t, top, degree, stock, active, selected, smt, failures)
    cases, special = quadratics(q, d, t, degree, stock, active, selected, smt, failures)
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
    assert t*M*(M-2) > N*(M-2)+M*(M-1)*d
    gain = errors-prior.PROFILES[q][0]
    assert gain > 0 and CRITICAL[q][1][0] > CRITICAL[q][0][0]
    assert (bands, cases, special, pieces) == {
        2: (29, 191, 8, 42), 4: (15, 120, 2, 38),
        8: (14, 200, 9, 33), 16: (7, 454, 17, 31),
    }[q]
    print(f"1/{q} | {budget}n | {errors:,} | +{gain:,} | {surplus:,} | {bands} | "
          f"{cases} ({special} weighted) | {pieces}", flush=True)
    expected = {2: ("high", 5905580019), 4: ("secant", 2415919093),
                8: ("tangent", 1409286130), 16: ("tangent", 754974705)}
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
    assert local_checks() == 308
    print("rate | budget | errors | gain | primary surplus | high bands | quadratic cases "
          "| linear pieces")
    for denominator in (2, 4, 8, 16):
        for multiple in (1, 2):
            verify(denominator, multiple, args.smt)
