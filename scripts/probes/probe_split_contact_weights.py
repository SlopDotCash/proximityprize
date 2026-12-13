#!/usr/bin/env python3
"""Check four list floors using separate charges on repeated leading-coefficient factors."""
# SPDX-License-Identifier: MIT OR Apache-2.0
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import cache
from math import isqrt

if __package__:
    from . import probe_symmetric_all as base
else:
    import probe_symmetric_all as base

N, require = base.N, base.require

# Agreement numerator over 100000, primary order, derivative cap,
# divisor for L, first linear degree tested, excess times 10000.
CONFIG = {
    2: (69880, 21, 5, 400, 2, 9600),
    4: (48310, 15, 6, 400, 3, 9600),
    8: (33530, 13, 5, 256, 5, 9300),
    16: (23425, 10, 5, 128, 7, 8500),
}
CUT = {2: 11, 4: 10, 8: 11, 16: 12}
# All entries use the same conventions as probe_symmetric_all.py.
BOARDS = {
    2: {
        2: [
            (10000, 2526, 8095, 375, 0, 7110647521),
            (20000, 4656, 15039, 574, 0, 9299233763),
            (10000, 2229, 6206, 167, 0, 14051031647),
            (40000, 7729, 22919, 492, 0, 15756946526),
        ],
        3: [
            (10000, 1041, 8730, 316, 0, 3715199487),
            (40000, 4166, 34240, 1096, 0, 5951640796),
            (10000, 1140, 8237, 245, 0, 8339673774),
            (40000, 8520, 26784, 832, 0, 11002844726),
            (40000, 7729, 23418, 539, 0, 15756946526),
        ],
        4: [
            (10000, 744, 7506, 163, 0, 7007471676),
            (10000, 942, 7216, 156, 0, 11604769604),
            (10000, 1041, 6597, 124, 0, 15756946526),
        ],
        5: [
            (10000, 744, 6769, 127, 0, 9514356866),
            (40000, 2979, 25704, 395, 0, 15756946526),
        ],
    },
    4: {
        2: [
            (160000, 51500, 144249, 10033, 0, 3050736151),
            (10000, 3020, 8603, 515, 0, 3960549902),
            (10000, 2624, 7591, 322, 0, 6275177069),
            (10000, 2624, 6315, 198, 0, 7780870139),
        ],
        3: [
            (40000, 7333, 35966, 2070, 0, 2272622755),
            (40000, 7729, 34710, 1775, 0, 3393160541),
            (40000, 10104, 30035, 1316, 0, 5507534384),
            (40000, 9312, 26101, 827, 0, 7780870139),
        ],
        4: [
            (40000, 5750, 31155, 1178, 0, 4040726186),
            (10000, 2130, 6801, 232, 0, 7036070903),
            (40000, 9312, 23285, 635, 0, 7780870139),
        ],
        5: [
            (10000, 1239, 6966, 198, 0, 5737690904),
            (40000, 7333, 24497, 647, 0, 7780870139),
        ],
        6: [
            (10000, 1140, 6363, 148, 0, 7426989782),
            (40000, 7729, 22609, 556, 0, 7780870139),
        ],
    },
    8: {
        2: [
            (80000, 29708, 74548, 6306, 0, 1748491292),
            (20000, 6635, 16770, 1030, 0, 2959034175),
            (100000, 30208, 68877, 2776, 0, 4680333241),
        ],
        3: [
            (40000, 8916, 36247, 2414, 0, 1615477294),
            (40000, 11687, 31893, 1778, 0, 3026085284),
            (10000, 2822, 6664, 254, 0, 4680333241),
        ],
        4: [
            (10000, 1734, 7843, 338, 0, 2862461860),
            (10000, 2723, 6406, 234, 0, 4680333241),
        ],
        5: [
            (10000, 1536, 7016, 231, 0, 4061400396),
            (40000, 10104, 23302, 709, 0, 4680333241),
        ],
    },
    16: {
        2: [
            (100000, 42083, 97441, 10343, 0, 870452700),
            (20000, 8218, 18157, 1584, 0, 1379268520),
            (10000, 3317, 7876, 430, 0, 2515240229),
        ],
        3: [
            (40000, 9312, 36290, 2493, 0, 1200410184),
            (40000, 13270, 29353, 1527, 0, 2515240229),
        ],
        4: [
            (40000, 7729, 31462, 1461, 0, 2088648026),
            (40000, 13666, 24947, 1049, 0, 2515240229),
        ],
        5: [
            (40000, 6937, 28554, 1075, 0, 2515240229),
        ],
    },
}

# Unsplit profile prices in units of 1/1000000. Zero passes every
# rate or band value in the corresponding position.
PRICES = {
    (): [
        (0, 0, {'content': 1553993}),
    ],
    ((1, 1),): [
        (2, 0, {'content': 1438993}),
        (4, 0, {'content': 2000000}),
        (8, 0, {'content': 2000000}),
        (16, 0, {'content': 2000000}),
    ],
    ((1, 1), (2, 1)): [
        (2, 0, {'content': 1448337, 'res10': 1000000}),
        (4, 0, {'content': 1653846, 'pole1': 230769, 'res10': 769231}),
        (8, 0, {'content': 1709469, 'pole1': 418937, 'res10': 581063}),
        (16, 0, {'content': 1823686, 'pole1': 647373, 'res10': 352627}),
    ],
    ((1, 1), (2, 1), (3, 1)): [
        (2, 0, {'content': 2000000, 'res20': 1000000, 'res21': 2000000}),
        (4, 0, {'content': 2000000, 'res10': 421669, 'pole2': 210834, 'res20': 789166, 'res21': 1578331}),
        (8, 0, {'content': 1700000, 'pole1': 200000, 'res10': 800000, 'pole2': 600000, 'res20': 400000}),
        (16, 0, {'content': 1765280, 'pole1': 530559, 'res10': 469441, 'pole2': 765280, 'res20': 234720}),
    ],
    ((1, 1), (2, 1), (3, 2)): [
        (0, 0, {'content': 1700000, 'pole1': 200000, 'res10': 800000, 'disc2': 1400000, 'pole2': 600000, 'res20': 400000}),
    ],
    ((1, 1), (2, 1), (4, 1)): [
        (0, 0, {'content': 2000000, 'res10': 353345, 'pole2': 451115, 'res20': 548885, 'res21': 1097770}),
    ],
    ((1, 1), (2, 1), (5, 1)): [
        (0, 0, {'content': 2000000, 'res10': 543228, 'pole2': 708646, 'res21': 291354}),
    ],
    ((1, 1), (2, 1), (6, 1)): [
        (0, 0, {'content': 1781844, 'pole1': 563689, 'res10': 436311, 'pole2': 912738, 'res20': 87262}),
    ],
    ((1, 1), (2, 2)): [
        (2, 0, {'content': 1441229, 'disc1': 882458, 'res10': 235084}),
        (4, 0, {'content': 1855417, 'disc1': 1710834, 'res10': 1000000}),
        (8, 0, {'content': 2000000, 'disc1': 2000000, 'res10': 1000000}),
        (16, 0, {'content': 1662386, 'disc1': 1675228, 'pole1': 324772, 'res10': 675228}),
    ],
    ((1, 1), (2, 2), (3, 1)): [
        (2, 0, {'content': 1210065, 'disc1': 894968, 'pole2': 263019, 'res20': 736981}),
        (8, 0, {'content': 2000000, 'disc1': 2000000, 'res10': 1000000, 'pole2': 666667, 'res21': 333333}),
        (16, 0, {'content': 1700000, 'disc1': 1800000, 'pole1': 200000, 'res10': 800000, 'pole2': 600000, 'res20': 400000}),
    ],
    ((1, 1), (2, 2), (4, 1)): [
        (0, 0, {'content': 1823529, 'disc1': 1882353, 'pole1': 117647, 'res10': 882353, 'pole2': 705882, 'res20': 294118}),
    ],
    ((1, 1), (2, 3)): [
        (2, 0, {'freq': -724985, 'content': 1459626, 'root00': 40374, 'disc1': 342305, 'res10': 473084, 'root12': 603863, 'sep': 13458}),
        (16, 0, {'content': 2000000, 'disc1': 2000000, 'res10': 1000000}),
    ],
    ((1, 1), (2, 4)): [
    ],
    ((1, 1), (3, 1)): [
        (2, 0, {'content': 1210065, 'pole1': 263019, 'res10': 736981}),
        (4, 0, {'content': 1408081, 'pole1': 408081, 'res10': 591919}),
        (8, 0, {'content': 1647210, 'pole1': 647210, 'res10': 352790}),
        (16, 0, {'content': 2000000, 'pole1': 1000000}),
    ],
    ((1, 1), (3, 1), (4, 1)): [
        (0, 0, {'content': 1718385, 'pole1': 187744, 'res10': 812256, 'pole2': 458496, 'res20': 541504, 'res21': 498051}),
    ],
    ((1, 1), (3, 1), (5, 1)): [
        (0, 0, {'content': 2000000, 'pole1': 1000000, 'pole2': 1000000}),
    ],
    ((1, 1), (3, 2)): [
        (2, 0, {'content': 1625000, 'disc1': 1250000, 'res10': 500000}),
        (4, 0, {'content': 2000000, 'disc1': 2000000, 'res10': 1000000}),
        (8, 0, {'content': 1498128, 'disc1': 1665419, 'pole1': 334581, 'res10': 665419}),
        (16, 0, {'content': 2000000, 'disc1': 1000000, 'pole1': 1000000}),
    ],
    ((1, 1), (4, 1)): [
        (2, 0, {'content': 1343750, 'pole1': 437500, 'res10': 562500}),
        (4, 0, {'content': 1320830, 'pole1': 547220, 'res10': 452780}),
        (8, 0, {'content': 2000000, 'pole1': 1000000}),
        (16, 0, {'content': 2000000, 'pole1': 1000000}),
    ],
    ((1, 1), (4, 2)): [
        (0, 0, {'content': 2000000, 'disc1': 1000000, 'pole1': 1000000}),
    ],
    ((1, 1), (5, 1)): [
        (2, 0, {'content': 1228571, 'pole1': 514286, 'res10': 485714}),
        (4, 0, {'content': 2000000, 'pole1': 1000000}),
        (8, 0, {'content': 2000000, 'pole1': 1000000}),
        (16, 0, {'content': 2000000, 'pole1': 1000000}),
    ],
    ((1, 1), (6, 1)): [
        (0, 0, {'content': 1323600, 'pole1': 729440, 'res10': 270560}),
    ],
    ((1, 1), (7, 1)): [
        (0, 0, {'content': 1466835, 'pole1': 822278, 'res10': 177722}),
    ],
    ((1, 1), (8, 1)): [
        (0, 0, {'content': 2000000, 'pole1': 1000000}),
    ],
    ((1, 2),): [
        (2, 0, {'content': 1441229, 'disc0': 500000}),
        (4, 0, {'content': 2000000, 'disc0': 1000000}),
        (8, 0, {'content': 2000000, 'disc0': 1000000}),
        (16, 0, {'content': 2000000, 'disc0': 1000000}),
    ],
    ((1, 2), (2, 1)): [
        (2, 0, {'freq': -1823431, 'content': 1000000, 'disc0': 455858, 'res10': 88285, 'root10': 1823431, 'top': 455858}),
        (4, 0, {'content': 1926429, 'disc0': 202321, 'pole1': 73571, 'res10': 1650537}),
        (8, 0, {'content': 1755345, 'disc0': 622328, 'pole1': 377672, 'res10': 622328}),
        (16, 0, {'content': 2000000, 'disc0': 615316, 'pole1': 615316, 'res10': 384684}),
    ],
    ((1, 2), (2, 1), (3, 1)): [
        (2, 0, {'content': 1500000, 'disc0': 500000, 'pole2': 200000, 'res21': 1600000}),
        (4, 0, {'content': 2000000, 'disc0': 666667, 'res10': 500000, 'pole2': 333333, 'res20': 166667, 'res21': 833333}),
        (8, 0, {'content': 1800000, 'disc0': 400000, 'pole1': 200000, 'res10': 1200000, 'pole2': 600000, 'res20': 400000}),
        (16, 0, {'content': 2000000, 'disc0': 503611, 'pole1': 503611, 'res10': 496389, 'pole2': 751805, 'res20': 248195}),
    ],
    ((1, 2), (2, 1), (4, 1)): [
        (0, 0, {'content': 1908281, 'disc0': 523588, 'pole1': 91719, 'res10': 366876, 'pole2': 541405}),
    ],
    ((1, 2), (2, 1), (5, 1)): [
        (0, 0, {'content': 2000000, 'disc0': 529543, 'pole1': 529543, 'res10': 470457, 'pole2': 882386, 'res20': 117614}),
    ],
    ((1, 2), (2, 2)): [
        (2, 0, {'content': 1500000, 'disc0': 500000, 'disc1': 1000000}),
        (4, 0, {'content': 2000000, 'disc1': 1000000, 'res10': 1000000}),
        (8, 0, {'content': 1897974, 'disc0': 663171, 'disc1': 1663171, 'pole1': 102026, 'res10': 897974}),
        (16, 0, {'content': 1723334, 'disc0': 723334, 'disc1': 1723334, 'pole1': 276666, 'res10': 723334}),
    ],
    ((1, 2), (2, 2), (3, 1)): [
        (0, 0, {'content': 1800000, 'disc0': 800000, 'disc1': 1800000, 'pole1': 200000, 'res10': 800000, 'pole2': 600000, 'res20': 400000}),
    ],
    ((1, 2), (2, 3)): [
        (2, 0, {'freq': -603863, 'content': 1026916, 'disc0': 473084, 'disc1': 342305, 'res10': 26916, 'root12': 603863, 'top': 446168}),
        (16, 0, {'content': 2000000, 'disc0': 1000000, 'disc1': 2000000, 'res10': 1000000}),
    ],
    ((1, 2), (3, 1)): [
        (2, 0, {'freq': -2892336, 'content': 1000000, 'disc0': 473084, 'res10': 53832, 'root10': 2892336, 'top': 473084}),
        (4, 0, {'content': 1611823, 'disc0': 611823, 'pole1': 388177, 'res10': 599011}),
        (8, 0, {'content': 1994756, 'disc0': 335081, 'pole1': 664919, 'res10': 335081}),
        (16, 0, {'content': 2000000, 'disc0': 1000000, 'pole1': 1000000}),
    ],
    ((1, 2), (3, 1), (4, 1)): [
        (0, 0, {'content': 2000000, 'disc0': 1000000, 'pole1': 1000000, 'pole2': 1000000}),
    ],
    ((1, 2), (3, 2)): [
        (2, 0, {'content': 2000000, 'disc0': 500000, 'disc1': 1500000}),
        (8, 0, {'content': 1684211, 'disc0': 684211, 'disc1': 1684211, 'pole1': 315789, 'res10': 684211}),
        (16, 0, {'content': 2000000, 'disc0': 1000000, 'disc1': 1000000, 'pole1': 1000000}),
    ],
    ((1, 2), (4, 1)): [
        (2, 0, {'freq': -4000000, 'content': 1000000, 'disc0': 500000, 'root10': 4000000, 'top': 500000}),
        (4, 0, {'content': 2000000, 'disc0': 250000, 'pole1': 750000, 'res10': 250000}),
        (8, 0, {'content': 2000000, 'disc0': 1000000, 'pole1': 1000000}),
        (16, 0, {'content': 2000000, 'disc0': 1000000, 'pole1': 1000000}),
    ],
    ((1, 2), (5, 1)): [
        (0, 0, {'content': 1362608, 'disc0': 324969, 'pole1': 675031}),
    ],
    ((1, 2), (6, 1)): [
        (0, 0, {'content': 1629851, 'disc0': 217537, 'pole1': 782463}),
    ],
    ((1, 2), (7, 1)): [
        (0, 0, {'content': 2000000, 'disc0': 1000000, 'pole1': 1000000}),
    ],
    ((1, 3),): [
        (2, 0, {'content': 1438993, 'disc0': 187002}),
        (4, 0, {'content': 2000000, 'disc0': 500000}),
        (8, 0, {'content': 2000000, 'disc0': 753406}),
        (16, 0, {'content': 2000000, 'disc0': 1000000}),
    ],
    ((1, 3), (2, 1)): [
        (2, 0, {'content': 1455858, 'disc0': 77735, 'res10': 844531}),
        (4, 0, {'content': 1968428, 'disc0': 106314, 'pole1': 196843, 'res10': 590528}),
        (8, 0, {'content': 1777778, 'disc0': 500000, 'pole1': 277778, 'res10': 944444}),
        (16, 0, {'content': 2000000, 'disc0': 589727, 'pole1': 589727, 'res10': 410273}),
    ],
    ((1, 3), (2, 1), (3, 1)): [
        (2, 0, {'content': 2000000, 'res20': 500000, 'res21': 2000000}),
        (8, 0, {'content': 2000000, 'disc0': 333333, 'pole1': 125000, 'res10': 1291667, 'pole2': 666667}),
        (16, 0, {'content': 2000000, 'disc0': 500000, 'pole1': 500000, 'res10': 500000, 'pole2': 750000, 'res20': 250000}),
    ],
    ((1, 3), (2, 1), (4, 1)): [
        (0, 0, {'content': 2000000, 'disc0': 500000, 'pole1': 500000, 'res10': 500000, 'pole2': 875000}),
    ],
    ((1, 3), (2, 2)): [
        (2, 0, {'content': 1473084, 'disc0': 157695, 'disc1': 946168, 'res10': 53832}),
        (4, 0, {'content': 2000000, 'disc0': 500000, 'disc1': 1500000}),
        (16, 0, {'content': 1722222, 'disc0': 722222, 'disc1': 1722222, 'pole1': 277778, 'res10': 722222}),
    ],
    ((1, 3), (2, 3)): [
    ],
    ((1, 3), (3, 1)): [
        (2, 0, {'freq': -2594891, 'content': 1351277, 'disc0': 175639, 'root02': 297445, 'res10': 351277, 'root10': 2297445, 'top': 121807}),
        (4, 0, {'content': 1847584, 'disc0': 60542, 'pole1': 363250, 'res10': 515666}),
        (8, 0, {'content': 2000000, 'disc0': 405099, 'pole1': 607649, 'res10': 392351}),
        (16, 0, {'content': 2000000, 'disc0': 889615, 'pole1': 963205}),
    ],
    ((1, 3), (3, 2)): [
        (0, 0, {'content': 2000000, 'disc0': 1000000, 'disc1': 1000000, 'pole1': 1000000}),
    ],
    ((1, 3), (4, 1)): [
        (2, 0, {'content': 1520833, 'disc0': 125000, 'pole1': 479167, 'res10': 270833}),
        (4, 0, {'content': 2000000, 'disc0': 285714, 'pole1': 714286}),
        (8, 0, {'content': 2000000, 'disc0': 500000, 'pole1': 875000}),
        (16, 0, {'content': 2000000, 'disc0': 909513, 'pole1': 977378}),
    ],
    ((1, 3), (5, 1)): [
        (0, 0, {'content': 1962965, 'disc0': 145503, 'pole1': 708995}),
    ],
    ((1, 3), (6, 1)): [
        (0, 0, {'content': 2000000, 'disc0': 1000000, 'pole1': 1000000}),
    ],
    ((1, 4),): [
        (2, 0, {'content': 1448337, 'disc0': 241390}),
        (4, 0, {'content': 2000000, 'disc0': 333333}),
        (8, 0, {'content': 2000000, 'disc0': 500000}),
        (16, 0, {'content': 2000000, 'disc0': 724474}),
    ],
    ((1, 4), (2, 1)): [
        (2, 0, {'freq': -823431, 'content': 1217657, 'disc0': 108828, 'root03': 129372, 'res10': 435314, 'root10': 694059, 'top': 238201}),
        (4, 0, {'content': 1913043, 'disc0': 217391, 'pole1': 86957, 'res10': 826087}),
        (8, 0, {'content': 1921141, 'disc0': 307047, 'pole1': 511745}),
        (16, 0, {'content': 2000000, 'disc0': 500000, 'pole1': 500000, 'res10': 500000}),
    ],
    ((1, 4), (2, 1), (3, 1)): [
        (0, 0, {'content': 2000000, 'disc0': 500000, 'pole1': 500000, 'res10': 500000, 'pole2': 833333}),
    ],
    ((1, 4), (2, 2)): [
        (2, 0, {'content': 1750000, 'disc0': 250000, 'disc1': 1000000}),
        (16, 0, {'content': 2000000, 'disc0': 500000, 'disc1': 1500000, 'pole1': 500000, 'res10': 500000}),
    ],
    ((1, 4), (3, 1)): [
        (2, 0, {'freq': -1892336, 'content': 1210766, 'disc0': 105383, 'root03': 156934, 'res10': 421533, 'root10': 1735402, 'top': 262318}),
        (4, 0, {'content': 1840000, 'disc0': 280000, 'pole1': 600000}),
        (8, 0, {'content': 2000000, 'disc0': 358391, 'pole1': 691724}),
        (16, 0, {'content': 2000000, 'disc0': 608684, 'pole1': 869561}),
    ],
    ((1, 4), (4, 1)): [
        (2, 0, {'freq': -5000000, 'content': 1000000, 'root03': 1000000, 'root10': 4000000, 'top': 1000000}),
        (8, 0, {'content': 2000000, 'disc0': 418002, 'pole1': 813501}),
        (16, 0, {'content': 2000000, 'disc0': 618469, 'pole1': 904617}),
    ],
    ((1, 4), (5, 1)): [
        (0, 0, {'content': 2000000, 'disc0': 644334, 'pole1': 928867}),
    ],
    ((1, 5),): [
        (2, 0, {'content': 1448337, 'disc0': 166667}),
        (4, 0, {'content': 1798281, 'disc0': 266094}),
        (8, 0, {'content': 2000000, 'disc0': 384379}),
        (16, 0, {'content': 2000000, 'disc0': 500000}),
    ],
    ((1, 5), (2, 1)): [
        (2, 0, {'freq': -1784672, 'content': 1315389, 'disc0': 157695, 'res10': 53832, 'root10': 1784672, 'top': 157695}),
        (4, 0, {'content': 1732394, 'disc0': 309859, 'pole1': 450704}),
        (8, 0, {'content': 1921141, 'disc0': 307047, 'pole1': 511745}),
        (16, 0, {'content': 2000000, 'disc0': 480774, 'pole1': 673084, 'res10': 96155}),
    ],
    ((1, 5), (2, 2)): [
        (0, 0, {'content': 2000000, 'disc0': 400000, 'disc1': 1400000, 'pole1': 600000}),
    ],
    ((1, 5), (3, 1)): [
        (2, 0, {'freq': -3000000, 'content': 1333333, 'disc0': 166667, 'root10': 3000000, 'top': 166667}),
        (8, 0, {'content': 2000000, 'disc0': 333333, 'pole1': 666667}),
        (16, 0, {'content': 2000000, 'disc0': 500000, 'pole1': 833333}),
    ],
    ((1, 5), (4, 1)): [
        (0, 0, {'content': 2000000, 'disc0': 500000, 'pole1': 875000}),
    ],
    ((1, 6),): [
        (2, 0, {'content': 1448337, 'disc0': 144834}),
        (4, 0, {'content': 1663250, 'disc0': 221083}),
        (8, 0, {'content': 1968414, 'disc0': 322805}),
        (16, 0, {'content': 2000000, 'disc0': 452166}),
    ],
    ((1, 6), (2, 1)): [
        (2, 0, {'freq': -529197, 'content': 1421533, 'disc0': 105383, 'res10': 367701, 'root10': 529197, 'top': 51551}),
        (8, 0, {'content': 1900000, 'disc0': 300000, 'pole1': 500000}),
        (16, 0, {'content': 2000000, 'disc0': 401342, 'pole1': 602013}),
    ],
    ((1, 6), (3, 1)): [
        (0, 0, {'content': 2000000, 'disc0': 405594, 'pole1': 738928}),
    ],
    ((1, 7),): [
        (2, 0, {'content': 1363964, 'disc0': 121321}),
        (4, 0, {'content': 1500000, 'disc0': 166667}),
        (8, 0, {'content': 1807012, 'disc0': 269004}),
        (16, 0, {'content': 2000000, 'disc0': 376805}),
    ],
    ((1, 7), (2, 1)): [
        (0, 0, {'content': 2000000, 'disc0': 333333, 'pole1': 555556}),
    ],
    ((1, 8),): [
        (2, 0, {'content': 1300000, 'disc0': 100000}),
        (8, 0, {'content': 1750000, 'disc0': 250000}),
        (16, 0, {'content': 2000000, 'disc0': 333333}),
    ],
    ((1, 9),): [
        (0, 0, {'content': 2000000, 'disc0': 333333}),
    ],
    ((2, 1),): [
        (2, 0, {'freq': -2000000, 'all0': 558771, 'all1': 882458}),
        (4, 0, {'content': 1571429, 'pole0': 285714}),
        (8, 0, {'content': 1310630, 'pole0': 459580}),
        (16, 0, {'content': 1331608, 'pole0': 663216}),
    ],
    ((2, 1), (3, 1)): [
        (2, 0, {'content': 1273084, 'pole1': 200000, 'res10': 1600000}),
        (4, 0, {'content': 1832635, 'pole1': 332635, 'res10': 1334729}),
        (8, 0, {'content': 1700000, 'pole0': 200000, 'pole1': 600000}),
        (16, 0, {'content': 1277445, 'pole0': 554891, 'pole1': 777445}),
    ],
    ((2, 1), (3, 1), (4, 1)): [
        (0, 0, {'content': 1700000, 'pole0': 200000, 'pole1': 600000, 'pole2': 733333}),
    ],
    ((2, 1), (3, 2)): [
        (2, 0, {'content': 1500000, 'disc1': 1000000, 'res10': 1000000}),
        (8, 0, {'content': 1804964, 'disc1': 1695036, 'pole1': 304964, 'res10': 1390072}),
        (16, 0, {'content': 1700000, 'pole0': 200000, 'disc1': 1400000, 'pole1': 600000}),
    ],
    ((2, 1), (4, 1)): [
        (2, 0, {'content': 1500000, 'pole1': 333333, 'res10': 1333333}),
        (4, 0, {'content': 2000000, 'pole1': 666667, 'res10': 666667}),
        (8, 0, {'content': 1823529, 'pole0': 117647, 'pole1': 705882}),
        (16, 0, {'content': 1276729, 'pole0': 553459, 'pole1': 851153}),
    ],
    ((2, 1), (5, 1)): [
        (0, 0, {'content': 1729651, 'pole1': 614826, 'res10': 770349}),
    ],
    ((2, 1), (6, 1)): [
        (0, 0, {'content': 1878465, 'pole1': 751386, 'res10': 497228}),
    ],
    ((2, 1), (7, 1)): [
        (0, 0, {'content': 1297115, 'pole0': 594231, 'pole1': 932372}),
    ],
    ((2, 2),): [
        (2, 0, {'content': 1473084, 'disc0': 1000000}),
        (4, 0, {'content': 2000000, 'disc0': 2000000}),
        (8, 0, {'content': 2000000, 'disc0': 2000000}),
        (16, 0, {'content': 1458420, 'disc0': 1638947, 'pole0': 361053}),
    ],
    ((2, 2), (3, 1)): [
        (2, 0, {'freq': -3000000, 'content': 1000000, 'disc0': 1000000, 'root10': 3000000, 'top': 500000}),
        (4, 0, {'content': 1804348, 'disc0': 1608696, 'pole1': 391304, 'res10': 1043478}),
        (8, 0, {'content': 2000000, 'disc0': 2000000, 'pole1': 500000, 'res10': 1000000}),
        (16, 0, {'content': 1700000, 'disc0': 1800000, 'pole0': 200000, 'pole1': 600000}),
    ],
    ((2, 2), (4, 1)): [
        (2, 0, {'freq': -6000000, 'content': 1000000, 'root01': 2000000, 'root10': 4000000, 'top': 1000000}),
        (8, 0, {'content': 2000000, 'disc0': 2000000, 'pole1': 666667, 'res10': 666667}),
        (16, 0, {'content': 1823529, 'disc0': 1882353, 'pole0': 117647, 'pole1': 705882}),
    ],
    ((2, 2), (5, 1)): [
        (0, 0, {'content': 1884615, 'disc0': 1923077, 'pole0': 76923, 'pole1': 769231}),
    ],
    ((2, 3),): [
        (2, 0, {'freq': -548954, 'content': 725523, 'disc0': 362762, 'top': 181381, 'all5': 548954}),
        (4, 0, {'content': 1500000, 'disc0': 1000000}),
        (8, 10, {'content': 1500000, 'disc0': 1000000}),
        (16, 0, {'content': 2000000, 'disc0': 2000000}),
    ],
    ((2, 3), (3, 1)): [
        (0, 0, {'content': 2000000, 'disc0': 2000000, 'pole1': 750000}),
    ],
    ((2, 4),): [
    ],
    ((3, 1),): [
        (2, 0, {'freq': -3000000, 'all0': 775831, 'all2': 672506}),
        (4, 0, {'content': 1330129, 'pole0': 446581}),
        (8, 0, {'content': 1159400, 'pole0': 659400}),
        (16, 0, {'content': 1489021, 'pole0': 989021}),
    ],
    ((3, 1), (4, 1)): [
        (0, 0, {'content': 1729862, 'pole0': 180092, 'pole1': 453395, 'res10': 559263}),
    ],
    ((3, 1), (5, 1)): [
        (0, 0, {'content': 1684051, 'pole0': 210633, 'pole1': 605316}),
    ],
    ((3, 1), (6, 1)): [
        (0, 0, {'content': 1500000, 'pole0': 1000000, 'pole1': 1000000}),
    ],
    ((3, 2),): [
        (2, 0, {'content': 1750000, 'disc0': 1500000}),
        (4, 0, {'content': 2000000, 'disc0': 2000000}),
        (8, 0, {'content': 1458627, 'disc0': 1639084, 'pole0': 360916}),
        (16, 0, {'content': 1193290, 'disc0': 1306710, 'pole0': 693290}),
    ],
    ((3, 3),): [
        (0, 0, {'content': 1401443, 'disc0': 1600962, 'pole0': 399038}),
    ],
    ((4, 1),): [
        (2, 0, {'freq': -4000000, 'all0': 848047, 'all3': 607810}),
        (4, 0, {'content': 1148500, 'pole0': 567667}),
        (8, 0, {'content': 1330536, 'pole0': 887024}),
        (16, 0, {'content': 1500000, 'pole0': 1000000}),
    ],
    ((4, 1), (5, 1)): [
        (0, 0, {'content': 1500000, 'pole0': 1000000, 'pole1': 1000000}),
    ],
    ((4, 2),): [
        (2, 0, {'content': 2000000, 'disc0': 2000000}),
        (8, 0, {'content': 1500000, 'disc0': 1000000, 'pole0': 1000000}),
        (16, 0, {'content': 1500000, 'disc0': 1000000, 'pole0': 1000000}),
    ],
    ((5, 1),): [
        (2, 0, {'freq': -1956522, 'content': 956522, 'pole0': 434783, 'all0': 391304}),
        (4, 0, {'pole0': 690886, 'content': 1000000}),
        (8, 0, {'content': 1500000, 'pole0': 1000000}),
        (16, 0, {'content': 1500000, 'pole0': 1000000}),
    ],
    ((6, 1),): [
        (2, 0, {'content': 1100000, 'pole0': 600000}),
        (4, 0, {'content': 1500000, 'pole0': 1000000}),
        (8, 0, {'content': 1500000, 'pole0': 1000000}),
        (16, 0, {'content': 1500000, 'pole0': 1000000}),
    ],
    ((7, 1),): [
        (0, 0, {'pole0': 783905, 'content': 1000000}),
    ],
    ((8, 1),): [
        (0, 0, {'content': 1294118, 'pole0': 941176}),
    ],
    ((9, 1),): [
        (0, 0, {'content': 1500000, 'pole0': 1000000}),
    ],
}

# On these five combinations, split the multiplicity-two piece.
SPLITS = {
    (16, 11, ((1, 1), (2, 4))),
    (8, 10, ((1, 2), (2, 3))),
    (8, 8, ((2, 3),)),
    (8, 9, ((2, 3),)),
    (8, 10, ((2, 4),)),
}

# The fourth key is the ordinate degree of the piece shared with B.
# A negative fourth key in SPECIAL means that the profile was not split.
DIVIDED = {
    (16, 11, ((1, 1), (2, 4)), 0): {'content': 1833333, 'Bpole1': 666667, 'res10': 333333},
    (16, 11, ((1, 1), (2, 4)), 1): {'freq': -83333, 'content': 1625000, 'pole0': 166667, 'pole1': 250000, 'res10': 416667, 'root10': 83333, 'disc2': 250000, 'Bpole2': 500000, 'root21': 83333},
    (16, 11, ((1, 1), (2, 4)), 2): {'freq': -393534, 'content': 1754181, 'root00': 393534, 'disc1': 1836121, 'pole1': 163879, 'res10': 836121, 'root10': 393534, 'disc2': 327759, 'Bpole2': 557414, 'res20': 49052},
    (16, 11, ((1, 1), (2, 4)), 3): {'content': 2000000, 'disc1': 2000000, 'res10': 1000000, 'Bpole2': 500000, 'res21': 500000},
    (8, 10, ((1, 2), (2, 3)), 0): {'content': 2000000, 'Bpole1': 500000, 'res10': 500000},
    (8, 10, ((1, 2), (2, 3)), 1): {'content': 1785714, 'disc0': 642857, 'pole1': 214286, 'res10': 428571, 'disc2': 928571, 'Bpole2': 357143},
    (8, 10, ((1, 2), (2, 3)), 2): {'freq': -143021, 'content': 1964245, 'disc0': 750000, 'root00': 35755, 'disc1': 1750000, 'res10': 750000, 'Bpole2': 250000, 'res21': 750000, 'all0': 35755},
    (8, 8, ((2, 3),), 0): {'content': 1333333, 'Bpole0': 666667},
    (8, 8, ((2, 3),), 1): {'content': 1400000, 'pole0': 400000, 'disc1': 800000, 'Bpole1': 400000},
    (8, 8, ((2, 3),), 2): {'content': 1857074, 'disc0': 2000000, 'res10': 2000000, 'top': 142926},
    (8, 9, ((2, 3),), 0): {'content': 1000000, 'Bpole0': 461150},
    (8, 9, ((2, 3),), 1): {'content': 1771953, 'pole0': 152031, 'disc1': 1543906, 'Bpole1': 152031, 'res10': 1239843},
    (8, 9, ((2, 3),), 2): {'content': 2000000, 'disc0': 2000000, 'res10': 2000000},
    (8, 10, ((2, 4),), 0): {'content': 1000000, 'Bpole0': 333333},
    (8, 10, ((2, 4),), 1): {'content': 1666667, 'pole0': 222222, 'Bpole1': 555556},
    (8, 10, ((2, 4),), 2): {'freq': -666667, 'content': 2000000, 'disc0': 2000000, 'root00': 666667, 'Bpole1': 666667},
    (8, 10, ((2, 4),), 3): {'freq': -118993, 'content': 1750000, 'disc0': 1381007, 'root01': 118993, 'Bpole1': 500000},
}

# Each row gives the inclusive right edge in thousandths, the cap, base
# order, hit penalties, site prices, and the tangent point.
SPECIAL = {
    (4, 9, ((1, 1), (2, 3)), -1): [
        (1000, 61000, 139097, {'root00': 13938},
         {'content': 9839000000, 'disc1': 6429160000}, 66287264267259),
    ],
    (8, 9, ((1, 1), (2, 3)), -1): [
        (1000, 71000, 160380, {'root00': 15963, 'root11': 15963},
         {'content': 16299240000, 'disc1': 7733120000}, 50184091317254),
    ],
    (8, 10, ((1, 1), (2, 3)), -1): [
        (1000, 71000, 150627, {'root00': 15497, 'root11': 12259},
         {'content': 14468480000, 'disc1': 7305240000}, 47765414796288),
    ],
    (8, 9, ((1, 3), (2, 2)), -1): [
        (1000, 71000, 181250, {'root10': 45046},
         {'content': 20696440000, 'disc0': 5174120000, 'disc1': 12328280000}, 50184091317254),
    ],
    (8, 10, ((1, 3), (2, 2)), -1): [
        (1000, 71000, 143637, {'root10': 11195},
         {'content': 15355440000, 'disc0': 974240000, 'disc1': 7868520000, 'res10': 4945840000}, 47765414796288),
    ],
    (16, 11, ((1, 3), (2, 3)), -1): [
        (1000, 76000, 201464, {'root10': 13586, 'sep': 15954},
         {'content': 6054240000, 'disc0': 1818400000, 'disc1': 1818400000}, 35713487615912),
    ],
    (8, 10, ((1, 4), (2, 2)), -1): [
        (1000, 71000, 164027, {'root10': 33216},
         {'content': 18250880000, 'disc0': 3041800000, 'disc1': 9824600000, 'res10': 699160000}, 47765414796288),
    ],
    (2, 10, ((2, 4),), -1): [
        (500, 42000, 179548, {'root03': 1618, 'sep': 8362},
         {'content': 913640000, 'disc0': 117040000}, 90854282021867),
        (750, 42000, 181487, {'sep': 8985},
         {}, 89056955734028),
        (1000, 42000, 176927, {'sep': 8524},
         {}, 87894114663209),
    ],
    (16, 10, ((2, 4),), -1): [
        (1000, 76000, 207554, {'root01': 6198, 'sep': 20557},
         {'content': 2711920000}, 37168668227731),
    ],
    (16, 11, ((2, 4),), -1): [
        (500, 81000, 201326, {'root01': 2733, 'sep': 20744},
         {'content': 1195400000}, 35282983694399),
        (1000, 81000, 195305, {'sep': 20497},
         {}, 34562489358757),
    ],
    (16, 11, ((1, 1), (2, 4)), 4): [
        (1000, 76000, 164410, {'red1': 13488},
         {'content': 5939480000, 'disc1': 5939480000, 'res10': 3296720000}, 35713487615912),
    ],
    (8, 10, ((1, 2), (2, 3)), 3): [
        (500, 76000, 182633, {'red1': 3835, 'sep': 11776},
         {'content': 1668480000, 'disc0': 1521720000, 'disc1': 1668480000, 'res10': 146720000}, 47165748719731),
        (1000, 71000, 185508, {'root10': 15538, 'red1': 15538},
         {}, 47190985086410),
    ],
    (8, 8, ((2, 3),), 3): [
        (1000, 71000, 175712, {'root01': 11921, 'red0': 10619},
         {'content': 7412560000, 'disc0': 4648160000, 'top': 2469360000}, 52808306162083),
    ],
    (8, 9, ((2, 3),), 3): [
        (1000, 71000, 173288, {'root01': 10856, 'red0': 10856},
         {'content': 9429400000, 'disc0': 4714720000}, 50184091317254),
    ],
    (8, 10, ((2, 4),), 4): [
        (1000, 71000, 154805, {'red0': 10200},
         {'content': 725680000, 'disc0': 4294400000, 'top': 3568720000}, 47765414796288),
    ],
}


def refinements(profile):
    """Enumerate the degree of the repeated layer shared with B."""
    table = dict(profile)
    require(set(table) <= {1, 2} and 2 in table, "split shape")
    for shared in range(table[2] + 1):
        factors = [(1, table[1])] if 1 in table else []
        if shared:
            factors.append((2, shared))
        if shared < table[2]:
            factors.append((2, table[2] - shared))
        yield tuple(factors), shared


def layer_types(profile, shared):
    for i, (power, a) in enumerate(profile):
        if power != 2 or shared < 0:
            continue
        common = shared > 0 and (i == 0 or profile[i-1][0] == 1)
        yield i, a, common


def marks(profile, shared, cap):
    if shared < 0:
        yield from base.marks(profile, cap + 2)
        return
    for o, fixed, hit in base.marks(profile, cap + 2):
        ell = fixed["content"] + sum(m * hit[f"root{i}0"] for i, (m, a) in enumerate(profile))
        p = max(0, o - 2 + (ell >= o - 1))
        for i, a, common in layer_types(profile, shared):
            l = hit[f"root{i}0"]
            v = isqrt(fixed[f"disc{i}"] - l * (l-1))
            if common:
                hit[f"red{i}"] = max(0, o - 1 - l)
            else:
                fixed[f"Bpole{i}"] = l*p + v*(o-p)
        yield o, fixed, hit


def resources(profile, shared, cap, d, D, t):
    for costs in base.resources(d, D, t, profile, cap):
        for i, a, common in layer_types(profile, shared):
            weight = costs[f"root{i}0"]
            if common:
                costs[f"red{i}"] = costs["sep"] - weight
            else:
                costs[f"Bpole{i}"] = costs[f"pole{i}"] - weight + a
        yield costs


@cache
def bias(profile, shared, cap, items):
    prices = dict(items)
    require(all(k == "freq" or p >= 0 for k, p in items), "nonnegative site prices")
    return max(10**6 * o - base.weighted(prices, fixed) - min(0, base.weighted(prices, hit))
               for o, fixed, hit in marks(profile, shared, cap))


def special(key, profile, d, t, degree, L):
    q, b, original, shared = key
    left = b*d - 2
    for right, h, a, penalties, site, W0 in SPECIAL[key]:
        require(h >= 2 and min([a, *penalties.values(), *site.values()]) >= 0,
                "nonnegative prices")
        require(all(k == "sep" or k.startswith(("root", "red")) for k in penalties),
                "individual price keys")
        require(all(k in ("content", "top") or k.startswith(("disc", "res")) for k in site),
                "global price keys")

        def residual(o, fixed, hit):
            m = max(0, a - base.weighted(penalties, hit))
            return base.contact(m, h) - base.contact(m-o, h-2) - base.weighted(site, fixed)

        upper = max(residual(*row) for row in marks(profile, shared, b))
        last = b*d - 3 + right*d//1000
        require(left <= last <= (b+1)*d-3, "special interval")
        for D in (left, last):
            for prices in resources(profile, shared, b, d, D, t):
                require((set(penalties) | set(site)) <= set(prices), "split features")
                W = a*t - base.weighted(penalties, prices)
                cost = upper*N + base.weighted(site, prices)
                require(W - D >= h*(d-1), "special source rows")
                require(L - 4*degree**2 > F(2*W, d) + h*degree, "special resultant")
                tangent = base.source(d, W, h, D, 2) - 8*(W-W0)**2
                require(tangent > 8*d*cost, f"special quotient {(key, D)}")
        left = last + 1
    require(left == (b+1)*d-2, "complete special coverage")


def quadratics(q, d, t, degree, L):
    total = refined = weighted = 0
    least = None
    for b in range(2, CUT[q]):
        lo, hi = b*d-2, (b+1)*d-3
        r = 50000

        def floor(D, h):
            price = base.contact(r, h) - base.contact(r, h-2)
            step = base.contact(r, h-2) - base.contact(r-1, h-2)
            return F(base.source(d, r*t, h, D, 2) - 8*d*N*price, 8*d*N*step)

        if q == 4 and b == 9:
            r, h = 200000, 89360
        else:
            h = max(range(500, r+1, 500), key=lambda H: floor((lo+hi)//2, H))
        require(L > 2*((r*t-1)//d) + h*b, "uniform mixed resultant")
        for original in base.profile_sizes(b-2):
            total += 1
            key = q, b, original
            profiles = refinements(original) if key in SPLITS else [(original, -1)]
            for profile, shared in profiles:
                refined += 1
                ext = (*key, shared)
                if ext in SPECIAL:
                    weighted += 1
                    special(ext, profile, d, t, degree, L)
                    continue
                if shared >= 0:
                    prices = DIVIDED[ext]
                    cap = b
                else:
                    rows = [p for r0, b0, p in PRICES[original] if r0 in (0, q) and b0 in (0, b)]
                    require(len(rows) == 1, "unique unsplit prices")
                    prices = rows[0]
                    cap = 11
                add = bias(profile, shared, cap, tuple(prices.items()))
                for D in (lo, hi):
                    for costs in resources(profile, shared, cap, d, D, t):
                        require(set(prices) <= set(costs), "known global price keys")
                        upper = F(add*N + base.weighted(prices, costs), N*10**6)
                        gap = floor(D, h) - upper
                        require(gap > 0, f"ordinary quadratic bound {(q, b, original, shared, D)}")
                        least = gap if least is None else min(least, gap)
    return total, refined, weighted, least


def nonlinear(q, d, t, P, h0, degree, L):
    require(set(BOARDS[q]) == set(range(2, h0+1)), "all nonlinear degrees")
    count = 0
    for v, rows in BOARDS[q].items():
        left = CUT[q]*d - 2 if v == 2 else v*(d-1)
        for r, h, a, b, c, last in rows:
            count += 1
            require(h >= v and min(a, b, c) >= 0 and left <= last < P, "valid nonlinear range")
            require(v*(b+c)**2 <= (h-v+1)*(2*(b+c)+1), "concavity")
            for o in range(degree+v+1):
                m = max(0, a - b*max(0, o-1) - c*max((o+1)//2, o-v))
                require(base.contact(m, h) - base.contact(m-o, h-v) <= r*r, "site price")
            for D in (left, last):
                W = a*t - b*(D-d+1) - c*(D-v*(d-1))
                require(W-D >= h*(d-1), "nonnegative source rows")
                require(L-degree**2-degree > v*((W-1)//d) + h*degree, "mixed resultant")
                require(base.source(d, W, h, D, v) > 8*d*N*r*r, "nonlinear quotient")
            left = last + 1
        require(left == P, "complete nonlinear coverage")
    return count


def verify(q):
    num, r0, h0, divisor, first, price = CONFIG[q]
    t = (num*N + 99999)//100000
    d, L, J = N//q - 1, N//divisor, F(price, 10000)
    P, degree = r0*t, (r0*t-1)//(d-1)
    gain = base.primary(P, h0, d) - N*base.contact(r0, h0)
    require(gain > 0 and h0*L+degree <= N, "primary and small groups")
    count = nonlinear(q, d, t, P, h0, degree, L)
    total, refined, special_count, gap = quadratics(q, d, t, degree, L)
    M = N - (h0-1)*L - degree
    require(M > max(degree, first-1 + (2*first-4)*d, F(N-d, t-d)), "small linear groups")
    max(base.linear(q, d, t, P, degree, b, M, J) for b in range(first, degree+1))
    dim = (int(N*(1+J)) + degree)//2
    nullity = M - dim
    require(nullity > 1, "cofactor kernel")
    integral = (M-1)//(nullity-1)
    split = (12*degree+2)*integral + 5
    require(nullity + 1 > split and 6*d*M*M < 2**157, "moving branch and characteristic")
    require(t > F(N, M) + F(M-1, M-2)*d, "stationary branch")
    print(f"1/{q} safe through {N-t:,}. Primary surplus {gain:,}, {count} high intervals, "
          f"{total} profiles before splitting, {refined} after, {special_count} special.")
    print(f"  Ordinary gap times 10^6 >= {int(gap*10**6):,}. Rank <= {dim:,}, "
          f"nullity >= {nullity:,}, integral degree <= {integral:,}, split <= {split:,}.")
    return N - t


if __name__ == "__main__":
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    require([verify(q) for q in (2, 4, 8, 16)] == [323411037, 555017148, 713716190, 822217801],
            "integer safety counts")
