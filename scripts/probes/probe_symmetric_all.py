#!/usr/bin/env python3
"""All-center list safety using individual contacts and a symmetric contact matrix."""
# SPDX-License-Identifier: MIT OR Apache-2.0
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import cache
from itertools import product

N = 1 << 30
# Agreement numerator over 100,000, primary order, primary derivative cap,
# population divisor, first total degree requiring a linear-factor check,
# and upper bound on excess times 10,000.
CONFIG = {
    2: (69900, 21, 5, 400, 2, 9700),
    4: (48330, 15, 6, 400, 3, 9700),
    8: (33670, 11, 5, 256, 5, 9300),
    16: (23450, 10, 5, 128, 7, 8500),
}

# Each tuple contains (site price square root, derivative cap, base order,
# derivative penalty, leading coefficient penalty, inclusive upper weight).
BOARDS = {
    2: {
        2: [
            (100000, 20312, 90862, 4460, 0, 5928654420),
            (10000, 2526, 8095, 375, 0, 7147305706),
            (20000, 4656, 15039, 574, 0, 9326789645),
            (40000, 8520, 25252, 676, 0, 14280342908),
            (40000, 7729, 22919, 492, 0, 15761456234),
        ],
        3: [
            (10000, 1041, 8730, 316, 0, 3786966539),
            (40000, 4166, 34240, 1096, 0, 6028642306),
            (10000, 1140, 8237, 245, 0, 8408697434),
            (40000, 6145, 28776, 798, 0, 11937357236),
            (10000, 1932, 5695, 125, 0, 15761456234),
        ],
        4: [
            (10000, 744, 7506, 163, 0, 7111836402),
            (10000, 942, 7216, 156, 0, 11681467231),
            (10000, 1041, 6597, 124, 0, 15761456234),
        ],
        5: [
            (40000, 2583, 26918, 453, 0, 9618377280),
            (40000, 3374, 25525, 422, 0, 15761456234),
        ],
    },
    4: {
        2: [
            (160000, 51500, 144249, 10033, 0, 3086340491),
            (160000, 49916, 128518, 6922, 0, 4721878970),
            (10000, 2921, 6340, 218, 0, 7784091359),
        ],
        3: [
            (40000, 7333, 35966, 2070, 0, 2303697710),
            (40000, 7729, 34710, 1775, 0, 3424010432),
            (40000, 10104, 30035, 1316, 0, 5528170305),
            (40000, 9312, 26101, 827, 0, 7784091359),
        ],
        4: [
            (40000, 5750, 31155, 1178, 0, 4074830587),
            (10000, 2130, 6801, 232, 0, 7060550900),
            (40000, 9312, 23285, 635, 0, 7784091359),
        ],
        5: [
            (10000, 1239, 6966, 198, 0, 5777975738),
            (40000, 7333, 24497, 647, 0, 7784091359),
        ],
        6: [
            (10000, 1140, 6363, 148, 0, 7472027000),
            (40000, 7729, 22609, 556, 0, 7784091359),
        ],
    },
    8: {
        2: [
            (250000, 90364, 234489, 19674, 0, 1875412374),
            (250000, 85416, 195096, 10748, 0, 3556679160),
            (250000, 82942, 166005, 6826, 0, 3976817602),
        ],
        3: [
            (40000, 8124, 36127, 2247, 0, 1751965061),
            (10000, 2723, 7719, 379, 0, 3670272217),
            (40000, 12083, 26090, 1014, 0, 3976817602),
        ],
        4: [
            (10000, 1734, 7843, 338, 0, 3015828791),
            (40000, 10895, 26634, 1050, 0, 3976817602),
        ],
        5: [
            (40000, 5750, 28034, 887, 0, 3976817602),
        ],
    },
    16: {
        2: [
            (300000, 126250, 292326, 31031, 0, 907418152),
            (100000, 40104, 91386, 7916, 0, 1391799441),
            (10000, 3317, 7876, 430, 0, 2517924579),
        ],
        3: [
            (40000, 9312, 36290, 2493, 0, 1218977750),
            (40000, 13270, 29353, 1527, 0, 2517924579),
        ],
        4: [
            (40000, 7729, 31462, 1461, 0, 2110083656),
            (40000, 13666, 24947, 1049, 0, 2517924579),
        ],
        5: [
            (40000, 6937, 28554, 1075, 0, 2517924579),
        ],
    },
}


# The upper interval for each profile can span several degrees. The
# coefficient costs below also cover any smaller true ordinate degrees.
CUTOFF = {2: 10, 4: 10, 8: 10, 16: 11}
PRICES = {
    (): [
        (0, 0, {'content': 156346}),
    ],
    ((1, 1),): [
        (0, 0, {'freq': -100000, 'top': 71892, 'all0': 100000}),
    ],
    ((1, 1), (2, 1)): [
        (0, 0, {'content': 159407, 'pole1': 24313, 'res10': 75687}),
    ],
    ((1, 1), (2, 1), (3, 1)): [
        (0, 0, {'content': 200000, 'res10': 65367, 'pole2': 32683, 'res20': 67317, 'res21': 134633}),
    ],
    ((1, 1), (2, 1), (4, 1)): [
        (0, 0, {'content': 200000, 'res10': 68197, 'pole2': 56066, 'res20': 43934, 'res21': 87869}),
    ],
    ((1, 1), (2, 1), (5, 1)): [
        (0, 0, {'content': 179310, 'pole1': 58621, 'res10': 41379, 'pole2': 89655, 'res20': 10345}),
    ],
    ((1, 1), (2, 2)): [
        (2, 0, {'content': 137500, 'disc1': 75000, 'res10': 50000}),
        (4, 0, {'content': 187200, 'disc1': 174399, 'res10': 100000}),
        (8, 0, {'content': 200000, 'disc1': 200000, 'res10': 100000}),
        (16, 0, {'content': 167615, 'disc1': 164770, 'pole1': 35230, 'res10': 64770}),
    ],
    ((1, 1), (2, 2), (3, 1)): [
        (0, 0, {'content': 170000, 'disc1': 180000, 'pole1': 20000, 'res10': 80000, 'pole2': 60000, 'res20': 40000}),
    ],
    ((1, 1), (2, 3)): [
        (2, 0, {'freq': -100000, 'content': 150000, 'disc1': 25000, 'res10': 50000, 'root12': 100000, 'top': 12500}),
        (16, 0, {'content': 200000, 'disc1': 200000, 'res10': 100000}),
    ],
    ((1, 1), (3, 1)): [
        (2, 0, {'content': 144444, 'pole1': 37037, 'res10': 62963}),
        (4, 0, {'content': 144208, 'pole1': 44208, 'res10': 55792}),
        (8, 0, {'content': 170151, 'pole1': 70151, 'res10': 29849}),
        (16, 0, {'content': 200000, 'pole1': 100000}),
    ],
    ((1, 1), (3, 1), (4, 1)): [
        (0, 0, {'content': 200000, 'pole1': 100000, 'pole2': 100000}),
    ],
    ((1, 1), (3, 2)): [
        (2, 0, {'content': 162500, 'disc1': 125000, 'res10': 50000}),
        (4, 0, {'content': 200000, 'disc1': 200000, 'res10': 100000}),
        (8, 0, {'content': 145949, 'disc1': 163966, 'pole1': 36034, 'res10': 63966}),
        (16, 0, {'content': 200000, 'disc1': 100000, 'pole1': 100000}),
    ],
    ((1, 1), (4, 1)): [
        (2, 0, {'content': 130000, 'pole1': 46667, 'res10': 53333}),
        (4, 0, {'content': 138353, 'pole1': 58902, 'res10': 41098}),
        (8, 0, {'content': 200000, 'pole1': 100000}),
        (16, 0, {'content': 200000, 'pole1': 100000}),
    ],
    ((1, 1), (5, 1)): [
        (0, 0, {'content': 136555, 'pole1': 68277, 'res10': 31723}),
    ],
    ((1, 1), (6, 1)): [
        (0, 0, {'content': 148829, 'pole1': 79532, 'res10': 20468}),
    ],
    ((1, 1), (7, 1)): [
        (0, 0, {'content': 200000, 'pole1': 100000}),
    ],
    ((1, 2),): [
        (0, 0, {'content': 170275, 'disc0': 70275}),
    ],
    ((1, 2), (2, 1)): [
        (2, 0, {'freq': -182902, 'content': 100000, 'disc0': 45725, 'res10': 8549, 'root10': 182902, 'top': 45725}),
        (4, 0, {'content': 191410, 'disc0': 21476, 'pole1': 8590, 'res10': 161343}),
        (8, 0, {'content': 183139, 'disc0': 58430, 'pole1': 41570, 'res10': 58430}),
        (16, 0, {'content': 200000, 'disc0': 68753, 'pole1': 68753, 'res10': 31247}),
    ],
    ((1, 2), (2, 1), (3, 1)): [
        (2, 0, {'content': 180000, 'disc0': 20000, 'pole2': 20000, 'res21': 160000}),
        (4, 0, {'content': 200000, 'disc0': 66667, 'res10': 50000, 'pole2': 33333, 'res20': 16667, 'res21': 83333}),
        (8, 0, {'content': 180000, 'disc0': 40000, 'pole1': 20000, 'res10': 120000, 'pole2': 60000, 'res20': 40000}),
        (16, 0, {'content': 200000, 'disc0': 54958, 'pole1': 54958, 'res10': 45042, 'pole2': 77479, 'res20': 22521}),
    ],
    ((1, 2), (2, 1), (4, 1)): [
        (0, 0, {'content': 200000, 'disc0': 55388, 'pole1': 55388, 'res10': 44612, 'pole2': 85129, 'res20': 14871}),
    ],
    ((1, 2), (2, 2)): [
        (2, 0, {'content': 150000, 'disc0': 50000, 'disc1': 100000}),
        (4, 0, {'content': 200000, 'disc1': 100000, 'res10': 100000}),
        (8, 0, {'content': 185714, 'disc0': 85714, 'disc1': 185714, 'pole1': 14286, 'res10': 85714}),
        (16, 0, {'content': 169546, 'disc0': 69546, 'disc1': 169546, 'pole1': 30454, 'res10': 69546}),
    ],
    ((1, 2), (2, 3)): [
        (0, 0, {'content': 200000, 'disc0': 100000, 'disc1': 200000, 'res10': 100000}),
    ],
    ((1, 2), (3, 1)): [
        (2, 0, {'freq': -300000, 'content': 100000, 'disc0': 50000, 'root10': 300000, 'top': 50000}),
        (4, 0, {'content': 158824, 'disc0': 58824, 'pole1': 41176, 'res10': 58824}),
        (8, 0, {'content': 200000, 'disc0': 34875, 'pole1': 67438, 'res10': 32562}),
        (16, 0, {'content': 200000, 'disc0': 100000, 'pole1': 100000}),
    ],
    ((1, 2), (3, 2)): [
        (0, 0, {'content': 200000, 'disc0': 100000, 'disc1': 100000, 'pole1': 100000}),
    ],
    ((1, 2), (4, 1)): [
        (2, 0, {'content': 142857, 'pole1': 57143}),
        (4, 0, {'content': 200000, 'disc0': 25000, 'pole1': 75000, 'res10': 25000}),
        (8, 0, {'content': 200000, 'disc0': 100000, 'pole1': 100000}),
        (16, 0, {'content': 200000, 'disc0': 100000, 'pole1': 100000}),
    ],
    ((1, 2), (5, 1)): [
        (0, 0, {'content': 162733, 'disc0': 24933, 'pole1': 75067}),
    ],
    ((1, 2), (6, 1)): [
        (0, 0, {'content': 200000, 'disc0': 100000, 'pole1': 100000}),
    ],
    ((1, 3),): [
        (2, 0, {'content': 144257, 'disc0': 18581}),
        (4, 0, {'content': 200000, 'disc0': 50000}),
        (8, 0, {'content': 200000, 'disc0': 75381}),
        (16, 0, {'content': 200000, 'disc0': 100000}),
    ],
    ((1, 3), (2, 1)): [
        (2, 0, {'content': 145725, 'disc0': 7754, 'res10': 84493}),
        (4, 0, {'content': 192384, 'disc0': 13928, 'pole1': 24048, 'res10': 48096}),
        (8, 0, {'content': 181521, 'disc0': 52167, 'pole1': 33688, 'res10': 80458}),
        (16, 0, {'content': 200000, 'disc0': 65281, 'pole1': 65281, 'res10': 34719}),
    ],
    ((1, 3), (2, 1), (3, 1)): [
        (0, 0, {'content': 200000, 'disc0': 50000, 'pole1': 50000, 'res10': 50000, 'pole2': 75000, 'res20': 25000}),
    ],
    ((1, 3), (2, 2)): [
        (2, 0, {'content': 175000, 'disc0': 25000, 'disc1': 100000}),
        (4, 0, {'content': 200000, 'disc0': 50000, 'disc1': 150000}),
        (16, 0, {'content': 200000, 'disc0': 50000, 'disc1': 150000, 'pole1': 50000, 'res10': 50000}),
    ],
    ((1, 3), (3, 1)): [
        (2, 0, {'content': 180000, 'pole1': 20000, 'res10': 80000}),
        (4, 0, {'content': 200000, 'disc0': 20000, 'pole1': 60000}),
        (8, 0, {'content': 200000, 'disc0': 50000, 'pole1': 75000, 'res10': 25000}),
        (16, 0, {'content': 200000, 'disc0': 88985, 'pole1': 96328}),
    ],
    ((1, 3), (4, 1)): [
        (0, 0, {'content': 196775, 'disc0': 16935, 'pole1': 66129}),
    ],
    ((1, 3), (5, 1)): [
        (0, 0, {'content': 200000, 'disc0': 100000, 'pole1': 100000}),
    ],
    ((1, 4),): [
        (2, 0, {'content': 144724, 'disc0': 24121}),
        (4, 0, {'content': 200000, 'disc0': 33333}),
        (8, 0, {'content': 200000, 'disc0': 50000}),
        (16, 0, {'content': 200000, 'disc0': 72464}),
    ],
    ((1, 4), (2, 1)): [
        (2, 0, {'freq': -82902, 'content': 121710, 'disc0': 10855, 'root03': 13161, 'res10': 43420, 'root10': 69741, 'top': 24016}),
        (4, 0, {'content': 161290, 'disc0': 32258, 'pole1': 38710}),
        (8, 0, {'content': 200000, 'disc0': 33333, 'pole1': 55556}),
        (16, 0, {'content': 200000, 'disc0': 50000, 'pole1': 50000, 'res10': 50000}),
    ],
    ((1, 4), (2, 2)): [
        (0, 0, {'content': 200000, 'disc0': 50000, 'disc1': 150000, 'pole1': 50000, 'res10': 50000}),
    ],
    ((1, 4), (3, 1)): [
        (2, 0, {'freq': -400000, 'content': 100000, 'root03': 100000, 'root10': 300000, 'top': 100000}),
        (4, 0, {'content': 184000, 'disc0': 28000, 'pole1': 60000}),
        (8, 0, {'content': 200000, 'disc0': 41162, 'pole1': 74495}),
        (16, 0, {'content': 200000, 'disc0': 60885, 'pole1': 86962}),
    ],
    ((1, 4), (4, 1)): [
        (0, 0, {'content': 200000, 'disc0': 61931, 'pole1': 90483}),
    ],
    ((1, 5),): [
        (2, 0, {'content': 144724, 'disc0': 16667}),
        (4, 0, {'content': 179832, 'disc0': 26611}),
        (8, 0, {'content': 200000, 'disc0': 38452}),
        (16, 0, {'content': 200000, 'disc0': 50000}),
    ],
    ((1, 5), (2, 1)): [
        (2, 0, {'freq': -200000, 'content': 133333, 'disc0': 16667, 'root10': 200000, 'top': 16667}),
        (4, 0, {'content': 190000, 'disc0': 30000, 'pole1': 50000}),
        (8, 0, {'content': 200000, 'disc0': 33333, 'pole1': 55556}),
        (16, 0, {'content': 200000, 'disc0': 48639, 'pole1': 72958}),
    ],
    ((1, 5), (3, 1)): [
        (0, 0, {'content': 200000, 'disc0': 50000, 'pole1': 83333}),
    ],
    ((1, 6),): [
        (2, 0, {'content': 143408, 'disc0': 14469}),
        (4, 0, {'content': 167320, 'disc0': 22440}),
        (8, 0, {'content': 196844, 'disc0': 32281}),
        (16, 0, {'content': 200000, 'disc0': 45227}),
    ],
    ((1, 6), (2, 1)): [
        (0, 0, {'content': 200000, 'disc0': 40180, 'pole1': 60270}),
    ],
    ((1, 7),): [
        (2, 0, {'content': 136431, 'disc0': 12144}),
        (4, 0, {'content': 150000, 'disc0': 16667}),
        (8, 0, {'content': 180703, 'disc0': 26901}),
        (16, 0, {'content': 200000, 'disc0': 37689}),
    ],
    ((1, 8),): [
        (0, 0, {'content': 200000, 'disc0': 33333}),
    ],
    ((2, 1),): [
        (2, 0, {'freq': -200000, 'all0': 55276, 'all1': 89447}),
        (4, 0, {'content': 153846, 'pole0': 30769}),
        (8, 0, {'content': 125267, 'pole0': 49822}),
        (16, 0, {'content': 136232, 'pole0': 72464}),
    ],
    ((2, 1), (3, 1)): [
        (2, 0, {'content': 170000, 'pole1': 20000, 'res10': 160000}),
        (4, 0, {'content': 183216, 'pole1': 33216, 'res10': 133568}),
        (8, 0, {'content': 170000, 'pole0': 20000, 'pole1': 60000}),
        (16, 0, {'content': 129972, 'pole0': 59945, 'pole1': 79972}),
    ],
    ((2, 1), (3, 2)): [
        (0, 0, {'content': 170000, 'pole0': 20000, 'disc1': 140000, 'pole1': 60000}),
    ],
    ((2, 1), (4, 1)): [
        (0, 0, {'content': 180935, 'pole1': 53956, 'res10': 92087}),
    ],
    ((2, 1), (5, 1)): [
        (0, 0, {'content': 191936, 'pole1': 70968, 'res10': 58064}),
    ],
    ((2, 1), (6, 1)): [
        (0, 0, {'content': 130812, 'pole0': 61624, 'pole1': 92325}),
    ],
    ((2, 2),): [
        (2, 0, {'content': 150000, 'disc0': 100000}),
        (4, 0, {'content': 200000, 'disc0': 200000}),
        (8, 0, {'content': 200000, 'disc0': 200000}),
        (16, 0, {'content': 140090, 'disc0': 160060, 'pole0': 39940}),
    ],
    ((2, 2), (3, 1)): [
        (2, 0, {'freq': -500000, 'content': 100000, 'root01': 200000, 'root10': 300000, 'top': 100000}),
        (4, 0, {'content': 178571, 'disc0': 157143, 'pole1': 42857, 'res10': 85714}),
        (8, 0, {'content': 200000, 'disc0': 200000, 'pole1': 50000, 'res10': 100000}),
        (16, 0, {'content': 170000, 'disc0': 180000, 'pole0': 20000, 'pole1': 60000}),
    ],
    ((2, 2), (4, 1)): [
        (0, 0, {'content': 182353, 'disc0': 188235, 'pole0': 11765, 'pole1': 70588}),
    ],
    ((2, 3),): [
        (2, 0, {'freq': -55268, 'content': 72366, 'disc0': 36183, 'top': 18092, 'all5': 55268}),
        (4, 0, {'content': 150000, 'disc0': 100000}),
        (16, 0, {'content': 200000, 'disc0': 200000}),
    ],
    ((2, 4),): [
    ],
    ((3, 1),): [
        (2, 0, {'freq': -300000, 'all0': 77638, 'all2': 67085}),
        (4, 0, {'content': 127828, 'pole0': 48115}),
        (8, 0, {'content': 121042, 'pole0': 71042}),
        (16, 0, {'content': 150000, 'pole0': 100000}),
    ],
    ((3, 1), (4, 1)): [
        (0, 0, {'content': 157483, 'pole0': 28345, 'pole1': 52230}),
    ],
    ((3, 1), (5, 1)): [
        (0, 0, {'content': 150000, 'pole0': 100000, 'pole1': 100000}),
    ],
    ((3, 2),): [
        (2, 0, {'content': 175000, 'disc0': 150000}),
        (4, 0, {'content': 200000, 'disc0': 200000}),
        (8, 0, {'content': 141948, 'disc0': 161299, 'pole0': 38701}),
        (16, 0, {'content': 150000, 'disc0': 100000, 'pole0': 100000}),
    ],
    ((4, 1),): [
        (2, 0, {'freq': -400000, 'all0': 84758, 'all3': 60967}),
        (4, 0, {'content': 108763, 'pole0': 60824}),
        (8, 0, {'content': 150000, 'pole0': 100000}),
        (16, 0, {'content': 150000, 'pole0': 100000}),
    ],
    ((4, 2),): [
        (0, 0, {'content': 150000, 'disc0': 100000, 'pole0': 100000}),
    ],
    ((5, 1),): [
        (2, 0, {'content': 114286, 'pole0': 57143}),
        (4, 0, {'pole0': 75000, 'content': 100000}),
        (8, 0, {'content': 150000, 'pole0': 100000}),
        (16, 0, {'content': 150000, 'pole0': 100000}),
    ],
    ((6, 1),): [
        (0, 0, {'pole0': 75248, 'content': 100000}),
    ],
    ((7, 1),): [
        (0, 0, {'content': 136364, 'pole0': 95455}),
    ],
    ((8, 1),): [
        (0, 0, {'content': 150000, 'pole0': 100000}),
    ],
}

# Key: rate denominator, weight band, profile. Each row holds the right
# endpoint in thousandths of a weight band, cap, base order, derivative
# cost, the indicated layer-derivative costs, global costs, tangent point.
SPECIAL = {
    (4, 9, ((1, 1), (2, 3))): [
        (1000, 30000, 69801, {'root00': 6936},
         {'content': 2441120000, 'disc1': 1594190000}, 33342155869715),
    ],
    (8, 9, ((1, 1), (2, 3))): [
        (1000, 34000, 81127, {'root00': 7949, 'root11': 7949},
         {'content': 4018920000, 'disc1': 1910060000}, 25455900265775),
    ],
    (8, 9, ((1, 3), (2, 2))): [
        (1000, 34000, 91153, {'root10': 22095},
         {'content': 5042370000, 'disc0': 1260590000, 'disc1': 3030540000}, 25455900265775),
    ],
    (8, 8, ((2, 3),)): [
        (1000, 34000, 89043, {'sep': 1324, 'root01': 11570},
         {'content': 4171220000, 'disc0': 1549810000}, 26747689057342),
    ],
    (8, 9, ((2, 3),)): [
        (500, 34000, 94637, {'sep': 5793, 'root01': 5369},
         {'content': 1485970000, 'disc0': 320080000}, 25769484462199),
        (1000, 34000, 78448, {'sep': 2723},
         {'content': 1611680000, 'disc0': 1074450000}, 25148373192867),
    ],
    (16, 10, ((2, 4),)): [
        (1000, 38000, 103918, {'sep': 10289, 'root01': 3096},
         {'content': 678120000}, 18584334113865),
    ],
}


def profile_sizes(total, minimum=1):
    yield ()
    for i in range(minimum, total + 1):
        for a in range(1, total // i + 1):
            for tail in profile_sizes(total - i * a, i + 1):
                yield ((i, a),) + tail


def jet(l, v, j):
    return max(0, l - j, (l + v - j + 1) // 2)


def phi(o, j):
    return max(0, o - j - 2, (o - j + 1) // 2)


def marks(profile, high):
    sizes = [a for i, a in profile]
    choices = [[(l, v) for l in range(a + 1) for v in range(min(l, a - l) + 1)]
               for a in sizes]
    degree = sum(i * a for i, a in profile)
    for values in product(*choices):
        l0 = sum(i*l for (i, a), (l, v) in zip(profile, values))
        v0 = sum(i*v for (i, a), (l, v) in zip(profile, values))
        ordinary = {}
        hits = {'freq': 1}
        for i, ((power, a), (l, v)) in enumerate(zip(profile, values)):
            ordinary[f'disc{i}'] = l * (l - 1) + v * v
            for j in range(i):
                ordinary[f'res{i}{j}'] = l * values[j][0] + v * values[j][1]
            for j in range(a):
                hits[f'root{i}{j}'] = jet(l, v, j)
        deriv = [jet(l0, v0, j) for j in range(degree)]
        for h in range(high + 1):
            ell, vert = l0 + h, v0 + h
            ordinary['content'] = h
            for o in range(min(high, ell + min(2, vert)) + 1):
                ordinary['top'] = top = max(h, phi(o, degree))
                for j in range(degree):
                    ordinary[f'all{j}'] = top
                    hits[f'all{j}'] = max(h + deriv[j], phi(o, j)) - top
                hits['sep'] = max(0, o - 1)
                for i, (l, v) in enumerate(values):
                    ordinary[f'pole{i}'] = l * max(0, o - 2 + (ell >= o - 1))
                yield o, ordinary, hits


def weighted(prices, costs):
    return sum(p * costs.get(k, 0) for k, p in prices.items())


def resources(d, D, t, profile, degree_cap):
    """Right sides of all charges at the vertices of the resource simplex."""
    E = D - 2 * (d - 1)
    degree = sum(i * a for i, a in profile)
    spare = E - degree * d
    require(spare >= 0, "permitted leading coefficient weight")
    for index in range(-1, len(profile)):
        costs = {'freq': t, 'top': spare, 'sep': D - d + 1,
                 'content': spare if index == -1 else 0}
        w = [0] * len(profile)
        if index >= 0:
            w[index] = F(spare, profile[index][0])
        for j in range(degree):
            costs[f'all{j}'] = E - j * d
        for i, (power, a) in enumerate(profile):
            costs[f'disc{i}'] = (a - 1) * (a * d + 2 * w[i])
            costs[f'pole{i}'] = a * D + degree_cap * w[i]
            for j in range(i):
                other = profile[j][1]
                costs[f'res{i}{j}'] = a * other * d + a * w[j] + other * w[i]
            for j in range(a):
                costs[f'root{i}{j}'] = (a - j) * d + w[i]
        yield costs


@cache
def upper_cost(profile, items):
    prices = dict(items)
    require(all(k == 'freq' or p >= 0 for k, p in items), "valid global prices")
    return max(o * 100000 - weighted(prices, fixed) - min(0, weighted(prices, hit))
               for o, fixed, hit in marks(profile, 12))


def special(q, b, profile, d, t, degree, stock):
    owed = b * d - 2
    rows = SPECIAL[q, b, profile]
    for right, H, a, hit_prices, global_prices, W0 in rows:
        require(min([a, H, *hit_prices.values(), *global_prices.values()]) >= 0,
                "nonnegative individual and global prices")
        require(all(k == 'sep' or k.startswith('root') for k in hit_prices),
                "individual penalty keys")
        require(all(k == 'content' or k.startswith('disc') for k in global_prices),
                "global penalty keys")
        def residual(o, fixed, hit):
            r = max(0, a - weighted(hit_prices, hit))
            return contact(r, H) - contact(r - o, H - 2) - weighted(global_prices, fixed)
        bias = max(residual(o, fixed, hit) for o, fixed, hit in marks(profile, b + 2))
        last = b * d - 3 + right * d // 1000
        require(owed <= last <= (b + 1) * d - 3, "special weight band")
        for D in (owed, last):
            for costs in resources(d, D, t, profile, b):
                W = a * t - weighted(hit_prices, costs)
                price = bias * N + weighted(global_prices, costs)
                require(W - D >= H * (d - 1), "nonnegative special rows")
                require(stock - 4 * degree**2 > F(2 * W, d) + H * degree,
                        "special mixed resultant")
                tangent = source(d, W, H, D, 2) - 8 * (W - W0)**2
                require(tangent > 8 * d * price, f"local cost at {(q, b, profile, D)}")
        owed = last + 1
    require(owed == (b + 1) * d - 2, "special weights fully covered")


def middle(q, d, t, degree, stock):
    r = 50000
    worst = None
    total, alt = 0, 0
    for b in range(2, CUTOFF[q]):
        lo, hi = b * d - 2, (b + 1) * d - 3

        def lower(w, h):
            base = contact(r, h) - contact(r, h - 2)
            step = contact(r, h - 2) - contact(r - 1, h - 2)
            return F(source(d, r * t, h, w, 2) - 8 * d * N * base, 8 * d * N * step)

        H = max(range(500, r + 1, 500), key=lambda h: lower((lo + hi) // 2, h))
        require(stock > 2 * ((r * t - 1) // d) + H * degree, "quadratic mixed resultant")
        for profile in profile_sizes(b - 2):
            total += 1
            if (q, b, profile) in SPECIAL:
                special(q, b, profile, d, t, degree, stock)
                alt += 1
                continue
            selection = [x for r0, j, x in PRICES[profile] if r0 in (0, q) and j in (0, b)]
            require(len(selection) == 1, "unique applicable price set")
            prices = selection[0]
            bias = upper_cost(profile, tuple(prices.items()))
            for D in (lo, hi):
                for costs in resources(d, D, t, profile, 10):
                    require(set(prices) <= set(costs), "known price keys")
                    upper = F(N * bias + weighted(prices, costs), N * 100000)
                    gap = lower(D, H) - upper
                    require(gap > 0, f"ordinary quadratic bound at {(q, b, profile, D)}")
                    worst = gap if worst is None else min(worst, gap)
    return total, alt, worst


def require(test, reason):
    if not test:
        raise AssertionError(reason)


def contact(r, h):
    """Local image dimension, independently summing the rank savings."""
    if r <= 0:
        return 0
    a = min(r // 2, h)
    savings = (a * (r - 1) * h - (r - 1 + 2 * h) * a * (a - 1) // 2
               + a * (a - 1) * (2 * a - 1) // 3)
    return (h + 1) * r * (r + 1) // 2 - savings


def primary(w, h, d):
    total = 0
    for i in range(h + 1):
        z = w - i * (d - 1)
        if z > 0:
            count = (z + d - 1) // d
            total += count * z - d * count * (count - 1) // 2
    return total


def smooth(w, h, d):
    """2d times the sum of the degree-row parabolas."""
    count = h + 1
    require(w >= h * (d - 1), "nonnegative rows")
    return (count * w * (w + d) - (d - 1) * (2 * w + d) * h * count // 2
            + (d - 1)**2 * h * count * (2 * h + 1) // 6)


def source(d, w, h, D, v):
    """8d times a lower bound on the source after subtracting multiples."""
    return 4 * (smooth(w, h, d) - smooth(w - D, h - v, d)) - (h - v + 1) * d * d


def nonlinear(q, v, d, t, P, degree, stock):
    lo = v * (d - 1) if v > 2 else CUTOFF[q] * d - 2
    least = None
    for r, h, a, b, c, hi in BOARDS[q][v]:
        require(h >= v and min(a, b, c) >= 0 and lo <= hi < P, "board range")
        require(v * (b + c)**2 <= (h - v + 1) * (2 * (b + c) + 1), "concavity")
        for o in range(degree + v + 1):
            charge = max((o + 1) // 2, o - v)
            m = max(0, a - b * max(0, o - 1) - c * charge)
            require(contact(m, h) - contact(m - o, h - v) <= r * r, "site charge")
        for D in (lo, hi):
            w = a * t - b * (D - d + 1) - c * (D - v * (d - 1))
            require(w - D >= h * (d - 1), "global weight range")
            require(stock - degree * degree - degree > v * ((w - 1) // d) + h * degree,
                    "surviving population exceeds mixed resultant degree")
            surplus = source(d, w, h, D, v) - 8 * d * N * r * r
            require(surplus > 0, "secondary quotient source")
            least = surplus if least is None else min(least, surplus)
        lo = hi + 1
    require(lo == P and least is not None, "all nonlinear weights covered")
    return least


def mean_floor(d, t, D, r, h):
    base = contact(r, h) - contact(r, h - 1)
    jump = contact(r, h - 1) - contact(r - 1, h - 1)
    require(jump > 0, "positive order increment")
    return F(source(d, r * t, h, D, 1) - 8 * d * N * base, 8 * d * N * jump)


def plane(d, D, b):
    return F((b - 1) * D + b * (D - d + 1) - b * (b - 1) * d, N)


def saved(d, t, D, a, j, count):
    """Lower bound on the fraction with o < j from one coefficient."""
    if j <= 1:
        return F(0)
    e = D - d + 1
    if a == 0:
        return max(F(0), 1 - F(e, N * (j - 1)))
    s = F(t, N)
    v = F(d, N) - s*s + F(t - d, N * count)
    offset = max(0, j - 1 - a)
    threshold = F(e - (a - 1 if offset else j - 1) * d, N)
    # Test a rational lower bound on the size of the complementary set.
    l, r = 0, 10000
    while l < r:
        m = (l + r + 1) // 2
        u = F(m, 10000)
        gap = (s + offset) * (1 - u) - threshold
        if gap > 0 and gap*gap > v * u * (1 - u):
            l = m
        else:
            r = m - 1
    return F(l, 10000)


def linear(q, d, t, P, degree, b, M, limit):
    r = 200000
    lo, hi = b * d - 1, min(P - 1, (b + 1) * d - 2)
    require(lo <= hi, "linear range")
    require(M > (r * t - 1) // d + b * r, "linear mixed resultant")

    def on_piece(x, y, depth):
        mid = (x+y) // 2
        h = max((r * i // 80 for i in range(1, 81)), key=lambda H: mean_floor(d, t, mid, r, H))
        ends = [(plane(d, D, b), mean_floor(d, t, D, r, h)) for D in (x, y)]
        costs = [max(K + j*(j+1) + 1 - 2*j*z for K, z in ends) for j in range(1, b+3)]
        base = min(costs)
        if base > limit:
            base = max(min(cost - 2 * saved(d, t, y, a, j, M - degree)
                           for j, cost in enumerate(costs, 1) if cost < limit + 2)
                       for a in range(b))
        if base > limit and x < y and depth < 12:
            return max(on_piece(x, mid, depth+1), on_piece(mid+1, y, depth+1))
        require(base <= limit, f"linear comparison {(q,b,x,y)}")
        return base, b

    return on_piece(lo, hi, 0)


def verify(q):
    s, r0, h0, divisor, first, scale = CONFIG[q]
    t, d = (N * s + 99999) // 100000, N // q - 1
    P = r0 * t
    degree = (P - 1) // (d - 1)
    stock = N // divisor
    gain = primary(P, h0, d) - N * contact(r0, h0)
    require(gain > 0 and h0 * stock + degree <= N, "primary and small factors")
    require(set(BOARDS[q]) == set(range(2, h0 + 1)), "every nonlinear degree checked")
    total, alt, gap = middle(q, d, t, degree, stock)
    tests = [nonlinear(q, v, d, t, P, degree, stock) for v in BOARDS[q]]
    M = N - (h0 - 1) * stock - degree
    require(M > degree, "evaluation injectivity")
    B = first - 1
    require(M > max(B + (2 * B - 2) * d, F(N - d, t - d)), "small linear groups")
    J = F(scale, 10000)
    worst = max(linear(q, d, t, P, degree, b, M, J) for b in range(first, degree + 1))
    dim = (int(N * (1 + J)) + degree) // 2
    nullity = M - dim
    require(nullity > 1, "cofactor kernel")
    m = (M - 1) // (nullity - 1)
    split = 2 * m + 5 + 12 * m * degree
    require(nullity + 1 > split and 6 * d * M * M < 2**157, "moving branch and characteristic")
    require(t > F(N, M) + F(M - 1, M - 2) * d, "stationary branch")
    rows = sum(map(len, BOARDS[q].values()))
    print(f"1/{q} safe through {N - t:,} errors. Primary surplus {gain:,}, "
          f"{rows} nonlinear intervals, least scaled surplus {min(tests):,}.")
    print(f"  {total} layer tests including {alt} special cases. Gap scaled by 1e6 >= {int(gap * 1000000)}.")
    print(f"  Linear degree {worst[1]} gives largest tested excess. "
          f"Rank <= {dim:,}, kernel >= {nullity:,}, degree <= {m:,}, split <= {split:,}.")


if __name__ == "__main__":
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    for rate in (2, 4, 8, 16):
        verify(rate)
