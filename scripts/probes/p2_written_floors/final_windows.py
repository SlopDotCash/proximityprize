#!/usr/bin/env python3
"""The three windows certified in SecondPrimeWrittenFloors.lean, checked with the exact mirror.

`check_window` / `check_window_anchored` assert every hypothesis of
`SecondPrimeConditionedPipeline.pipeline_badCount_le` /
`SecondPrimeAnchoredPipeline.anchored_pipeline_badCount_le` and print the largest label count of
every conditioning level.  Pass `--next` to re-run the two headline windows one error later with
the least shapes there: the script then reports which hypothesis fails (COMPUTED negative
control).
"""
import sys

from mirror import check_window, check_window_anchored

A = [(24, 20), (12, 10), (6, 5), (1, 1)]
B = [(32, 28), (16, 14), (8, 7), (4, 3), (1, 1)]

HALF = dict(rate=2, e=309_975_000, H=309_975_000 // 256 + 1, pmax=6,
            prims=[(24, 34, 321229, 0), (24, 33, 294351, 1), (24, 32, 272640, 1),
                   (24, 31, 255963, 1), (24, 30, 244189, 1), (24, 29, 237185, 1),
                   (24, 28, 234818, 1)],
            comps=[(46, 65, 1180, 0), (48, 66, 1113, 2), (48, 64, 1063, 2), (48, 62, 1030, 2),
                   (44, 58, 1000, 1), (44, 57, 968, 1), (44, 56, 941, 1)],
            Ls=[20920005, 19463895, 17482976, 15901636, 14192962, 13547617, 13176156],
            levels=[B, B, B, B, A, A, A])

# Rate 1/4 through 529,979,155 errors (quarter_safety); head threshold H = e // 48 + 1.
QUARTER = dict(rate=4, e=529_979_155, H=529_979_155 // 48 + 1, pmax=6,
               prims=[(19, 38, 203434, 0), (19, 37, 188013, 1), (19, 36, 174131, 1),
                      (19, 35, 161748, 1), (19, 34, 150824, 1), (19, 33, 141318, 1),
                      (19, 32, 133190, 1)],
               comps=[(38, 76, 1062, 0), (38, 74, 1009, 2), (38, 72, 962, 2), (38, 70, 920, 2),
                      (39, 71, 883, 2), (40, 71, 852, 2), (40, 68, 827, 2)],
               Ls=[15501340, 13950295, 12572064, 11354560, 11041233, 11041233, 11041233],
               levels=[[(33, 24), (32, 23), (16, 11), (8, 6), (4, 3), (2, 2), (1, 1)],
                       [(32, 23), (31, 22), (15, 11), (7, 5), (3, 2), (1, 1)],
                       [(31, 22), (30, 21), (15, 11), (7, 5), (3, 2), (1, 1)],
                       [(30, 21), (18, 13), (10, 7), (6, 4), (3, 2), (1, 1)],
                       [(30, 21), (29, 21), (14, 10), (7, 5), (3, 2), (1, 1)],
                       [(29, 21), (17, 12), (10, 7), (6, 4), (3, 2), (1, 1)],
                       [(29, 21), (28, 20), (14, 10), (7, 5), (3, 2), (1, 1)]])

# Rate 1/2 through 310,289,901 errors with anchors (half_anchored_safety); H = e // 256 + 1.
HALF_ANCHORED = dict(rate=2, e=310_289_901, H=310_289_901 // 256 + 1, pmax=6,
                     prims=[(26, 36, 1026607, 0), (27, 36, 202777, 1), (27, 35, 189086, 1),
                            (27, 34, 178163, 1), (27, 33, 169939, 1), (27, 32, 164344, 1),
                            (27, 31, 161310, 1)],
                     comps=[(41, 58, 1456, 0), (51, 70, 1287, 2), (51, 68, 1232, 2),
                            (53, 69, 1193, 2), (49, 65, 1167, 1), (49, 64, 1131, 1),
                            (46, 59, 1100, 1)],
                     Ls=[59595622, 14240722, 12900968, 12333809, 11084546, 10554208, 9551390],
                     levels=[[(38, 32), (19, 16), (9, 8), (4, 4), (2, 2), (1, 1)],
                             [(36, 31), (18, 15), (9, 8), (4, 4), (2, 2), (1, 1)],
                             [(35, 30), (17, 15), (8, 7), (4, 4), (2, 2), (1, 1)],
                             [(35, 30), (17, 15), (8, 7), (4, 4), (2, 2), (1, 1)],
                             [(34, 29), (17, 15), (8, 7), (4, 4), (2, 2), (1, 1)],
                             [(34, 29), (17, 15), (8, 7), (4, 4), (2, 2), (1, 1)],
                             [(33, 28), (16, 14), (8, 7), (4, 4), (2, 2), (1, 1)]])


def next_error(w, prims, comps, hdiv):
    """The window one error later: same orders, least admissible scalar degrees, recomputed L."""
    from frontier_search import window_params, min_s
    e = w['e'] + 1
    n, d, t, H, c, J, caps = window_params(w['rate'], e, hdiv, w['pmax'])
    out_p, out_c, out_L = [], [], []
    for p, (k1, k2) in enumerate(zip(prims, comps)):
        s1 = min_s(k1[0], k1[1], k1[3], p, n, d, t, c, 1 << 26) or k1[2]
        s2 = min_s(k2[0], k2[1], k2[3], p, n, d, t, c, 1 << 20) or k2[2]
        out_p.append((k1[0], k1[1], s1, k1[3]))
        out_c.append((k2[0], k2[1], s2, k2[3]))
        out_L.append(max(H, k1[1] * s2 + k2[1] * s1))
    return dict(w, e=e, H=e // hdiv + 1, prims=out_p, comps=out_c, Ls=out_L)


if __name__ == '__main__':
    if sys.argv[1:] not in ([], ['--next']):
        sys.exit('usage: final_windows.py [--next]')
    if len(sys.argv) > 1 and sys.argv[1] == '--next':
        for w, hdiv, chk in ((QUARTER, 48, check_window),
                             (HALF_ANCHORED, 256, check_window_anchored)):
            nw = next_error(w, w['prims'], w['comps'], hdiv)
            print(f"1/{nw['rate']} at e={nw['e']:,}: prims {nw['prims']}, comps {nw['comps']}")
            try:
                chk(nw['rate'], nw['e'], nw['H'], nw['pmax'], nw['prims'], nw['comps'], nw['Ls'],
                    nw['levels'])
                print('  passes (unexpected)')
            except AssertionError as err:
                print('  fails:', err)
        sys.exit(0)
    for w in (HALF, QUARTER):
        overall, caps, J, c, char = check_window(w['rate'], w['e'], w['H'], w['pmax'], w['prims'],
                                                 w['comps'], w['Ls'], w['levels'])
        print('  headCap =', caps)
    w = HALF_ANCHORED
    overall, caps, J, c, char = check_window_anchored(w['rate'], w['e'], w['H'], w['pmax'],
                                                      w['prims'], w['comps'], w['Ls'], w['levels'])
    print('  headCap =', caps)
