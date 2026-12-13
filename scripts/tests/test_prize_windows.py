"""Replay the KoalaBear closing budgets and native affine prices without Lean.

The source tables are in proximity-prize/proximity-prize at the two commits
pinned in check_prize_tiles. Solution and the imported *_Count theorems
choose the actual windows. MasterBridge6978 also gives other, unused bounds.
Band78*_Wide and NativeAffineShave6978 supply the helper inputs and fees.
These tests cover the endpoint arithmetic only.
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from check_prize_tiles import HEADS
from compare_prize import TRACKS, parse_claim

N = TRACKS["SubmissionLower"]
P = 2_130_706_433
# Submission, centibits, radius, list cap, rank fee.
PROFILES = (
    (777, "6979", "1843/5856", 74222142547080, 72292738613828),
    (778, "6978", "45/143", 74200296968640, 72254385898043),
)

# Inclusive overhead intervals and their claimed mark caps, including
# the final interval supplied by the bridge rather than the candidate.
WINDOWS = {
    777: (
        (1, 2342, 274798067926008693),
        (2343, 2346, 274800562983241736),
        (2347, 2349, 274800567244654602),
        (2350, 2368, 274800571506067468),
        (2369, 2446, 274800590682425365),
        (2447, 2599, 274800673779976252),
        (2600, 2753, 274800837844371593),
        (2754, 33929, 274801001908766934),
    ),
    778: (
        (1, 2350, 274798147300660833),
        (2351, 2428, 274800650880719608),
        (2429, 2580, 274800733978270495),
        (2581, 2733, 274800895911959403),
        (2734, 33911, 274801059976354744),
    ),
}

# The five helpers in Band78A1, A2, B and D. Equal widths share a fee.
AFFINE = {
    (777, 2343): (
        (70, 70, 72, 70, 74),
        {70: 2321115570651509, 72: 2455641142986400, 74: 2593956047799180},
    ),
    (777, 2347): ((70, 70, 72, 70, 72), {70: 2321617807387172, 72: 2456172488952217}),
    (777, 2350): ((66,) * 5, {66: 2066709373418087}),
    (777, 2369): ((66,) * 5, {66: 2078379643920159}),
    (778, 2351): ((66,) * 5, {66: 2074012758665855}),
}


class PrizeWindowTests(unittest.TestCase):
    def test_cover_and_anchor_reserves(self):
        for pr, score, radius, list_cap, rank_fee in PROFILES:
            with self.subTest(pr=pr, head=HEADS[pr]):
                agreements = parse_claim(score, radius, N, True)["agreements"]
                height = N + (N // 2 - 1) - 2 * agreements
                remaining = P**6 // 2**128 - list_cap - rank_fee
                next_start = 1
                for lo, hi, cap in WINDOWS[pr]:
                    self.assertEqual(lo, next_start)
                    self.assertLessEqual(lo, hi)
                    # The anchor reserve is largest at the lower endpoint.
                    reserve = P * ((height - lo) // 2) + height + N + 1
                    self.assertEqual(cap + reserve, remaining)
                    next_start = hi + 1
                self.assertEqual(next_start, height + 1)

    def test_native_affine_floors(self):
        checked = 0
        for pr, score, radius, _, _ in PROFILES:
            agreements = parse_claim(score, radius, N, True)["agreements"]
            for lo, hi, _ in WINDOWS[pr]:
                if (pr, lo) not in AFFINE:
                    continue
                widths, fees = AFFINE[pr, lo]
                self.assertEqual(len(widths), 5)
                self.assertEqual(set(widths), set(fees))
                degree = N // 2 - 1 + hi
                gap = agreements - degree
                self.assertGreater(gap, 0)
                for index, width in enumerate(widths):
                    with self.subTest(pr=pr, start=lo, helper=index):
                        side = (N - agreements) * degree * width + gap
                        price = P * width + 3 * (N - degree) * side**2 // gap**3
                        self.assertEqual(fees[width], price)
                        checked += 1
        self.assertEqual(checked, 25)


if __name__ == "__main__":
    unittest.main()
