"""Boundary regressions for the companion challenge arithmetic."""

import math
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from compare_prize import TRACKS, compare, next_grid, parse_claim, score_holds


class PrizeComparisonTests(unittest.TestCase):
    def test_lower_profiles(self):
        for score, claim, n, agreements, next_agreements in [
            ("7011", "2417/7651", 2**18, 179332, 179322),
            ("7014", "432/1367", 2**18, 179302, 179293),
            ("7015", "439/1389", 2**18, 179293, 179283),
            ("7017", "49/155", 2**18, 179273, 179264),
            ("6450", "79136168/268435456", 2**21, 1478901, 1478821),
            ("6451", "79146418/268435456", 2**21, 1478821, 1478741),
            ("6452", "79156668/268435456", 2**21, 1478741, 1478661),
            ("6976", "1277/4059", 2**18, 179672, 179662),
            ("6979", "1843/5856", 2**18, 179643, 179633),
            ("6438", "79013116/268435456", 2**21, 1479863, 1479782),
            ("6415", "78777044/268435456", 2**21, 1481707, 1481627),
            ("6416", "78787314/268435456", 2**21, 1481627, 1481546),
        ]:
            result = parse_claim(score, claim, n, True)
            self.assertEqual(result["agreements"], agreements)
            self.assertEqual(result["next_agreements"], next_agreements)
            self.assertTrue(score_holds(n - next_agreements + 1, n, int(score) + 1, True))
            self.assertFalse(score_holds(n - next_agreements, n, int(score) + 1, True))

    def test_upper_profiles(self):
        for score, claim, n, expected in [
            ("11613", "122369", 2**18, 122362),
            ("10624", "917441", 2**21, 917378),
        ]:
            result = parse_claim(score, claim, n, False)
            self.assertEqual(result["next_max_unsafe_index"], expected)
            self.assertTrue(score_holds(expected, n, int(score) - 1, False))
            self.assertFalse(score_holds(expected + 1, n, int(score) - 1, False))

    def test_binary_johnson_method_limit(self):
        # PR 756 concerns pairwise Johnson, not all possible certificates.
        n = 2**21
        minimum = math.isqrt(n * (2**20 - 1)) + 1
        self.assertEqual(minimum, 1482910)
        boundary = parse_claim("6400", "78622925/268435456", n, True)
        self.assertGreaterEqual(boundary["agreements"], minimum)
        self.assertEqual(boundary["next_agreements"], 1482831)
        self.assertLess(boundary["next_agreements"], minimum)

    def test_exact_half(self):
        for lower in (True, False):
            self.assertEqual(next_grid(256, 12800, lower), 128)
        self.assertEqual(parse_claim("12799", "1/2", 256, True)["next_agreements"], 128)

    def test_open_admissible_interval(self):
        self.assertIsNone(parse_claim("12800", "1/2", 2**21, True)["next_agreements"])
        self.assertIsNone(parse_claim("1", "1", 2**21, False)["next_max_unsafe_index"])

    def test_distinct_proofs_of_the_same_claim(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)

            def git(*args):
                return subprocess.check_output(
                    ["git", "-C", tmp, "-c", "user.name=Test", "-c", "user.email=test@example.org",
                     "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", *args],
                    text=True,
                ).strip()

            def snapshot():
                git("add", ".")
                git("commit", "-qm", "fixture")
                return git("rev-parse", "HEAD")

            git("init", "-q")
            for track, n in TRACKS.items():
                folder = repo / "ProximityPrize" / track
                folder.mkdir(parents=True)
                (folder / "Solution.lean").write_text("-- baseline")
                (folder / "score.txt").write_text("12800")
                if track.endswith("Lower"):
                    (folder / "radius.txt").write_text("1/2")
                else:
                    (folder / "unsafe-index.txt").write_text(str(n // 2))
            base = snapshot()
            folder = repo / "ProximityPrize" / "SubmissionLower"
            heads = []
            for suffix in ("one", "two"):
                git("checkout", "-q", "--detach", base)
                (folder / "Solution.lean").write_text("import Helper")
                (folder / "Helper.lean").write_text("-- " + suffix)
                (repo / "note.md").write_text(suffix)
                heads.append(snapshot())
            rows = compare(repo, [base, *heads])["comparisons"]
            for row in rows:
                self.assertEqual(row["outside_tracks"], ["note.md"])
                self.assertEqual(row["unique_lean_blobs"], 1)
                self.assertEqual(row["claims"]["SubmissionLower"]["gain"], 0)
            left, right = (row["claims"]["SubmissionLower"] for row in rows)
            self.assertEqual(left["solution_blob"], right["solution_blob"])
            self.assertNotEqual(left["tree"], right["tree"])

    def test_reject_impossible_metadata(self):
        for score, claim, lower in [
            ("6417", "78787314/268435456", True),
            ("10623", "917441", False),
            ("0001", "1/2", True),
            ("1", "1/0", True),
            ("1", "0/1", True),
            ("12900", "1048577", False),
            ("1", "1/2\n1/2", True),
        ]:
            with self.assertRaises(ValueError):
                parse_claim(score, claim, 2**21, lower)


if __name__ == "__main__":
    unittest.main()
