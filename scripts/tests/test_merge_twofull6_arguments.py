"""Argument and census-part validation for the lattice6 two-full merger.

nproc <= 0 read no parts and printed an empty census (extended leaves
0, MCA maxima None) with exit 0.  A part whose stats lacked raw_by_m
printed the same empty census even though it contained classes, a
duplicated part double-counted the raw counts and extended leaves, a
configuration whose fibre sizes did not match its claimed degree was
reported at the claimed values, raw counts below tmin were printed
under a "|A3| >= tmin" header, and the unsuffixed single-process part
written by twofull_lattice6 could not be merged at all.
"""
import copy
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/cubic_benefit_char0/merge_twofull6.py"
CONFIG = [[0, 1, 32, 33], [2, 3, 34, 35], [4, 5, 36]]
VALID = {"stats": {"nodes": 1, "leaves": 1, "extended": 2, "maxd": 1,
                   "tern": 0, "raw_by_m": {"4": {"3": 2}}},
         "4": [[3, CONFIG]]}


class MergeTwofull6Arguments(unittest.TestCase):
    def run_probe(self, *args, cwd):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120,
                              cwd=cwd)

    def assert_refused(self, *args, cwd):
        result = self.run_probe(*args, cwd=cwd)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        self.assertNotIn("two-full census", result.stdout)
        return result

    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as d:
            for args in [("64", "3", "0"), ("64", "3", "-1"), ("63", "3", "1"),
                         ("64", "-1", "1"), ("64", "65", "1"), ("64", "3"),
                         ("64", "3", "1", "extra"), ("x", "3", "1"),
                         ("64", "3", "1")]:  # last: part file missing
                with self.subTest(args=args):
                    self.assert_refused(*args, cwd=d)

    def test_malformed_parts_refused(self):
        variants = []
        no_raw = copy.deepcopy(VALID); del no_raw["stats"]["raw_by_m"]
        variants.append(no_raw)  # classes present, census printed empty
        no_stats = copy.deepcopy(VALID); del no_stats["stats"]
        variants.append(no_stats)
        neg_ext = copy.deepcopy(VALID); neg_ext["stats"]["extended"] = -1
        variants.append(neg_ext)
        below = copy.deepcopy(VALID)
        below["stats"]["raw_by_m"] = {"4": {"2": 5, "3": 2}}
        variants.append(below)  # counts below tmin under a >= tmin header
        zero_count = copy.deepcopy(VALID)
        zero_count["stats"]["raw_by_m"] = {"4": {"3": 0}}
        variants.append(zero_count)
        bad_fibres = copy.deepcopy(VALID)
        bad_fibres["4"] = [[3, [[0, 1], [2, 3], [4, 5]]]]
        variants.append(bad_fibres)
        no_extremal = copy.deepcopy(VALID); no_extremal["4"] = []
        variants.append(no_extremal)  # raw best with no extremal class
        raw_only_degree = copy.deepcopy(VALID)
        raw_only_degree["stats"]["raw_by_m"]["6"] = {"3": 1}
        variants.append(raw_only_degree)
        with tempfile.TemporaryDirectory() as d:
            for bad in ["{", "[]", '{"stats":{},"stats":{"extended":1,"raw_by_m":{}}}'] + [json.dumps(v) for v in variants]:
                with self.subTest(bad=bad[:60]):
                    (Path(d) / "twofull3_n64_t3_p0of1.json").write_text(
                        bad, encoding="utf-8")
                    self.assert_refused("64", "3", "1", cwd=d)

    def test_duplicate_part_refused(self):
        with tempfile.TemporaryDirectory() as d:
            first = Path(d) / "twofull3_n64_t3_p0of2.json"
            first.write_text(json.dumps(VALID), encoding="utf-8")
            os.link(first, Path(d) / "twofull3_n64_t3_p1of2.json")
            self.assert_refused("64", "3", "2", cwd=d)

    def test_valid_and_unsuffixed_single_part_still_work(self):
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "twofull3_n64_t3.json").write_text(
                json.dumps(VALID), encoding="utf-8")
            result = self.run_probe("64", "3", "1", cwd=d)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("extended leaves 2", result.stdout)
            self.assertIn("raw counts by |A3| {3: 2}", result.stdout)
            self.assertIn("extremal classes 1", result.stdout)


if __name__ == "__main__":
    unittest.main()
