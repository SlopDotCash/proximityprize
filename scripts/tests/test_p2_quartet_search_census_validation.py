"""p2 quartet search census-input validation.

The exhaustive negative the eighth-window result rests on is only as
complete as the two-full census it searches. An incomplete census
(stats.extended > 0), a census for another board, one enumerated only
above the needed third-fibre size, one without the pencil degree, a
class whose recorded (m, c) disagrees with its fibres, or a missing
shard used to be searched silently, producing a "0 planar hits" file
indistinguishable from the exhaustive negative.
"""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_mca_eighth/quartet_search.py"
COMMITTED = (ROOT / "scripts/probes/p2_mca_eighth"
             / "census_n16_t3_m3-4-5_p0of1.json")


def census(**overrides):
    # A real census entry is [fibres, m, c] inside the outer classes list,
    # as in the committed census files: [[[[0, 1, 2], ...], 3, 3]].
    data = {"n": 16, "tmin": 3, "maxdim": 13, "degrees": [3, 4, 5],
            "stats": {"extended": 0},
            "classes": [[[[0, 1, 2], [3, 4, 5], [6, 7, 8]], 3, 3]]}
    data.update(overrides)
    return data


class P2QuartetSearchCensusValidation(unittest.TestCase):
    def run_probe(self, files, args=("16", "3", "3", "2", "1")):
        # The probe writes quartets_n*_D*_*.json into its cwd on success; run
        # it in a scratch directory so tests never overwrite tracked results.
        with tempfile.TemporaryDirectory() as workdir:
            result = subprocess.run(
                [sys.executable, str(PROBE), *args, *files],
                capture_output=True, text=True, timeout=120, cwd=workdir)
            n, D, e1, e2, e3 = args
            out = Path(workdir) / f"quartets_n{n}_D{D}_{e1}{e2}{e3}.json"
            result.wrote_output = out.exists()
        return result

    def write(self, directory, name, data):
        path = Path(directory) / name
        path.write_text(json.dumps(data), encoding="utf-8")
        return str(path)

    def assert_refused(self, files, args=("16", "3", "3", "2", "1"),
                       needle=None):
        result = self.run_probe(files, args)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")
        self.assertNotIn("Traceback", result.stderr)
        if needle is not None:
            self.assertIn(needle, result.stderr)

    def test_incomplete_or_mismatched_census_refused(self):
        cases = [
            census(stats={"extended": 5}),
            census(n=32),
            census(tmin=6),
            census(degrees=[4, 5]),
            census(classes="not-a-list"),
        ]
        with tempfile.TemporaryDirectory() as directory:
            for index, data in enumerate(cases):
                with self.subTest(case=index):
                    self.assert_refused(
                        [self.write(directory, f"census_{index}.json", data)])

    def test_fibre_mismatch_refused_for_the_recorded_sizes(self):
        # Correctly nested entries whose fibres disagree with the recorded
        # (m, c), or overlap, must reach the recomputed-size comparison.
        cases = [
            census(classes=[[[[0, 1, 2], [3, 4, 5], [6, 7, 8, 9]], 3, 3]]),
            census(classes=[[[[0, 1, 2], [2, 4, 5], [6, 7, 8]], 3, 3]]),
        ]
        with tempfile.TemporaryDirectory() as directory:
            for index, data in enumerate(cases):
                with self.subTest(case=index):
                    self.assert_refused(
                        [self.write(directory, f"census_{index}.json", data)],
                        needle="do not match recorded")

    def test_malformed_but_parseable_census_refused_without_traceback(self):
        cases = [
            census(degrees=None),
            census(degrees=3),
            census(classes=[3]),
            census(classes=[[[0, 1, 2]]]),
            census(classes=[[[[0, 1, 2], [3, 4, 5], [6, 7, 8]], "3", 3]]),
            census(classes=[[[[0, 1, 2], [3, 4, 5], [6, 7, 8]], 3, None]]),
            census(classes=[[[[0, 1, 2], [3, 4, 5], [6, 7, 8]], True, 3]]),
        ]
        with tempfile.TemporaryDirectory() as directory:
            for index, data in enumerate(cases):
                with self.subTest(case=index):
                    self.assert_refused(
                        [self.write(directory, f"census_{index}.json", data)])

    def test_synthetic_valid_census_is_accepted(self):
        # Pins the fixture shape: a correctly nested synthetic census with
        # a complete (single) shard set searches instead of refusing.
        with tempfile.TemporaryDirectory() as directory:
            only = self.write(directory, "census_n16_t3_m3-4-5_p0of1.json",
                              census())
            result = self.run_probe([only])
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("1 census classes", result.stdout)
            self.assertTrue(result.wrote_output)

    def test_missing_shard_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            only = self.write(directory, "census_n16_t3_m3-4-5_p0of3.json",
                              census())
            self.assert_refused([only], needle="shards are incomplete")

    def test_malformed_json_refused_without_traceback(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "census.json"
            path.write_text("{not json", encoding="utf-8")
            self.assert_refused([str(path)])

    def test_committed_census_still_searches(self):
        result = self.run_probe([str(COMMITTED)])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("census classes", result.stdout)
        self.assertTrue(result.wrote_output)


if __name__ == "__main__":
    unittest.main()
