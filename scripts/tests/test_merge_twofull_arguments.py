"""Argument and census-part validation for the two-full merger.

nproc <= 0 read no parts and printed an empty census (0 classes, MCA
maxima None) with exit 0 -- and overwrote twofull_summary_n{n}.json
with {} -- indistinguishable from a completed search that found
nothing.  Missing/malformed parts tracebacked, a configuration whose
fibre sizes did not match its claimed degree/third-fibre size was
counted at the claimed values, a part
duplicated under two shard names silently left one shard unread, and the
unsuffixed single-process part written by twofull_lattice6 could not
be merged at all.
"""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/cubic_benefit_char0/merge_twofull.py"
CONFIG = [[0, 1, 32, 33], [2, 3, 34, 35], [4, 5, 36]]


def part(entries=None):
    return {"stats": {"extended": 2}, "4": entries if entries is not None
            else [[3, CONFIG]]}


class MergeTwofullArguments(unittest.TestCase):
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

    def test_invalid_arguments_refused_and_summary_untouched(self):
        with tempfile.TemporaryDirectory() as d:
            summary = Path(d) / "twofull_summary_n64.json"
            summary.write_text('{"previous": true}', encoding="utf-8")
            for args in [("64", "3", "0"), ("64", "3", "-1"), ("63", "3", "1"),
                         ("64", "-1", "1"), ("64", "65", "1"), ("64", "3"),
                         ("64", "3", "1", "extra"), ("x", "3", "1"),
                         ("64", "3", "1")]:  # last: part file missing
                with self.subTest(args=args):
                    self.assert_refused(*args, cwd=d)
            self.assertEqual(summary.read_text(encoding="utf-8"),
                             '{"previous": true}')

    def test_summary_cannot_alias_input(self):
        with tempfile.TemporaryDirectory() as d:
            source = Path(d) / "twofull3_n64_t3.json"
            out = Path(d) / "twofull_summary_n64.json"
            text = json.dumps(part())
            source.write_text(text, encoding="utf-8")
            out.symlink_to(source)
            self.assert_refused("64", "3", "1", cwd=d)
            self.assertEqual(source.read_text(encoding="utf-8"), text)
            out.unlink()
            os.link(source, out)
            self.assert_refused("64", "3", "1", cwd=d)
            self.assertEqual(source.read_text(encoding="utf-8"), text)

    def test_malformed_parts_refused(self):
        bad_parts = [
            "{", "[]", '{"4":[],"4":[]}',
            json.dumps({"4": [[3, [[0, 1], [2, 3], [4, 5]]]]}),  # fibre sizes
            json.dumps({"4": [[3, [[0, 1, 32, 33], [2, 3, 34, 35],
                                   [4, 5, 64]]]]}),  # element out of range
            json.dumps({"4": [[True, CONFIG]]}),
            json.dumps({"x": [[3, CONFIG]]}),
            json.dumps({"4": "nope"}),
        ]
        with tempfile.TemporaryDirectory() as d:
            for bad in bad_parts:
                with self.subTest(bad=bad):
                    (Path(d) / "twofull3_n64_t3_p0of1.json").write_text(
                        bad, encoding="utf-8")
                    self.assert_refused("64", "3", "1", cwd=d)
            self.assertFalse((Path(d) / "twofull_summary_n64.json").exists())

    def test_duplicate_and_conflicting_parts_refused(self):
        with tempfile.TemporaryDirectory() as d:
            first = Path(d) / "twofull3_n64_t3_p0of2.json"
            second = Path(d) / "twofull3_n64_t3_p1of2.json"
            first.write_text(json.dumps(part()), encoding="utf-8")
            os.link(first, second)  # same part twice: shard 1 never read
            self.assert_refused("64", "3", "2", cwd=d)
            second.unlink()
            second.write_text(json.dumps(part([[4, CONFIG]])),
                              encoding="utf-8")  # same config, claimed |A3|=4
            self.assert_refused("64", "3", "2", cwd=d)

    def test_valid_and_unsuffixed_single_part_still_work(self):
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "twofull3_n64_t3.json").write_text(
                json.dumps(part()), encoding="utf-8")
            result = self.run_probe("64", "3", "1", cwd=d)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("1 classes", result.stdout)
            self.assertIn("m= 4", result.stdout)
            summary = json.loads(
                (Path(d) / "twofull_summary_n64.json").read_text())
            self.assertEqual(summary["4"]["best"], 3)


if __name__ == "__main__":
    unittest.main()
