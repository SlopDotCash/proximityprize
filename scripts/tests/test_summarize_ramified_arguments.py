"""Argument validation for the ramified census summariser.

nproc <= 0 read no parts and printed an empty census ('no ramified configuration') with exit 0, indistinguishable from a completed search."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/cubic_benefit_char0/summarize_ramified.py"


class SummarizeRamifiedArguments(unittest.TestCase):
    def run_probe(self, *args, cwd=None):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120,
                              cwd=cwd or PROBE.parent)

    def assert_refused(self, *args, cwd=None):
        result = self.run_probe(*args, cwd=cwd)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result


    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as d:
            for args in [("64", "3", "0"), ("64", "3", "-2"), ("63", "3", "1"),
                         ("64", "-1", "1"), ("64", "3", "1"), ("64", "3")]:
                with self.subTest(args=args):
                    result = self.assert_refused(*args, cwd=d)
                    self.assertNotIn("no ramified configuration", result.stdout)

    def test_unsuffixed_single_part_and_bad_data(self):
        with tempfile.TemporaryDirectory() as d:
            part = Path(d) / "ramified_n64_t3.json"
            for bad in ("{", "{}", '{"stats": {"leaves": true, "tern": 0, "extended": 0}}'):
                part.write_text(bad, encoding="utf-8")
                self.assert_refused("64", "3", "1", cwd=d)
            part.write_text('{"stats": {"leaves": 2, "tern": 1, "extended": 0}}')
            result = self.run_probe("64", "3", "1", cwd=d)
            self.assertEqual(result.returncode, 0, result.stderr)

    def test_valid_summary_still_works(self):
        with tempfile.TemporaryDirectory() as d:
            part = Path(d) / "ramified_n64_t3_p0of1.json"
            part.write_text('{"stats": {"leaves": 2, "tern": 1, "extended": 0},'
                            ' "4": [[3, [0, 1]]]}', encoding="utf-8")
            result = self.run_probe("64", "3", "1", cwd=d)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("parts 1", result.stdout)
            self.assertIn("m=4", result.stdout)


if __name__ == "__main__":
    unittest.main()
