"""Argument validation for the best-r-by-full-fibres table.

An empty or hit-less run file silently produced no table row (exit 0),
extra arguments and duplicate degrees were silently accepted, a
non-power-of-two n produced a bogus table, and missing files or
malformed degrees tracebacked.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/cubic_benefit_char0/byfull.py"


class ByfullArguments(unittest.TestCase):
    def run_probe(self, cwd, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=cwd)

    def assert_refused(self, cwd, *args):
        result = self.run_probe(cwd, *args)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        return result

    def make_runs(self, folder):
        runs = Path(folder) / "runs"; runs.mkdir()
        (runs / "pref2.txt").write_text("HIT 1 1 1 1 2 4\n", encoding="utf-8")
        (runs / "pref3.txt").write_text("", encoding="utf-8")
        (runs / "pref4.txt").write_text("# no hits here\n", encoding="utf-8")
        (runs / "pref5.txt").write_text("HIT incomplete\n", encoding="utf-8")

    def test_bad_arguments_refused(self):
        with tempfile.TemporaryDirectory() as d:
            self.make_runs(d)
            for args in [(), ("8",), ("8", "pref"), ("8", "pref", "2", "extra"),
                         ("x", "pref", "2"), ("12", "pref", "2"),
                         ("8", "pref", ""), ("8", "pref", "2,"),
                         ("8", "pref", "2,2"), ("8", "pref", "-1"),
                         ("8", "pref", "9"), ("8", "pref", "3"),
                         ("8", "pref", "5")]:
                with self.subTest(args=args):
                    self.assert_refused(d, *args)

    def test_hitless_run_is_not_a_silent_omission(self):
        with tempfile.TemporaryDirectory() as d:
            self.make_runs(d)
            result = self.assert_refused(d, "8", "pref", "4")
            self.assertIn("no certified", result.stderr)
            # A good degree must not print a partial table either.
            self.assert_refused(d, "8", "pref", "2,4")

    def test_valid_run_still_reports(self):
        with tempfile.TemporaryDirectory() as d:
            self.make_runs(d)
            result = self.run_probe(d, "8", "pref", "2")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("best r by number of full fibres", result.stdout)



class ByfullPrefSeparatorTests(unittest.TestCase):
    def test_pref_path_separator_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "runs").mkdir()
            Path(tmp, "outside0.txt").write_text("not a certified run", encoding="utf-8")
            script = Path(__file__).resolve().parents[2] / "scripts/probes/cubic_benefit_char0/byfull.py"
            result = subprocess.run(
                [sys.executable, str(script), "2", "../outside", "0"],
                capture_output=True, text=True, cwd=tmp, timeout=60,
            )
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("usage:", result.stderr)


if __name__ == "__main__":
    unittest.main()
