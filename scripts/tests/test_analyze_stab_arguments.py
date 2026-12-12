"""Argument validation for the stabilizer-profile analyzer.

With no input files (or an empty one) it printed nothing and exited 0;
a non-power-of-two n silently produced a bogus census, and missing
files / malformed arguments tracebacked.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/cubic_benefit_char0/analyze_stab.py"


class AnalyzeStabArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        return result

    def test_bad_arguments_refused(self):
        with tempfile.TemporaryDirectory() as d:
            hit = Path(d) / "hit.txt"
            hit.write_text("HIT 1 1 1 1 2 4\n", encoding="utf-8")
            empty = Path(d) / "empty.txt"; empty.write_text("", encoding="utf-8")
            bad = Path(d) / "bad.txt"
            bad.write_text("HIT incomplete\n", encoding="utf-8")
            for args in [(), ("16",), ("16", "4"), ("x", "2", str(hit)),
                         ("12", "2", str(hit)), ("8", "-1", str(hit)),
                         ("8", "2", str(Path(d) / "missing.txt")),
                         ("8", "2", str(empty)),
                         ("8", "2", str(hit), str(hit)),
                         ("8", "2", str(bad))]:
                with self.subTest(args=args):
                    self.assert_refused(*args)

    def test_no_certified_classes_is_not_a_silent_pass(self):
        with tempfile.TemporaryDirectory() as d:
            quiet = Path(d) / "quiet.txt"
            quiet.write_text("# no hits here\n", encoding="utf-8")
            result = self.assert_refused("8", "2", str(quiet))
            self.assertIn("no certified", result.stderr)

    def test_valid_run_still_reports(self):
        with tempfile.TemporaryDirectory() as d:
            hit = Path(d) / "hit.txt"
            hit.write_text("HIT 1 1 1 1 2 4\n", encoding="utf-8")
            result = self.run_probe("8", "2", str(hit))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("1 classes", result.stdout)


if __name__ == "__main__":
    unittest.main()
