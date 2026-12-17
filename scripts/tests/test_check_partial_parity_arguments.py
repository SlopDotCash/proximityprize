"""Argument validation for the partial-fibre parity check.

No run files checked zero configurations and printed 'violations 0' with exit 0; an odd n tracebacked on an assert in the library."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/cubic_benefit_char0/check_partial_parity.py"


class CheckPartialParityArguments(unittest.TestCase):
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
            empty = Path(d) / "run.txt"; empty.write_text("", encoding="utf-8")
            for args in [("8", "2"), ("7", "2", str(empty)), ("8", "0", str(empty)),
                         ("8", "2", str(Path(d) / "missing.txt"))]:
                with self.subTest(args=args):
                    result = self.assert_refused(*args, cwd=d)
                    self.assertNotIn("violations 0", result.stdout)

    def test_invalid_hit_or_root_order(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "run.txt"
            path.write_text("HIT incomplete\n", encoding="utf-8")
            self.assert_refused("8", "2", str(path), cwd=d)
            self.assert_refused(str(1 << 28), "2", str(path), cwd=d)

    def test_empty_run_is_not_a_vacuous_pass(self):
        with tempfile.TemporaryDirectory() as d:
            empty = Path(d) / "run.txt"; empty.write_text("", encoding="utf-8")
            result = self.assert_refused("8", "2", str(empty), cwd=d)
            self.assertIn("no certified configurations", result.stderr)


if __name__ == "__main__":
    unittest.main()
