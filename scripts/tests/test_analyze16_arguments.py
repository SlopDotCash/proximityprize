"""Argument validation for the order-16 accidental-class analyser.

No input files exited 0 with no output; a missing or malformed file tracebacked, possibly after earlier files had been read."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_norms/analyze16.py"


class Analyze16Arguments(unittest.TestCase):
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
            good = Path(d) / "rows.json"
            good.write_text('[{"acc_classes": []}]', encoding="utf-8")
            bad = Path(d) / "bad.json"; bad.write_text('{"acc_classes": []}', encoding="utf-8")
            nokey = Path(d) / "nokey.json"
            nokey.write_text('[{"acc_classes": [[[0],[1],[2]]]}]', encoding="utf-8")
            self.assert_refused(cwd=d)
            self.assert_refused(str(good), str(Path(d) / "missing.json"), cwd=d)
            self.assert_refused(str(bad), cwd=d)
            self.assert_refused(str(nokey), cwd=d)

    def test_bad_rows_do_not_traceback(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "bad.json"
            for text in ("{", "[]", "[{}]", '[{"case":"I","cls":[[0]]}]',
                         '[{"acc_classes":[[]],"p":17,"g":3,"d":2}]'):
                path.write_text(text, encoding="utf-8")
                self.assert_refused(str(path), cwd=d)

    def test_valid_rows_still_work(self):
        with tempfile.TemporaryDirectory() as d:
            good = Path(d) / "rows.json"
            good.write_text('[{"acc_classes": []}]', encoding="utf-8")
            result = self.run_probe(str(good), cwd=d)
            self.assertEqual(result.returncode, 0, result.stderr)


if __name__ == "__main__":
    unittest.main()
