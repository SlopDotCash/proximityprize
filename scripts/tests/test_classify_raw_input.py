"""Input validation for the transfer-identities census classifier.

An empty census printed "classes=0: {}" and exited 0; mask bits at
or above N were silently dropped, fibre sizes were never checked
against d, and malformed lines tracebacked.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_identities/classify_raw.py"


class ClassifyRawInput(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_field_and_disjointness_checks(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "census.txt"
            path.write_text("f f0 f00\n")
            valid = subprocess.run([sys.executable, "-S", str(PROBE),
                                    "16", "4", "97", str(path)],
                                   capture_output=True, text=True, timeout=30)
            self.assertEqual(valid.returncode, 0, valid.stderr)
            self.assert_refused("16", "4", "49", str(path))
            self.assert_refused("12", "4", "97", str(path))
            path.write_text("f f f\n")
            self.assert_refused("16", "4", "97", str(path))

    def test_bad_input_refused_before_classifying(self):
        with tempfile.TemporaryDirectory() as folder:
            def write(name, text):
                path = Path(folder) / name
                path.write_text(text)
                return str(path)
            cases = [
                ("16", "4", "97", write("empty.txt", "")),
                ("16", "4", "97", write("high.txt", "10000 f f0\n")),
                ("16", "4", "97", write("size.txt", "7 f f0\n")),
                ("16", "4", "97", write("two.txt", "f f0\n")),
                ("16", "4", "97", write("bad.txt", "zz f f0\n")),
                ("16", "4", "97", write("overlap.txt", "f f f0\n")),
                ("x", "4", "97", write("ok.txt", "f f0 f00\n")),
                ("16", "4", "97", str(Path(folder) / "missing.txt")),
            ]
            for args in cases:
                with self.subTest(args=args):
                    self.assert_refused(*args)
            self.assert_refused(*cases[0], "extra")


if __name__ == "__main__":
    unittest.main()
