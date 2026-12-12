"""Input validation for the SOL-line verifier.

An empty file, a file with no SOL lines, or a non-positive max
printed nothing and exited 0; a SOL line with extra masks had them
silently ignored, mask bits at or above N were dropped, and size
or disjointness failures tracebacked as bare assertions.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_identities/verify_sol.py"


class VerifySolInput(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_field_and_disjointness_checks(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "census.txt"
            path.write_text("SOL f f0 f00\n")
            valid = subprocess.run([sys.executable, "-S", str(PROBE),
                                    "16", "4", "97", str(path)],
                                   capture_output=True, text=True, timeout=30)
            self.assertEqual(valid.returncode, 0, valid.stderr)
            self.assert_refused("16", "4", "49", str(path))
            self.assert_refused("12", "4", "97", str(path))
            path.write_text("SOL f f f\n")
            self.assert_refused("16", "4", "97", str(path))

    def test_bad_input_refused_before_verifying(self):
        with tempfile.TemporaryDirectory() as folder:
            def write(name, text):
                path = Path(folder) / name
                path.write_text(text)
                return str(path)
            good = write("good.txt", "SOL f f0 f00\n")
            cases = [
                ("16", "4", "97", write("empty.txt", "")),
                ("16", "4", "97", write("nosol.txt", "hello\n")),
                ("16", "4", "97", good, "0"),
                ("16", "4", "97", good, "-1"),
                ("16", "4", "97", write("extra.txt", "SOL f f0 f00 f000\n")),
                ("16", "4", "97", write("short.txt", "SOL f f0\n")),
                ("16", "4", "97", write("high.txt", "SOL 10000 f f0\n")),
                ("16", "4", "97", write("size.txt", "SOL 7 f f0\n")),
                ("16", "4", "97", write("overlap.txt", "SOL f f f0\n")),
                ("x", "4", "97", good),
                ("16", "4", "97", str(Path(folder) / "missing.txt")),
            ]
            for args in cases:
                with self.subTest(args=args):
                    self.assert_refused(*args)
            self.assert_refused(*cases[0], "1", "extra")


if __name__ == "__main__":
    unittest.main()
