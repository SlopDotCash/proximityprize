"""Input validation for the saturated-quartet verifier.

An empty hits list printed nothing and exited 0, verifying no
candidate; malformed JSON or hit shapes tracebacked and extra
arguments were ignored.
"""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_mca_eighth/quartet_verify.py"


class QuartetVerifyInput(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_input_refused_before_verifying(self):
        with tempfile.TemporaryDirectory() as folder:
            def write(name, text):
                path = Path(folder) / name
                path.write_text(text)
                return str(path)
            cases = [
                write("empty.json", json.dumps({"n": 16, "D": 2, "hits": []})),
                write("bad.json", "not json"),
                write("shape.json", json.dumps({"n": 16})),
                write("hit.json", json.dumps(
                    {"n": 16, "D": 2, "hits": [{}]})),
                str(Path(folder) / "missing.json"),
            ]
            for path in cases:
                with self.subTest(path=path):
                    self.assert_refused(path)
            self.assert_refused(cases[0], "extra")
            self.assert_refused()


if __name__ == "__main__":
    unittest.main()
