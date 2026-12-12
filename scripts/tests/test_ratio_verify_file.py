"""Hit-file handling for the mu32 ratio verifier.

An empty (or HIT-free) file verified nothing yet printed
"exact solutions 0 / all symmetric: True" with exit 0; a missing
file, malformed HIT line, and bogus P/N trace-backed.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu32_modp_ratio_verify.py"


class RatioVerifyFile(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_empty_malformed_and_missing_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            empty = Path(directory) / "empty.txt"; empty.write_text("")
            nohit = Path(directory) / "nohit.txt"; nohit.write_text("hello\n")
            bad = Path(directory) / "bad.txt"; bad.write_text("HIT 1 2 3\n")
            short = Path(directory) / "short.txt"; short.write_text("HIT 0x1 0x2\n")
            for path in (empty, nohit, bad, short, Path(directory) / "absent.txt"):
                with self.subTest(path=path.name):
                    self.assert_refused("97", "16", "cycle", str(path))
            self.assert_refused("bogus", "16", "cycle", str(empty))
            self.assert_refused("97", "bogus", "cycle", str(empty))


if __name__ == "__main__":
    unittest.main()
