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

    def test_labelled_output_from_cpp_search(self):
        # First row of the N=16, |T|=3, size=3 fingerprint search.
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "hits.txt"
            path.write_text(
                "HIT T=0000000000000103 A=0000000000002880 C=0000000000004240\n"
                "DONE N=16 |T|=3 size=3 T-orbits=21 hits=1\n")
            result = subprocess.run(
                [sys.executable, str(PROBE), "1020847100762898806271677231708359360513",
                 "16", "pencil", str(path)], text=True, capture_output=True, timeout=60)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("fingerprint hits 1, exact pencil solutions 1", result.stdout)

    def test_masks_and_footer_must_agree(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "bad.txt"
            for line in ("HIT T=1 C=2 A=4", "HIT T=1 A=2 C=1",
                         "HIT T=0 A=2 C=4", "HIT T=1 A=2 C=c",
                         "HIT T=1 A=2 C=4\nDONE N=16 |T|=1 size=1 T-orbits=1 hits=2"):
                with self.subTest(line=line):
                    path.write_text(line)
                    self.assert_refused("97", "16", "cycle", str(path))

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
