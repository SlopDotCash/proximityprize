"""Argument validation for the W7 fingerprint-lemma emitter.

Accepted forms: no arguments, --json PATH, --emit-lean PATH.  An
unknown mode such as --jso fell through to the default report and
printed ALL_CHECKS_PASS with exit 0, writing no file; --json without
a path crashed with IndexError after computing the fingerprints.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_w7_emit_fingerprint_lemmas.py"


class W7FingerprintArguments(unittest.TestCase):
    def test_unknown_or_incomplete_mode_refused(self):
        for args in [("--jso",), ("--json",), ("--emit-lean",),
                     ("--json", "out.json", "extra")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertNotEqual(result.returncode, 0, f"args={args}")
                self.assertNotIn("ALL_CHECKS_PASS", result.stdout)
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
