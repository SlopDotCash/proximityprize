"""Refuse unknown arguments to the transfer_norms verify_lemmas probe."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_norms/verify_lemmas.py"


class VerifyLemmasArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        self.assertIn("usage:", result.stderr, f"args={args}")

    def test_unknown_arguments_refused(self):
        for args in [("--bogus",), ("extra",), ("--bogus", "extra")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_abbreviated_flags_are_not_help(self):
        for flag in ("--h", "--he", "--hel"):
            with self.subTest(flag=flag):
                self.assert_refused(flag)

    def test_help_still_works(self):
        # --help is answered by the guard before the common/invariants
        # imports and the char0_pencils16.json read, so it stays fast
        # and side-effect free while proving the guard is wired up.
        result = self.run_probe("--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("usage:", result.stdout)
        self.assertIn("Exact checks of Lemmas 1-3", result.stdout)


if __name__ == "__main__":
    unittest.main()
