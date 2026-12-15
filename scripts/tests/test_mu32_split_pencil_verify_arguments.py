"""Mu32 split-pencil verifier argument validation.

The verifier's ArgumentParser and both mode subparsers were built
without allow_abbrev=False, so argparse silently accepted unambiguous
abbreviations of --help: ``--hel`` on the top-level parser and on the
``pencil``/``cycle`` subparsers printed help and exited 0 instead of
reporting a usage error. A truncated flag in a reproduction command
therefore looked like a successful verification run.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu32_split_pencil_verify.py"


class Mu32SplitPencilVerifyArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120,
                              cwd=PROBE.parent)

    def test_abbreviated_help_refused(self):
        for args in [("--h",), ("--hel",), ("pencil", "--hel"),
                     ("cycle", "--h"), ("pencil", "32", "8", "--hel")]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertEqual(result.stdout, '')
                self.assertIn("usage:", result.stderr)
                self.assertNotIn("Traceback", result.stderr)

    def test_exact_help_still_works(self):
        for args in [("--help",), ("-h",), ("pencil", "--help"),
                     ("cycle", "--help")]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("usage:", result.stdout)

    def test_valid_invocation_still_parses(self):
        # A missing candidate file is a usage error (exit 2 via
        # parser.error), which proves exact mode/argument spellings
        # still parse and reach the candidate reader.
        result = self.run_probe("pencil", "32", "8", "no-such-candidates.txt")
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertIn("no-such-candidates.txt", result.stderr)
        self.assertNotIn("unrecognized arguments", result.stderr)


if __name__ == "__main__":
    unittest.main()
