"""Argument spelling for the clean-room audit.

The parser accepted undocumented prefixes of its long options, so
``--man <path>`` silently audited a different manifest, ``--tim 5``
changed the Lean timeout, ``--dry`` selected dry-run mode, and
``--hel`` printed help, even though only ``--manifest``,
``--timeout``, ``--dry-run``, and ``--help`` are documented.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AUDIT = ROOT / "scripts/proximity_prize_cleanroom_audit.py"


class CleanroomAuditArguments(unittest.TestCase):
    def run_audit(self, *args):
        return subprocess.run(
            [sys.executable, str(AUDIT), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_long_options_refused(self):
        for args in [("--man", "example.json"), ("--tim", "5"),
                     ("--dry",), ("--hel",)]:
            with self.subTest(args=args):
                result = self.run_audit(*args)
                self.assertNotEqual(result.returncode, 0, result.stderr)
                self.assertIn("unrecognized arguments", result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)

    def test_help_still_works(self):
        result = self.run_audit("--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("--manifest", result.stdout)
        self.assertIn("--dry-run", result.stdout)


if __name__ == "__main__":
    unittest.main()
