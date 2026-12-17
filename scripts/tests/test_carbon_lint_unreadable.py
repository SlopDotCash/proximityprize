"""Unreadable-file handling for the carbon BGK lint probes.

All three entry points lint each path argument through the shared
``lint_lean_file``.  A missing path (including a typo'd flag such
as ``--bogus``), a directory, or a non-UTF-8 file died with a
traceback instead of being reported as a lint failure.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBES = [
    ROOT / "scripts/probes/probe_carbon_bgk_lint_and_bridge.py",
    ROOT / "scripts/probes/probe_carbon_bgk_core_orbit_period.py",
    ROOT / "scripts/probes/probe_carbon_bgk_sixth_moment.py",
]


class CarbonLintUnreadable(unittest.TestCase):
    def assert_lint_failure(self, probe, arg):
        result = subprocess.run(
            [sys.executable, str(probe), arg],
            capture_output=True, text=True, timeout=120,
            cwd=probe.parent,
        )
        self.assertNotEqual(result.returncode, 0,
                            f"{probe.name} {arg}")
        self.assertIn("[FAIL]", result.stdout, f"{probe.name} {arg}")
        self.assertNotIn("Traceback", result.stderr,
                         f"{probe.name} {arg}")

    def test_unreadable_paths_reported_as_lint_failures(self):
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "bad.lean"
            bad.write_bytes(b"\xff\xfe\x00")
            cases = [(PROBES[0], "/nonexistent-xyz.lean"),
                     (PROBES[1], "--bogus"),
                     (PROBES[2], str(bad)),
                     (PROBES[0], tmp)]
            for probe, arg in cases:
                with self.subTest(probe=probe.name, arg=arg):
                    self.assert_lint_failure(probe, arg)


if __name__ == "__main__":
    unittest.main()
