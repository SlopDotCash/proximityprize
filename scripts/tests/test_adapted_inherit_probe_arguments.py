"""Refuse abbreviated/unknown arguments to the adapted and inherit probes."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBES = [
    ROOT / "docs/kb/mixed-tower-probes/adapted_probe.py",
    ROOT / "docs/kb/mixed-tower-probes/inherit_probe.py",
]


class TestAdaptedInheritProbeArguments(unittest.TestCase):
    def run_probe(self, probe, *args):
        return subprocess.run(
            [sys.executable, str(probe), *args],
            capture_output=True, text=True, timeout=60, cwd=probe.parent,
        )

    def test_unknown_and_abbreviated_arguments_refused(self):
        for probe in PROBES:
            for args in [("--bogus",), ("extra",), ("--bogus", "extra"),
                         ("--h",), ("--he",), ("--hel",)]:
                with self.subTest(probe=probe.name, args=args):
                    result = self.run_probe(probe, *args)
                    self.assertEqual(result.returncode, 2)
                    self.assertEqual(result.stdout, "")
                    self.assertIn("usage:", result.stderr)

    def test_help(self):
        for probe in PROBES:
            for args in [("--help",), ("-h",)]:
                with self.subTest(probe=probe.name, args=args):
                    result = self.run_probe(probe, *args)
                    self.assertEqual(result.returncode, 0)
                    self.assertIn("usage:", result.stdout)


if __name__ == "__main__":
    unittest.main()
