"""The weighted-locator certificate must not silently skip its frontier check.

The pair-union-moment workflow runs this probe plain and with ``--frontier``.
An unrecognized argument (for example a typo such as ``--frontire``) used to be
ignored, so the frontier ceiling check never ran and the probe still exited 0.
"""
import subprocess
import sys
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_weighted_locator_certificate.py"


def run_probe(*args):
    return subprocess.run(
        [sys.executable, str(PROBE), *args],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )


class WeightedLocatorCertificateArgsTest(unittest.TestCase):
    def test_unknown_arguments_are_rejected(self):
        for args in (("--frontire",), ("--frontier", "extra"), ("extra",)):
            with self.subTest(args=args):
                completed = run_probe(*args)
                self.assertNotEqual(completed.returncode, 0)
                self.assertNotIn("PASS", completed.stdout)

    def test_plain_and_frontier_runs_still_pass(self):
        plain = run_probe()
        self.assertEqual(plain.returncode, 0, plain.stderr)
        self.assertEqual(plain.stdout.count("PASS"), 2)
        self.assertNotIn("radius ceiling", plain.stdout)

        frontier = run_probe("--frontier")
        self.assertEqual(frontier.returncode, 0, frontier.stderr)
        self.assertIn("radius ceiling of the argument: 223591047", frontier.stdout)


if __name__ == "__main__":
    unittest.main()
