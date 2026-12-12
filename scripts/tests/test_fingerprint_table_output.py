"""Output-path handling for the mu32 fingerprint table probe.

An unwritable OUTPUT trace-backed after the fingerprint computation,
and OUTPUT naming the probe itself would overwrite it.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu32_modp_fingerprint_table.py"
ARGS = ("167772161", "32")


class FingerprintTableOutput(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, str(PROBE), *args],
                                capture_output=True, text=True, timeout=120)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_unwritable_output_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            for out in (str(Path(directory) / "absent" / "x.txt"), directory, ""):
                with self.subTest(out=out):
                    self.assert_refused(*ARGS, out)

    def test_repeated_roots_rejected_even_with_optimization(self):
        # For this prime, the chosen nonresidue gives an element of order
        # two at N = 6. A repeated domain has zero off-diagonal differences.
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "table.txt"
            for flags in ([], ["-O"]):
                with self.subTest(flags=flags):
                    result = subprocess.run(
                        [sys.executable, *flags, str(PROBE), "1107296257", "6", str(out)],
                        capture_output=True, text=True, timeout=60)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("primitive", result.stderr)
                    self.assertFalse(out.exists())

    def test_linked_output_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            victim = Path(directory) / "victim"
            victim.write_text("preserve")
            out = Path(directory) / "table.txt"
            out.hardlink_to(victim)
            self.assert_refused(*ARGS, str(out))
            self.assertEqual(victim.read_text(), "preserve")

    def test_output_must_not_overwrite_probe(self):
        with tempfile.TemporaryDirectory() as directory:
            script = Path(directory) / PROBE.name
            script.write_bytes(PROBE.read_bytes())
            result = subprocess.run(
                [sys.executable, str(script), *ARGS, str(script)],
                capture_output=True, text=True, timeout=120)
            self.assertNotEqual(result.returncode, 0)
            self.assertNotIn("Traceback", result.stderr)
            self.assertEqual(script.read_bytes(), PROBE.read_bytes())


if __name__ == "__main__":
    unittest.main()
