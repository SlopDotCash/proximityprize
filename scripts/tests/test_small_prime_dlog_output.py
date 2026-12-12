"""Output-path handling for the small-prime dlog table probe.

An unwritable FILE trace-backed after the table computation, bogus
P/N trace-backed, and FILE naming the probe itself would overwrite it.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_small_prime_dlog_table.py"


class SmallPrimeDlogOutput(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120)

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_unwritable_and_bogus_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            for args in [("97", "16", str(Path(directory) / "absent" / "x.txt")),
                         ("97", "16", directory),
                         ("97", "16", ""),
                         ("bogus", "16", str(Path(directory) / "x.txt")),
                         ("97", "bogus", str(Path(directory) / "x.txt"))]:
                with self.subTest(args=args):
                    self.assert_refused(*args)

    def test_output_must_not_overwrite_probe(self):
        # Run a copy so the old code cannot destroy the real probe.
        with tempfile.TemporaryDirectory() as directory:
            script = Path(directory) / PROBE.name
            script.write_bytes(PROBE.read_bytes())
            result = subprocess.run(
                [sys.executable, str(script), "97", "16", str(script)],
                capture_output=True, text=True, timeout=120)
            self.assertNotEqual(result.returncode, 0)
            self.assertNotIn("Traceback", result.stderr)
            self.assertEqual(script.read_bytes(), PROBE.read_bytes())

    def test_linked_outputs_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            victim = Path(directory) / "victim"
            victim.write_text("preserve")
            hard = Path(directory) / "hard"
            hard.hardlink_to(victim)
            broken = Path(directory) / "broken"
            broken.symlink_to(Path(directory) / "missing" / "output")
            for path in (hard, broken):
                self.assert_refused("97", "16", str(path))
            self.assertEqual(victim.read_text(), "preserve")

    def test_valid_table_still_written(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "table.txt"
            result = self.run_probe("97", "16", str(out))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(out.read_text().startswith("16 96\n"))


if __name__ == "__main__":
    unittest.main()
