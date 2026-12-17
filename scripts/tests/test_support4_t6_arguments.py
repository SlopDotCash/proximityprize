"""Argument validation for the support-four t6 F17 probe.

--output was only written after the search, so an output path naming
the probe source clobbered it and an unwritable path was discovered
after the work; --threshold outside 7..10 tracebacked from
validate_threshold and an explicit --threshold alongside a verify
mode was silently ignored; a malformed --verify file tracebacked
from json.loads, as did a certificate missing its u0/u1 vectors.
"""

import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_quarter_support4_t6_f17.py"


class Support4T6Arguments(unittest.TestCase):
    def run_probe(self, probe, *args):
        return subprocess.run([sys.executable, str(probe), *args],
                              capture_output=True, text=True, timeout=60)

    def assert_refused(self, probe, *args):
        result = self.run_probe(probe, *args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        return result

    def test_output_threshold_and_verify_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as folder:
            folder = Path(folder)
            probe = folder / PROBE.name
            shutil.copy(PROBE, probe)
            original = probe.read_text()
            self.assert_refused(probe, "--restarts", "1", "--steps", "1",
                                "--output", str(probe))
            self.assertEqual(probe.read_text(), original)
            self.assert_refused(probe, "--output",
                                str(folder / "missing" / "out.json"))
            self.assert_refused(probe, "--output", str(folder))
            self.assert_refused(probe, "--threshold", "6")
            self.assert_refused(probe, "--threshold", "11")
            self.assert_refused(probe, "--verify-known", "--threshold", "8")
            bad = folder / "bad.json"
            bad.write_text("not json")
            self.assert_refused(probe, "--verify", str(bad))
            incomplete = folder / "incomplete.json"
            incomplete.write_text(json.dumps(
                {"field": 17, "domain": list(range(1, 17)),
                 "support": [0, 1, 2, 3]}))
            self.assert_refused(probe, "--verify", str(incomplete))


if __name__ == "__main__":
    unittest.main()
