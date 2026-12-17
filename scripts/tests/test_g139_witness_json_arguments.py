"""Witness-JSON handling for the G139 collision verifier.

An empty witness list (``[]``) verified nothing yet printed ``[]`` and
exited 0, a missing or malformed witness file died with a traceback,
and the default witness path was relative to the caller's working
directory, so running the verifier from anywhere but the repo root
failed to find the retained witnesses.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/verify_g139_phi_collision_witness.py"


class G139WitnessJsonArguments(unittest.TestCase):
    def run_probe(self, *args, cwd=ROOT):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            cwd=cwd, capture_output=True, text=True, timeout=120,
        )

    def test_empty_missing_and_malformed_witnesses_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            empty = Path(directory) / "empty.json"
            empty.write_text("[]")
            malformed = Path(directory) / "malformed.json"
            malformed.write_text("{}")
            zero_order = Path(directory) / "zero-order.json"
            zero_order.write_text(
                '{"n":0,"p":17,"generator":2,"r":1,"s":2,"u_exponent":3}'
            )
            for path in (empty, malformed, zero_order, Path(directory) / "absent.json"):
                with self.subTest(path=path.name):
                    result = self.run_probe("--witness-json", str(path))
                    self.assertNotEqual(result.returncode, 0)
                    self.assertEqual(result.stdout, "")
                    self.assertNotIn("Traceback", result.stderr)

    def test_default_witnesses_found_from_any_cwd(self):
        with tempfile.TemporaryDirectory() as directory:
            result = self.run_probe(cwd=directory)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn('"verified": true', result.stdout)


if __name__ == "__main__":
    unittest.main()
