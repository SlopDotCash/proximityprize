"""Emit-path validation for the W7 fingerprint lemma probe.

``--json ''``, a directory path, and a path in a missing directory all
died with tracebacks after the fingerprint checks had run, instead of
being refused up front like the drdos emit paths.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_w7_emit_fingerprint_lemmas.py"


class W7EmitPathArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_hard_link_cannot_replace_probe(self):
        with tempfile.TemporaryDirectory() as directory:
            script = Path(directory) / PROBE.name
            script.write_bytes(PROBE.read_bytes())
            target = Path(directory) / "output.json"
            target.hardlink_to(script)
            result = subprocess.run(
                [sys.executable, str(script), "--json", str(target)],
                capture_output=True, text=True, timeout=120,
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("must not overwrite", result.stderr)
            self.assertEqual(script.read_bytes(), PROBE.read_bytes())

    def test_unwritable_emit_paths_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            for args in [("--json", ""),
                         ("--emit-lean", directory),
                         ("--json", str(Path(directory) / "absent" / "x.json"))]:
                with self.subTest(args=args):
                    self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
