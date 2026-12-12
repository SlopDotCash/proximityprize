"""Axiom-audit infrastructure failures must be clean errors, not tracebacks.

A missing/non-UTF-8 flagship manifest crashed ``main`` with a bare
OSError/UnicodeDecodeError, and a missing ``lake`` executable (or a
compile timeout) crashed the audit run the same way, instead of the
clean failure the other manifest problems get.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import axiom_audit


class CleanFailureTests(unittest.TestCase):
    def test_missing_manifest_is_a_clean_failure(self):
        with tempfile.TemporaryDirectory() as directory, \
                mock.patch.object(axiom_audit, "MANIFEST",
                                  Path(directory) / "gone.txt"), \
                mock.patch.object(sys, "argv", ["axiom_audit.py"]):
            self.assertEqual(axiom_audit.main(), 1)

    def test_non_utf8_manifest_is_a_clean_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            manifest = Path(directory) / "flagship_axioms.txt"
            manifest.write_bytes(b"ArkLib.Foo \xff\n")
            with mock.patch.object(axiom_audit, "MANIFEST", manifest), \
                    mock.patch.object(sys, "argv", ["axiom_audit.py"]):
                self.assertEqual(axiom_audit.main(), 1)

    def test_unreadable_residual_manifest_stops_before_lean(self):
        with tempfile.TemporaryDirectory() as directory, \
                mock.patch.object(axiom_audit, "RESIDUALS", Path(directory)), \
                mock.patch.object(axiom_audit.subprocess, "run") as run, \
                mock.patch.object(sys, "argv", ["axiom_audit.py"]):
            self.assertEqual(axiom_audit.main(), 1)
            run.assert_not_called()

    def test_missing_lake_is_a_clean_failure(self):
        with mock.patch.object(sys, "argv", ["axiom_audit.py"]), \
                mock.patch.object(
                    axiom_audit.subprocess, "run",
                    side_effect=FileNotFoundError("lake")):
            self.assertEqual(axiom_audit.main(), 1)

    def test_lake_timeout_is_a_clean_failure(self):
        with mock.patch.object(sys, "argv", ["axiom_audit.py"]), \
                mock.patch.object(
                    axiom_audit.subprocess, "run",
                    side_effect=subprocess.TimeoutExpired("lake", 1800)):
            self.assertEqual(axiom_audit.main(), 1)


if __name__ == "__main__":
    unittest.main()
