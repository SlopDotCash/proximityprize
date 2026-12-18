"""A sweep report with duplicate JSON keys must fail closed.

Plain ``json.loads`` is last-wins, so a report spelling
``"declarations"`` twice -- tainted array first, empty array second,
with a matching ``declarationCount`` -- was read as a clean sweep.
"""
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location(
    "audit", SCRIPTS / "audit-changed-modules.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


class DuplicateSweepKeyTest(unittest.TestCase):
    def sweep_with_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "axioms.json"

            def fake_run(command, **_kwargs):
                out.write_text(text, encoding="utf-8")
                return subprocess.CompletedProcess(command, 0, stdout="", stderr="")

            with patch.object(audit.subprocess, "run", side_effect=fake_run):
                return audit.axiom_sweep(Path(directory), {}, ["X"], out)

    def test_duplicate_declarations_key_fails_closed(self):
        for text in (
            '{"declarationCount": 0, "declarations": '
            '[{"name": "x", "module": "X", "axioms": ["sorryAx"]}],'
            ' "declarations": []}',
            '{"declarationCount": 1, "declarationCount": 0,'
            ' "declarations": []}',
            '{"declarationCount": 1, "declarations": '
            '[{"name": "x", "name": "y", "module": "X", "axioms": []}]}',
        ):
            with self.subTest(text=text):
                self.assertIsNone(self.sweep_with_text(text))

    def test_well_formed_report_still_read(self):
        result = self.sweep_with_text(
            '{"declarationCount": 0, "declarations": []}')
        self.assertEqual(result, (0, []))


if __name__ == "__main__":
    unittest.main()
