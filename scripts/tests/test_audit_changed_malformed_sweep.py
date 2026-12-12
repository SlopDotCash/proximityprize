"""A malformed axiom-sweep report must fail closed, not crash or invent axioms.

`axiom_sweep` returns `None` when the sweep cannot run, and the caller
treats that as a failed audit.  But a report that is valid JSON with the
wrong shape escaped that path: `declarations` as an object crashed
`tainted` with `AttributeError`, a string `axioms` field was read as a set
of characters (inventing one-letter axioms), and a non-numeric
`declarationCount` crashed the `int()` conversion — all tracebacks
instead of the documented fail-closed result.
"""

import importlib.util
import json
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


class MalformedSweepTest(unittest.TestCase):
    def sweep_with_report(self, report):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "axioms.json"

            def fake_run(command, **_kwargs):
                out.write_text(json.dumps(report), encoding="utf-8")
                return subprocess.CompletedProcess(
                    command, 0, stdout="", stderr="")

            with patch.object(audit.subprocess, "run", side_effect=fake_run):
                return audit.axiom_sweep(Path(directory), {}, ["X"], out)

    def test_malformed_reports_fail_closed(self):
        for report in (
            {},
            {"declarationCount": 0},
            {"declarations": []},
            {"declarationCount": False, "declarations": []},
            {"declarationCount": "0", "declarations": []},
            {"declarationCount": 1, "declarations": []},
            {"declarationCount": 1, "declarations": [{"name": "x", "module": "X"}]},
            {"declarationCount": 1, "declarations": [{"axioms": []}]},
            {"declarationCount": 1, "declarations": {"a": 1}},
            {"declarationCount": 1, "declarations": [
                {"name": "x", "module": "X", "axioms": "sorryAx"}]},
            {"declarationCount": "many", "declarations": []},
            {"declarationCount": 1, "declarations": ["not-an-object"]},
        ):
            with self.subTest(report=report):
                self.assertIsNone(self.sweep_with_report(report))

    def test_well_formed_report_still_read(self):
        result = self.sweep_with_report(
            {"declarationCount": 1, "declarations": [
                {"name": "x", "module": "X", "axioms": ["sorryAx"]}]})
        self.assertEqual(result[0], 1)
        self.assertEqual(result[1][0]["axioms"], ["sorryAx"])


if __name__ == "__main__":
    unittest.main()
