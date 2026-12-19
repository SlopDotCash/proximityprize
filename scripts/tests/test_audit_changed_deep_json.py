"""Deeply nested JSON must fail closed, not crash the audit.

`json.loads` raises `RecursionError` (not `ValueError`) on a trace or
axiom-sweep report nested thousands of levels deep.  Both readers in
audit-changed-modules.py caught only `OSError`/`ValueError`, so such a
file escaped as a traceback instead of the documented outcomes: a trace
that establishes no freshness (the module rebuilds) and a sweep report
that cannot certify success (`None`).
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
    "audit_changed_deep_json", SCRIPTS / "audit-changed-modules.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)

DEEP = "[" * 5000 + "]" * 5000


class DeepJsonTest(unittest.TestCase):
    def test_deeply_nested_trace_establishes_no_freshness(self):
        with tempfile.TemporaryDirectory() as directory:
            trace = Path(directory) / "Foo.trace"
            trace.write_text('{"inputs": ' + DEEP + "}", encoding="utf-8")
            self.assertIsNone(
                audit.recorded_source_hash(trace, "ArkLib/Foo.lean"))

    def test_deeply_nested_sweep_report_fails_closed(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "axioms.json"

            def fake_run(command, **_kwargs):
                out.write_text(DEEP, encoding="utf-8")
                return subprocess.CompletedProcess(
                    command, 0, stdout="", stderr="")

            with patch.object(audit.subprocess, "run", side_effect=fake_run):
                self.assertIsNone(
                    audit.axiom_sweep(Path(directory), {}, ["X"], out))


if __name__ == "__main__":
    unittest.main()
