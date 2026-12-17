"""A dotted-stem module and a nested module must not share one audit log.

compile_module named each log by replacing "/" with "." in the source
path, so ArkLib/Foo.Bar.lean (module ArkLib.«Foo.Bar») and
ArkLib/Foo/Bar.lean (module ArkLib.Foo.Bar) both wrote
ArkLib.Foo.Bar.log. Compiled in parallel, one module's compiler output
overwrote the other's, so the log kept for diagnosing a failure could
be the wrong module's.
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


class AuditLogCollisionTest(unittest.TestCase):
    def test_dotted_and_nested_modules_keep_separate_logs(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "root"
            for relative in ("ArkLib/Foo.Bar.lean", "ArkLib/Foo/Bar.lean"):
                path = root / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("theorem t : True := trivial\n", encoding="utf-8")
            mirror = Path(directory) / "mirror"
            logs = Path(directory) / "logs"
            logs.mkdir()

            def fake_run(command, **_kwargs):
                Path(command[command.index("-o") + 1]).parent.mkdir(
                    parents=True, exist_ok=True)
                Path(command[command.index("-o") + 1]).write_text(
                    "fresh", encoding="utf-8")
                return subprocess.CompletedProcess(
                    command, 0, stdout=f"output for {command[-1]}\n", stderr="")

            with patch.object(audit.subprocess, "run", side_effect=fake_run):
                for relative in ("ArkLib/Foo.Bar.lean", "ArkLib/Foo/Bar.lean"):
                    _src, code, _secs, _errors = audit.compile_module(
                        root, relative, mirror, logs, {}, 60)
                    self.assertEqual(code, 0)
            contents = sorted(
                path.read_text(encoding="utf-8")
                for path in logs.rglob("*.log"))
            self.assertEqual(contents, [
                "output for ArkLib/Foo.Bar.lean\n",
                "output for ArkLib/Foo/Bar.lean\n",
            ])


if __name__ == "__main__":
    unittest.main()
