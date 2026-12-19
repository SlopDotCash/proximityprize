"""An existing but wrong --root must not empty the module-times table.

``update_table`` drops every module whose source is missing under
``--root``. A root that exists but is not the checkout the log was built
in (running from a subdirectory, so the default ``.`` is that
subdirectory, or a mistyped ``--root`` naming another directory) therefore
dropped the whole baseline and the update overwrote the cached table with
an empty one, exiting 0. Refuse that update instead: samples or a
baseline existed, yet no module source was found under the root.
"""
import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import module_times  # noqa: E402

ORIGINAL = json.dumps({"schema_version": 1, "commit": None,
                       "modules": {"ArkLib.Foo": {
                           "seconds": 1.5, "decimals": 1}}})


def run_update(table_path, log_path, root):
    argv = ["module_times.py", "update", str(table_path),
            "--root", str(root), str(log_path)]
    with patch.object(sys, "argv", argv), \
            contextlib.redirect_stdout(io.StringIO()), \
            contextlib.redirect_stderr(io.StringIO()) as err:
        try:
            module_times.main()
        except SystemExit as caught:
            return caught.code, err.getvalue()
    return 0, err.getvalue()


class ModuleTimesWrongRootTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        (self.root / "ArkLib").mkdir()
        (self.root / "ArkLib" / "Foo.lean").write_text(
            "theorem foo : True := trivial\n", encoding="utf-8")
        self.wrong_root = self.root / "scripts"
        self.wrong_root.mkdir()
        self.log = self.root / "build.log"
        self.log.write_text("Built ArkLib.Foo (2.0s)\n", encoding="utf-8")
        self.table = self.root / "module-times.json"
        self.table.write_text(ORIGINAL, encoding="utf-8")

    def test_wrong_existing_root_refuses_and_keeps_table(self):
        code, err = run_update(self.table, self.log, self.wrong_root)
        self.assertEqual(code, 2)
        self.assertIn("would empty the table", err)
        self.assertEqual(self.table.read_text(encoding="utf-8"), ORIGINAL)

    def test_wrong_root_without_baseline_writes_no_table(self):
        self.table.unlink()
        code, _ = run_update(self.table, self.log, self.wrong_root)
        self.assertEqual(code, 2)
        self.assertFalse(self.table.exists())

    def test_correct_root_still_updates(self):
        code, _ = run_update(self.table, self.log, self.root)
        self.assertEqual(code, 0)
        modules = json.loads(self.table.read_text(encoding="utf-8"))["modules"]
        self.assertEqual(modules, {"ArkLib.Foo": {
            "seconds": 2.0, "decimals": 1}})

    def test_fresh_table_with_no_samples_still_writes(self):
        self.table.unlink()
        self.log.write_text("Replayed ArkLib.Foo\n", encoding="utf-8")
        code, _ = run_update(self.table, self.log, self.root)
        self.assertEqual(code, 0)
        modules = json.loads(self.table.read_text(encoding="utf-8"))["modules"]
        self.assertEqual(modules, {})

    def test_baseline_without_new_samples_is_retained(self):
        self.log.write_text("Replayed ArkLib.Foo\n", encoding="utf-8")
        code, _ = run_update(self.table, self.log, self.root)
        self.assertEqual(code, 0)
        modules = json.loads(self.table.read_text(encoding="utf-8"))["modules"]
        self.assertEqual(modules, {"ArkLib.Foo": {
            "seconds": 1.5, "decimals": 1}})


if __name__ == "__main__":
    unittest.main()
