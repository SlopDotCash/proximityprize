"""A mistyped --root or an aliasing Built caption must not poison the table."""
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


class ModuleTimesRootComponentsTests(unittest.TestCase):
    def test_aliasing_captions_are_not_modules(self):
        # Each of these joins, via source_path, onto a real source file
        # (ArkLib/Foo.lean, Foo.lean, ArkLib/a/b.lean), so the
        # source-exists filter kept the sample for a module Lake never
        # built.
        for target in ("ArkLib..Foo", "ArkLib.", "ArkLib.«..».Foo",
                       "ArkLib.«.».Foo", "ArkLib.«a/b»", "ArkLib.«»",
                       "ArkLib.Foo«Bar»", "ArkLib.«Foo»«Bar»", "ArkLib.Foo Bar"):
            with self.subTest(target=target):
                self.assertFalse(module_times.is_module(target))

    def test_real_captions_stay_modules(self):
        for target in ("ArkLib", "ArkLib.Foo", "ArkLib.«Foo-Bar»",
                       "ArkLib.«Foo.Bar»", "ArkLib.«Foo Bar»", "ArkLibTest.Foo"):
            with self.subTest(target=target):
                self.assertTrue(module_times.is_module(target))

    def test_parse_logs_skips_aliasing_captions(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text("Built ArkLib..Foo (999s)\n"
                           "Built ArkLib.Foo (2.0s)\n", encoding="utf-8")
            self.assertEqual(list(module_times.parse_logs([log])), ["ArkLib.Foo"])

    def test_cached_alias_is_not_retained(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "Foo.lean").touch()
            path = root / "table.json"
            table = module_times.empty_table()
            table["modules"]["ArkLib.«..».Foo"] = {"seconds": 1.5, "decimals": 1}
            path.write_text(json.dumps(table), encoding="utf-8")
            self.assertIsNone(module_times.load_table(path))
            self.assertEqual(module_times.update_table(table, {}, None, root)["modules"], {})

    def test_missing_root_refuses_and_keeps_table(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            table_path = root / "module-times.json"
            original = json.dumps({"schema_version": 1, "commit": None,
                                   "modules": {"ArkLib.Foo": {
                                       "seconds": 1.5, "decimals": 1}}})
            table_path.write_text(original, encoding="utf-8")
            log = root / "build.log"
            log.write_text("Built ArkLib.Foo (2.0s)\n", encoding="utf-8")
            argv = ["module_times.py", "update", str(table_path),
                    "--root", str(root / "nope"), str(log)]
            with patch.object(sys, "argv", argv), \
                    contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as caught:
                    module_times.main()
            self.assertEqual(caught.exception.code, 2)
            self.assertEqual(table_path.read_text(encoding="utf-8"), original)


if __name__ == "__main__":
    unittest.main()
