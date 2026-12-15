"""A corrupt cached module table is no baseline, not a build failure."""
import contextlib
import io
import json
import math
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import module_times
from module_times import load_table, total_seconds  # noqa: E402


def load(payload):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "module-times.json"
        path.write_text(json.dumps(payload), encoding="utf-8")
        return module_times.load_table(path)


def table(modules, **overrides):
    payload = {"schema_version": 1, "commit": "a" * 40, "modules": modules}
    payload.update(overrides)
    return payload


class LoadTableTests(unittest.TestCase):
    def test_valid_table_loads(self):
        payload = table({"ArkLib.Foo": {"seconds": 1.5, "decimals": 1},
                         "ArkLib.Bar": {"seconds": 0, "decimals": 3}})
        loaded = load(payload)
        self.assertEqual(loaded, payload)
        self.assertEqual(module_times.total_seconds(loaded), 1.5)

    def test_malformed_entries_are_no_baseline(self):
        for modules in (
            {"ArkLib.Foo": 42},
            {"ArkLib.Foo": {"seconds": "fast", "decimals": 1}},
            {"ArkLib.Foo": {"seconds": True, "decimals": 1}},
            {"ArkLib.Foo": {"seconds": -1, "decimals": 1}},
            {"ArkLib.Foo": {"seconds": float("inf"), "decimals": 1}},
            {"ArkLib.Foo": {"decimals": 1}},
            {"ArkLib.Foo": {"seconds": 1.5}},
            {"ArkLib.Foo": {"seconds": 1.5, "decimals": -1}},
            {"ArkLib.Foo": {"seconds": 1.5, "decimals": 99}},
            {"ArkLib.Foo": {"seconds": 1.5, "decimals": 1.5}},
            {"": {"seconds": 1.5, "decimals": 1}},
        ):
            with self.subTest(modules=modules):
                self.assertIsNone(load(table(modules)))

    def test_corrupt_cache_bytes_are_no_baseline(self):
        # Invalid UTF-8 and deeply nested JSON fail before entry validation;
        # a huge-integer `seconds` (1 followed by 400 zeros) parses as an int
        # that overflows float conversion in the finiteness check. All three
        # are a corrupt cache, not a build failure.
        huge = table({"ArkLib.Foo": {"seconds": 10 ** 400, "decimals": 1}})
        for raw in (b"\xff\xfe{}",
                    ("[" * 10000 + "]" * 10000).encode(),
                    json.dumps(huge).encode()):
            with self.subTest(raw=raw[:20]):
                with tempfile.TemporaryDirectory() as directory:
                    path = Path(directory) / "module-times.json"
                    path.write_bytes(raw)
                    self.assertIsNone(module_times.load_table(path))

    def test_duplicate_keys_are_no_baseline(self):
        # json.loads keeps the last duplicate, so a corrupt first
        # `modules` overwritten by a valid second one loaded as a
        # baseline; the same held for a duplicated entry field.
        for raw in (
            '{"schema_version": 1, "commit": null,'
            ' "modules": {"ArkLib.Foo": {"seconds": "fast", "decimals": 1}},'
            ' "modules": {"ArkLib.Foo": {"seconds": 1.5, "decimals": 1}}}',
            '{"schema_version": 1, "commit": null,'
            ' "modules": {"ArkLib.Foo": {"seconds": "fast",'
            ' "seconds": 1.5, "decimals": 1}}}',
        ):
            with self.subTest(raw=raw), \
                    tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / "module-times.json"
                path.write_text(raw, encoding="utf-8")
                self.assertIsNone(module_times.load_table(path))

    def test_malformed_envelope_is_no_baseline(self):
        self.assertIsNone(load(table({}, schema_version=True)))
        self.assertIsNone(load(table({}, commit=123)))

    def test_update_starts_afresh_from_a_corrupt_table(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Foo.lean").write_text("")
            (root / "ArkLib/Bar.lean").write_text("")
            table_path = root / "module-times.json"
            table_path.write_text(json.dumps(
                table({"ArkLib.Bar": {"seconds": "fast", "decimals": 1}})))
            log = root / "build.log"
            log.write_text("Built ArkLib.Foo (2.0s)\n")
            argv = ["module_times.py", "update", str(table_path),
                    "--root", str(root), str(log)]
            with patch.object(sys, "argv", argv):
                module_times.main()
            updated = json.loads(table_path.read_text())
            self.assertEqual(updated["modules"],
                             {"ArkLib.Foo": {"seconds": 2.0, "decimals": 1}})

    def test_recorded_count_excludes_modules_dropped_from_the_table(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Foo.lean").write_text("")
            table_path = root / "module-times.json"
            log = root / "build.log"
            log.write_text("Built ArkLib.Foo (2.0s)\nBuilt ArkLib.Gone (3.0s)\n")
            argv = ["module_times.py", "update", str(table_path),
                    "--root", str(root), str(log)]
            output = io.StringIO()
            with patch.object(sys, "argv", argv), contextlib.redirect_stdout(output):
                module_times.main()
            self.assertTrue(output.getvalue().startswith(
                "Recorded 1 rebuilt modules; table covers 1 modules,"))
            updated = json.loads(table_path.read_text())
            self.assertEqual(updated["modules"],
                             {"ArkLib.Foo": {"seconds": 2.0, "decimals": 1}})


def write_table(tmp: str, modules: object) -> Path:
    path = Path(tmp) / "arklib-module-times.json"
    path.write_text(
        json.dumps({"schema_version": 1, "commit": None, "modules": modules}),
        encoding="utf-8",
    )
    return path


class LoadTableMalformedEntryTest(unittest.TestCase):
    def test_valid_table_loads(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = write_table(
                tmp,
                {
                    "ArkLib.Fast": {"seconds": 1.0, "decimals": 1},
                    "ArkLib.New": {"seconds": 0.85, "decimals": 3},
                    "ArkLib.Slow": {"seconds": 12, "decimals": 0},
                },
            )
            table = load_table(path)
            self.assertIsNotNone(table)
            self.assertEqual(total_seconds(table), 13.85)

    def test_malformed_entries_are_no_baseline(self) -> None:
        malformed = {
            "missing seconds": {"ArkLib.Fast": {"decimals": 1}},
            "missing decimals": {"ArkLib.Fast": {"seconds": 1.0}},
            "string seconds": {"ArkLib.Fast": {"seconds": "12", "decimals": 0}},
            "entry not object": {"ArkLib.Fast": 12},
            "bool seconds": {"ArkLib.Fast": {"seconds": True, "decimals": 0}},
            "negative seconds": {"ArkLib.Fast": {"seconds": -5, "decimals": 0}},
            "nan seconds": {"ArkLib.Fast": {"seconds": math.nan, "decimals": 0}},
            "infinite seconds": {"ArkLib.Fast": {"seconds": math.inf, "decimals": 0}},
            "negative decimals": {"ArkLib.Fast": {"seconds": 1.0, "decimals": -1}},
            "huge decimals": {"ArkLib.Fast": {"seconds": 1.0, "decimals": 10**9}},
            "bool decimals": {"ArkLib.Fast": {"seconds": 1.0, "decimals": True}},
            "one bad among good": {
                "ArkLib.Fast": {"seconds": 1.0, "decimals": 1},
                "ArkLib.Slow": {"seconds": "12", "decimals": 0},
            },
        }
        for label, modules in malformed.items():
            with self.subTest(label=label), tempfile.TemporaryDirectory() as tmp:
                self.assertIsNone(load_table(write_table(tmp, modules)))


if __name__ == "__main__":
    unittest.main()
