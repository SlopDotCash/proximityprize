"""A corrupt cached module table is no baseline, not a build failure."""
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import module_times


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


if __name__ == "__main__":
    unittest.main()
