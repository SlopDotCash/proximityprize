"""A malformed declaration catalog must fail with a clear error.

``build_report`` indexed straight into the payload, so a truncated or
wrong-shaped catalog (``{}``, ``files`` as a list, a declaration
missing its ``doc``) crashed with a bare ``KeyError``/``AttributeError``
traceback naming neither the problem nor the remedy, unlike the other
kb loaders that name the malformed generated file.
"""
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import find_dedup_candidates as dedup


class DedupMalformedCatalogTests(unittest.TestCase):
    def test_malformed_payloads_raise_value_error(self):
        for payload in (
            {},
            {"files": [], "stats": {}},
            {"files": {"a.lean": {}}, "stats": {}},
            {"files": {"a.lean": {"declarations": [
                {"short_name": "foo"}]}}, "stats": {}},
            {"files": {}, "stats": {"ArkLib": {"files": 1}}},
            [],
        ):
            with self.subTest(payload=payload):
                with self.assertRaises(ValueError):
                    dedup.build_report(payload)

    def test_cli_reports_malformed_catalog_without_traceback(self):
        with tempfile.TemporaryDirectory() as tmp:
            catalog = Path(tmp) / "decls.json"
            catalog.write_text(json.dumps({"files": []}), encoding="utf-8")
            argv = ["find_dedup_candidates.py", "--in", str(catalog),
                    "--out", str(Path(tmp) / "dedup.md")]
            with mock.patch.object(sys, "argv", argv):
                with self.assertRaises(SystemExit) as ctx:
                    dedup.main()
            self.assertIn("catalog", str(ctx.exception))

    def test_unreadable_or_aliased_catalog_path(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            catalog = root / "catalog.json"
            original = json.dumps({"files": {}, "stats": {}})
            catalog.write_text(original)
            output = root / "report.md"
            output.hardlink_to(catalog)
            for source in (root, root / "missing.json", catalog):
                args = ["find_dedup_candidates.py", "--in", str(source), "--out", str(output)]
                with self.subTest(source=source), mock.patch.object(sys, "argv", args):
                    with self.assertRaises(SystemExit):
                        dedup.main()
                    self.assertEqual(catalog.read_text(), original)

    def test_well_formed_catalog_still_renders(self):
        report = dedup.build_report({"files": {}, "stats": {}})
        self.assertIn("dedup-candidate report", report)


if __name__ == "__main__":
    unittest.main()
