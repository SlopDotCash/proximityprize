"""--output must not overwrite a Lean source.

The audit already refuses an output inside the evidence roots, a
non-regular output, and a hard-linked output -- but a Lean source
outside the evidence roots is a plain, unlinked, regular file, so
``--output ArkLib/Foo.lean`` replaced that source with the JSON
inventory. The other kb report writers already refuse a ``.lean``
output; this one now does too, including through a symlink.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import audit_probe_retention as apr


class AuditLeanOutputTests(unittest.TestCase):
    def run_main(self, root, output):
        argv = ["audit_probe_retention.py", "--output", str(output)]
        stub = {"files": 0, "bytes": 0, "files_with_direct_references": 0,
                "records": []}
        with mock.patch.object(sys, "argv", argv), \
                mock.patch.object(apr, "REPO_ROOT", root), \
                mock.patch.object(apr, "inventory", return_value=stub):
            return apr.main()

    def test_existing_lean_source_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "ArkLib" / "Foo.lean"
            source.parent.mkdir(parents=True)
            source.write_text("theorem foo : True := trivial\n",
                              encoding="utf-8")
            with self.assertRaises(SystemExit):
                self.run_main(root, source)
            self.assertEqual(source.read_text(encoding="utf-8"),
                             "theorem foo : True := trivial\n")

    def test_new_lean_output_is_refused_and_not_created(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("Foo.lean", "Foo.LEAN"):
                output = root / name
                with self.subTest(name=name), \
                        self.assertRaises(SystemExit):
                    self.run_main(root, output)
                self.assertFalse(output.exists())

    def test_symlink_to_lean_source_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "Foo.lean"
            source.write_text("keep\n", encoding="utf-8")
            link = root / "inventory.json"
            link.symlink_to(source)
            with self.assertRaises(SystemExit):
                self.run_main(root, link)
            self.assertEqual(source.read_text(encoding="utf-8"), "keep\n")

    def test_json_output_still_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            output = root / "inventory.json"
            self.run_main(root, output)
            self.assertTrue(output.is_file())


if __name__ == "__main__":
    unittest.main()
