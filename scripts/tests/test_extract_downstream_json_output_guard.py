"""--mapping/--audit are JSON reports; neither may clobber a Lean source.

Both paths are joined onto the output root, so an absolute or ``../``
path escapes it and the report write at the end of the run would replace
the named source with JSON. Pointing both at one path loses the mapping
to the audit written after it.
"""

import os
from pathlib import Path
import sys
import tempfile
import unittest


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import extract_downstream_extensions as extractor


class JsonReportOutputGuardTests(unittest.TestCase):
    def test_lean_and_linked_outputs_are_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "Foo.lean"
            source.write_text("theorem foo : True := trivial\n")
            audit = Path("audit.json")
            for mapping in (Path("Foo.lean"), Path("New.LEAN"), source):
                with self.subTest(mapping=mapping):
                    with self.assertRaisesRegex(ValueError, "--mapping"):
                        extractor.require_json_report_outputs(root, mapping, audit)
            with self.assertRaisesRegex(ValueError, "--audit"):
                extractor.require_json_report_outputs(
                    root, Path("mapping.json"), Path("Foo.lean"))
            self.assertEqual(source.read_text(), "theorem foo : True := trivial\n")
            self.assertFalse((root / "New.LEAN").exists())

            link = root / "mapping.json"
            link.symlink_to(source)
            with self.assertRaisesRegex(ValueError, "--mapping"):
                extractor.require_json_report_outputs(root, Path("mapping.json"), audit)
            link.unlink()
            os.link(source, link)
            with self.assertRaisesRegex(ValueError, "--mapping"):
                extractor.require_json_report_outputs(root, Path("mapping.json"), audit)

    def test_mapping_and_audit_must_differ(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with self.assertRaisesRegex(ValueError, "different files"):
                extractor.require_json_report_outputs(
                    root, Path("report.json"), Path("./report.json"))

    def test_plain_distinct_json_outputs_are_allowed(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "mapping.json").write_text("{}\n")
            extractor.require_json_report_outputs(
                root, Path("mapping.json"), Path("nested/audit.json"))


if __name__ == "__main__":
    unittest.main()
