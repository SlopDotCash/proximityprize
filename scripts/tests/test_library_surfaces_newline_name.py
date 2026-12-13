"""A tracked module whose name contains a line break cannot be imported.

Quoting such a component produces ``«Foo\nBar»``, which ends the
generated import line inside the quoted name, so the generator wrote
unparseable surfaces (ArkLib.lean / Extensions.lean) and exited 0
instead of refusing the file by name -- the treatment
update-research-lib.py already gives the research umbrella, and this
script already gives a name containing ``»``.
"""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location(
    "update_library_surfaces",
    Path(__file__).parents[1] / "update-library-surfaces.py",
)
surfaces = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(surfaces)


class LibrarySurfacesNewlineNameTests(unittest.TestCase):
    def test_line_break_in_file_name_is_refused_without_writing(self):
        for bad in ("ArkLib/Foo\nBar.lean", "ArkLib/Foo\rBar.lean"):
            with self.subTest(bad=bad), \
                    tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary)
                (root / "ArkLib").mkdir()
                (root / "ArkLib/Base.lean").write_text("module\n")
                (root / bad).write_text("-- extension\n")
                (root / "ArkLib.lean").write_text("sentinel\n")
                (root / "lakefile.toml").write_text(
                    surfaces.BEGIN + "\nold\n" + surfaces.END + "\n")
                (root / "scripts").mkdir()
                (root / "scripts/arklib-upstream.json").write_text(
                    json.dumps({"files": ["ArkLib/Base.lean"]}))
                outputs = [
                    ("ArkLib/Base.lean\0" + bad + "\0").encode(), ""]
                with patch.object(surfaces, "ROOT", root), patch.object(
                        surfaces.subprocess, "check_output",
                        side_effect=outputs):
                    with self.assertRaises(SystemExit) as raised:
                        surfaces.main()
                self.assertIn(bad, str(raised.exception))
                self.assertEqual((root / "ArkLib.lean").read_text(),
                                 "sentinel\n")
                self.assertIn("old", (root / "lakefile.toml").read_text())


if __name__ == "__main__":
    unittest.main()
