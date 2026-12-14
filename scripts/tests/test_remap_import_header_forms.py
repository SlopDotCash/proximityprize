"""Import remapping must read every Lean import-header spelling.

Lean accepts the whole module header on one line
(`module prelude public import Foo`) and an escaped first component glued
to the keyword (`import«Foo».Bar`, `import all«Foo».Bar`), as the shared
lexer's import walk already records. The remap pattern required
whitespace after `import`/`all` and no `module`/`prelude` prefix, so a
mapped module in those spellings was left pointing at the old module --
and the `all«...»` spelling was rewritten to the unparseable
`allArkLib.Extensions.Old`.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPT_DIR = Path(__file__).resolve().parents[1] / "integration"
sys.path.insert(0, str(SCRIPT_DIR))
spec = importlib.util.spec_from_file_location(
    "extract_downstream_extensions", SCRIPT_DIR / "extract_downstream_extensions.py")
extract = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = extract
spec.loader.exec_module(extract)

MAPPING = {"ArkLib.Old": "ArkLib.Extensions.Old"}


class RemapImportHeaderForms(unittest.TestCase):
    def test_module_prelude_header_is_remapped(self):
        self.assertEqual(
            extract.remap_imports(
                "module prelude public import ArkLib.Old\n", MAPPING),
            "module prelude public import ArkLib.Extensions.Old\n")
        self.assertEqual(
            extract.remap_imports(
                "module\nprelude\npublic import ArkLib.Old\n", MAPPING),
            "module\nprelude\npublic import ArkLib.Extensions.Old\n")

    def test_glued_escaped_component_is_remapped_with_a_separator(self):
        self.assertEqual(
            extract.remap_imports("import«ArkLib».Old\n", MAPPING),
            "import ArkLib.Extensions.Old\n")
        self.assertEqual(
            extract.remap_imports("import all«ArkLib».Old\n", MAPPING),
            "import all ArkLib.Extensions.Old\n")
        self.assertEqual(
            extract.remap_imports(
                "import ArkLib.Basic import«ArkLib».Old\n", MAPPING),
            "import ArkLib.Basic import ArkLib.Extensions.Old\n")

    def test_plain_spellings_and_comments_are_unchanged(self):
        self.assertEqual(
            extract.remap_imports("public import all ArkLib.Old\n", MAPPING),
            "public import all ArkLib.Extensions.Old\n")
        source = "-- import ArkLib.Old\nimport all\n"
        self.assertEqual(extract.remap_imports(source, MAPPING), source)


if __name__ == "__main__":
    unittest.main()
