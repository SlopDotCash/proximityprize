"""`seal`/`unseal` after an import are commands, not import continuations.

START_RE already treats both as command heads, but `_NEXT_COMMAND`
(the vocabulary that stops remap_imports' import-list walk) lacked
them, so an all-name `seal ArkLib.Old` line following an import was
read as a continuation of the import list and its argument rewritten
to the extension module.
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


class RemapImportSeal(unittest.TestCase):
    def test_seal_and_unseal_arguments_are_not_remapped(self):
        for head in ("seal", "unseal"):
            source = f"import ArkLib.Basic\n{head} ArkLib.Old\n"
            self.assertEqual(extract.remap_imports(source, MAPPING), source)

    def test_import_itself_still_remapped_before_seal(self):
        self.assertEqual(
            extract.remap_imports(
                "import ArkLib.Old\nseal ArkLib.Old\n", MAPPING),
            "import ArkLib.Extensions.Old\nseal ArkLib.Old\n")

    def test_continuation_line_still_remapped(self):
        self.assertEqual(
            extract.remap_imports(
                "import ArkLib.Basic\n  ArkLib.Old\nseal ArkLib.Old\n",
                MAPPING),
            "import ArkLib.Basic\n  ArkLib.Extensions.Old\n"
            "seal ArkLib.Old\n")


if __name__ == "__main__":
    unittest.main()
