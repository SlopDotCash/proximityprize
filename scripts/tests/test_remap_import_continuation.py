"""Import remapping must follow a module list across lines."""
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


class RemapImportContinuation(unittest.TestCase):
    def test_module_on_continuation_line_is_remapped(self):
        self.assertEqual(
            extract.remap_imports("import ArkLib.Basic\n  ArkLib.Old\n", MAPPING),
            "import ArkLib.Basic\n  ArkLib.Extensions.Old\n")
        self.assertEqual(
            extract.remap_imports(
                "module\nimport all ArkLib.Basic\n\n  -- note\n  ArkLib.Old\n",
                MAPPING),
            "module\nimport all ArkLib.Basic\n\n  -- note\n"
            "  ArkLib.Extensions.Old\n")

    def test_next_command_is_not_remapped(self):
        source = ("import ArkLib.Basic\ntheorem t : True := trivial\n"
                  "-- import ArkLib.Old\nopen ArkLib.Old\n")
        self.assertEqual(extract.remap_imports(source, MAPPING), source)


if __name__ == "__main__":
    unittest.main()
