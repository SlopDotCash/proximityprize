"""A `prelude` module header is a command head, like `module`."""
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


class PreludeHead(unittest.TestCase):
    def test_prelude_header_parses_as_its_own_command(self):
        source = ("prelude\nimport ArkLib.Basic\n\n"
                  "theorem t : True := trivial\n")
        commands = extract.parse_commands(source)
        self.assertEqual([c.kind for c in commands],
                         ["prelude", "import", "theorem"])
        self.assertEqual(extract.declaration_names(source), {"t"})

    def test_prelude_prefix_is_not_a_head(self):
        # The head vocabulary is whole-word: a longer identifier that merely
        # starts with `prelude` is still an unrecognized column-zero command.
        with self.assertRaises(ValueError):
            extract.parse_commands("preludeFoo\ntheorem t : True := trivial\n")

    def test_import_after_prelude_still_remaps(self):
        self.assertEqual(
            extract.remap_imports(
                "prelude\nimport ArkLib.Old\n",
                {"ArkLib.Old": "ArkLib.Extensions.Old"}),
            "prelude\nimport ArkLib.Extensions.Old\n")


if __name__ == "__main__":
    unittest.main()
