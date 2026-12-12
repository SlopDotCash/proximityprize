"""check_consolidation's import walk must stop at modifier/alias commands.

The continuation walk after an ``import`` line stops at a line starting
with a known command head, but ``unsafe``/``partial``/``nonrec`` (declaration
modifiers) and ``alias`` were missing from that list. A declaration such as
``unsafe def foo : ArkLib.Research.Client := ...`` directly after an import
was swallowed whole as import tokens, so ``ArkLib.Research.Client`` was
reported as an imported module -- a false missing-import (or, in a canonical
file, canonical-imports-downstream) error. Both spellings occur in the
corpus (``private partial def``, ``alias UDR := ...``).
"""

import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPT_DIR = Path(__file__).resolve().parents[1] / "integration"
sys.path.insert(0, str(SCRIPT_DIR))
spec = importlib.util.spec_from_file_location(
    "integration_consolidation_modifiers", SCRIPT_DIR / "check_consolidation.py")
consolidation = importlib.util.module_from_spec(spec)
spec.loader.exec_module(consolidation)


class ImportWalkStopsAtModifiers(unittest.TestCase):
    def test_modifier_and_alias_commands_are_not_imports(self):
        for command in (
                "unsafe def foo : ArkLib.Research.Client := 1",
                "partial def foo : ArkLib.Research.Client := 1",
                "nonrec def foo : ArkLib.Research.Client := 1",
                "unsafe\ndef foo : ArkLib.Research.Client := 1",
                "alias foo := ArkLib.Research.Client",
                "builtin_initialize ArkLib.Research.Client",
                "declare_syntax_cat ArkLib.Research.Client",
                "simproc foo (ArkLib.Research.Client) := fun _ => pure .continue",
                "notation3 \"x\" => ArkLib.Research.Client",
        ):
            with self.subTest(command=command):
                self.assertEqual(
                    consolidation.imports("import ArkLib.Base\n" + command + "\n"),
                    ["ArkLib.Base"])

    def test_real_continuation_modules_still_collected(self):
        source = ("import ArkLib.Base\n"
                  "  ArkLib.Other\n"
                  "unsafe def foo : ArkLib.Research.Client := 1\n")
        self.assertEqual(consolidation.imports(source),
                         ["ArkLib.Base", "ArkLib.Other"])


if __name__ == "__main__":
    unittest.main()
