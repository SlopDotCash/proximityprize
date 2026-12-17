"""check_consolidation's import walk must stop at a non-module line.

The continuation walk after an ``import`` line stopped only at a line
starting with a known command keyword. A command whose head is an ordinary
identifier -- ``register_option foo : Bool := true`` or Mathlib's
``proof_wanted theorem t : ArkLib.Research.Client := by sorry`` -- was
swallowed whole as import tokens, so the Research module it names was
reported as an imported module (a false missing-import, or in a canonical
file canonical-imports-downstream, error). The sibling import walks in
check-research-boundary.py and audit-changed-modules.py already end the
list at a line that is not module names; this one did not.
"""

import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPT_DIR = Path(__file__).resolve().parents[1] / "integration"
sys.path.insert(0, str(SCRIPT_DIR))
spec = importlib.util.spec_from_file_location(
    "integration_consolidation_continuation", SCRIPT_DIR / "check_consolidation.py")
consolidation = importlib.util.module_from_spec(spec)
spec.loader.exec_module(consolidation)


class ImportWalkStopsAtNonModuleLines(unittest.TestCase):
    def test_identifier_headed_commands_are_not_imports(self):
        for command in (
                "register_option foo : Bool := true",
                "proof_wanted theorem t : ArkLib.Research.Client := by sorry",
                "grind_pattern foo => ArkLib.Research.Client",
        ):
            with self.subTest(command=command):
                self.assertEqual(
                    consolidation.imports("import ArkLib.Base\n" + command + "\n"),
                    ["ArkLib.Base"])

    def test_real_continuation_modules_still_collected(self):
        source = ("import ArkLib.Base\n"
                  "  ArkLib.Other\n"
                  "register_option foo : Bool := true\n")
        self.assertEqual(consolidation.imports(source),
                         ["ArkLib.Base", "ArkLib.Other"])

    def test_malformed_local_continuation_still_fails_closed(self):
        # An ill-formed local name on a continuation line is still an
        # import token, so the lookup fails instead of the walk treating
        # the line as the next command and dropping it.
        self.assertEqual(
            consolidation.imports(
                "import ArkLib.Base\n  ArkLib..Research.Client\n"),
            ["ArkLib.Base", "ArkLib..Research.Client"])


if __name__ == "__main__":
    unittest.main()
