"""check_consolidation's import walk must stop at coinductive/add_decl_doc.

The NEXT_COMMAND list claims to mirror scripts/check-research-boundary.py,
but it lacked `coinductive` and `add_decl_doc`. Both head commands whose
arguments may name a local module, and both lines are all name-shaped
tokens once the doc string is blanked (`coinductive
ArkLib.Research.Client where`, `add_decl_doc ArkLib.Research.Client
"..."`), so the continuation walk swallowed them as import tokens and
reported a false missing-import (or, in a canonical file,
canonical-imports-downstream) error.
"""

import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPT_DIR = Path(__file__).resolve().parents[1] / "integration"
sys.path.insert(0, str(SCRIPT_DIR))
spec = importlib.util.spec_from_file_location(
    "integration_consolidation_command_heads",
    SCRIPT_DIR / "check_consolidation.py")
consolidation = importlib.util.module_from_spec(spec)
spec.loader.exec_module(consolidation)


class ImportWalkStopsAtCoinductiveAndAddDeclDoc(unittest.TestCase):
    def test_command_heads_are_not_imports(self):
        for command in (
                "coinductive ArkLib.Research.Client where",
                'add_decl_doc ArkLib.Research.Client "docs"',
        ):
            with self.subTest(command=command):
                self.assertEqual(
                    consolidation.imports(
                        "import ArkLib.Base\n" + command + "\n"),
                    ["ArkLib.Base"])

    def test_real_continuation_modules_still_collected(self):
        source = ("import ArkLib.Base\n"
                  "  ArkLib.Other\n"
                  "coinductive ArkLib.Research.Client where\n")
        self.assertEqual(consolidation.imports(source),
                         ["ArkLib.Base", "ArkLib.Other"])


if __name__ == "__main__":
    unittest.main()
