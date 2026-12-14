"""A sweep root whose component spells a keyword must be quoted.

sweep_roots quoted only a short keyword list, so ArkLib/match.lean and
ArkLib/by.lean were handed to the axiom sweep as ArkLib.match and
ArkLib.by, which do not parse as module names; the research umbrella
generator already quotes the full keyword set.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location(
    "audit", SCRIPTS / "audit-changed-modules.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


class KeywordRootsTest(unittest.TestCase):
    def test_keyword_components_are_quoted(self):
        roots = audit.sweep_roots({
            "ArkLib/match.lean": [],
            "ArkLib/by.lean": [],
            "ArkLib/attribute.lean": [],
            "ArkLib/Foo.lean": [],
        })
        self.assertEqual(roots, [
            "ArkLib.Foo",
            "ArkLib.«attribute»",
            "ArkLib.«by»",
            "ArkLib.«match»",
        ])


if __name__ == "__main__":
    unittest.main()
