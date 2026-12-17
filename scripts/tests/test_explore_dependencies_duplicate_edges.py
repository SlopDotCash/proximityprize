"""The explorer's info/category views must count each dependency once.

The top list already dedupes duplicated edges in the graph JSON, but
``--info`` listed a duplicated dependency/dependent twice with inflated
counts and ``--category`` counted the duplicate in each module's
dependency total -- the same graph reporting different numbers per view.
"""
import io
import sys
import unittest
from contextlib import redirect_stdout
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import explore_dependencies as explore

DATA = {
    "nodes": [
        {"id": "ArkLib.Core", "type": "internal"},
        {"id": "ArkLib.Data.Foo", "type": "internal"},
        {"id": "ArkLib.Data.Bar", "type": "internal"},
    ],
    "edges": [
        {"source": "ArkLib.Core", "target": "ArkLib.Data.Foo"},
        {"source": "ArkLib.Core", "target": "ArkLib.Data.Foo"},
        {"source": "ArkLib.Data.Foo", "target": "ArkLib.Data.Bar"},
        {"source": "ArkLib.Data.Foo", "target": "ArkLib.Data.Bar"},
    ],
}


def shown(function, *args):
    out = io.StringIO()
    with redirect_stdout(out):
        function(DATA, *args)
    return out.getvalue()


class ExploreDuplicateEdgesTest(unittest.TestCase):
    def test_info_counts_each_dependency_and_dependent_once(self):
        text = shown(explore.show_module_info, "Data.Foo")
        self.assertIn("Dependencies (1):", text)
        self.assertEqual(text.count("-> ArkLib.Core"), 1)
        self.assertIn("Dependents (1):", text)
        self.assertEqual(text.count("-> ArkLib.Data.Bar"), 1)

    def test_category_counts_each_dependency_once(self):
        text = shown(explore.show_category_summary, "Data")
        self.assertIn("ArkLib.Data.Foo (1 dependencies)", text)


if __name__ == "__main__":
    unittest.main()
