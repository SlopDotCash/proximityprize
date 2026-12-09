"""The root module `ArkLib` must not be normalised to `ArkLib.ArkLib`."""
import contextlib
import io
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "dependency_analysis"))
import explore_dependencies as explorer

DATA = {
    "nodes": [
        {"id": "ArkLib", "type": "module"},
        {"id": "ArkLib.Data", "type": "module"},
        {"id": "ArkLib.Database", "type": "module"},
    ],
    "edges": [],
}


def capture(fn, *args):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        fn(DATA, *args)
    return buf.getvalue()


class RootModuleName(unittest.TestCase):
    def test_info_for_root_module(self):
        out = capture(explorer.show_module_info, "ArkLib")
        self.assertIn("Module: ArkLib\n", out)
        self.assertNotIn("ArkLib.ArkLib", out)

    def test_category_root_and_dot_boundary(self):
        out = capture(explorer.show_category_summary, "ArkLib")
        self.assertIn("Category: ArkLib\n", out)
        self.assertIn("ArkLib.Data", out)
        # A category matches whole name components: Data is not Database.
        out = capture(explorer.show_category_summary, "Data")
        self.assertIn("ArkLib.Data (", out)
        self.assertNotIn("ArkLib.Database", out)

    def test_path_root_to_itself(self):
        out = capture(explorer.show_dependency_path, "ArkLib", "ArkLib")
        self.assertIn("from ArkLib to ArkLib", out)
        self.assertNotIn("ArkLib.ArkLib", out)

    def test_short_names_still_prefixed(self):
        out = capture(explorer.show_module_info, "Data")
        self.assertIn("Module: ArkLib.Data\n", out)


if __name__ == "__main__":
    unittest.main()
