#!/usr/bin/env python3
"""explore_dependencies must not count self-edges or phantom endpoints."""
import importlib.util
import io
from pathlib import Path
import unittest
from contextlib import redirect_stdout

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location(
    "explore_dependencies",
    ROOT / "scripts/dependency_analysis/explore_dependencies.py")
EXPLORE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(EXPLORE)

DATA = {
    "nodes": [
        {"id": "ArkLib.A", "type": "module"},
        {"id": "ArkLib.B", "type": "module"},
    ],
    "edges": [
        {"source": "ArkLib.A", "target": "ArkLib.A"},
        {"source": "ArkLib.Ghost", "target": "ArkLib.A"},
        {"source": "ArkLib.B", "target": "ArkLib.A"},
        {"source": "ArkLib.A", "target": "ArkLib.Ghost"},
    ],
}


class ExplorePhantomTests(unittest.TestCase):
    def test_info_excludes_self_and_phantom(self):
        out = io.StringIO()
        with redirect_stdout(out):
            self.assertTrue(EXPLORE.show_module_info(DATA, "A"))
        text = out.getvalue()
        self.assertIn("Dependencies (1):", text)
        self.assertIn("Dependents (0):", text)
        self.assertNotIn("Ghost", text)

    def test_path_does_not_run_through_phantom(self):
        data = {
            "nodes": DATA["nodes"],
            "edges": [
                {"source": "ArkLib.Ghost", "target": "ArkLib.A"},
                {"source": "ArkLib.B", "target": "ArkLib.Ghost"},
            ],
        }
        out = io.StringIO()
        with redirect_stdout(out):
            self.assertTrue(EXPLORE.show_dependency_path(data, "A", "B"))
        self.assertIn("No dependency path", out.getvalue())


if __name__ == "__main__":
    unittest.main()
