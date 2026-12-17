"""explore_dependencies must fail cleanly on a deeply nested graph JSON.

``json.load`` raises ``RecursionError`` (not ``JSONDecodeError``) on a
deeply nested document, and ``main`` catches only ``OSError`` and
``ValueError``, so a nested graph crashed with a traceback instead of
the clean malformed-graph error every other wrong-shape input gets.
The sibling top-level graph generator already refuses this input
cleanly; the explorer did not.
"""
import io
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import explore_dependencies as explore


class NestedJsonTest(unittest.TestCase):
    def test_deeply_nested_graph_is_a_clean_error(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "graph.json"
            path.write_text("[" * 10000 + "]" * 10000, encoding="utf-8")
            out, err = io.StringIO(), io.StringIO()
            with patch.object(sys, "argv",
                              ["explore_dependencies.py", str(path)]), \
                    redirect_stdout(out), redirect_stderr(err):
                code = explore.main()
            self.assertEqual(code, 1)
            self.assertIn("malformed dependency graph", out.getvalue() + err.getvalue())


if __name__ == "__main__":
    unittest.main()
