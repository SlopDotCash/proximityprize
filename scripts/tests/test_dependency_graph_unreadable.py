#!/usr/bin/env python3
"""An unreadable Lean source must fail dependency-graph generation.

`parse_imports` caught every read error, printed a warning, and returned
no imports, so a non-UTF-8 (or vanished) file silently lost all its edges
while the generator exited 0 with a shrunken graph.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
SPEC = importlib.util.spec_from_file_location(
    "generate_dependency_graph", SCRIPTS / "dependency_analysis" / "generate_dependency_graph.py")
GDG = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(GDG)


class DependencyGraphUnreadableTests(unittest.TestCase):
    def test_non_utf8_source_raises(self):
        with tempfile.TemporaryDirectory() as directory:
            bad = Path(directory) / "Bad.lean"
            bad.write_bytes(b"import ArkLib.Foo\n\xff")
            with self.assertRaises(UnicodeDecodeError):
                GDG.parse_imports(str(bad))

    def test_missing_source_raises(self):
        with tempfile.TemporaryDirectory() as directory:
            with self.assertRaises(OSError):
                GDG.parse_imports(str(Path(directory) / "Missing.lean"))


if __name__ == "__main__":
    unittest.main()
