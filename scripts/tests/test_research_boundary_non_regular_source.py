import contextlib
import importlib.util
import io
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location(
    "check_research_boundary", SCRIPTS / "check-research-boundary.py")
boundary = importlib.util.module_from_spec(spec)
spec.loader.exec_module(boundary)


class NonRegularSource(unittest.TestCase):
    def run_main(self, root):
        fake = root / "scripts" / "check-research-boundary.py"
        fake.parent.mkdir(exist_ok=True)
        fake.touch()
        out = io.StringIO()
        with mock.patch.object(boundary, "__file__", str(fake)):
            with contextlib.redirect_stdout(out):
                code = boundary.main([])
        return code, out.getvalue()

    def test_fifo_source_is_named_not_read(self):
        if not hasattr(os, "mkfifo"):
            self.skipTest("no mkfifo")
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            os.mkfifo(root / "ArkLib" / "Foo.lean")
            (root / "ArkLib" / "Bar.lean").write_text(
                "theorem bar : True := trivial\n", encoding="utf-8")
            code, out = self.run_main(root)
            self.assertEqual(code, 1)
            self.assertIn("ArkLib/Foo.lean", out)
            self.assertIn("not a regular file", out)

    def test_regular_research_import_still_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "Foo.lean").write_text(
                "import ArkLib.Research.Bar\n", encoding="utf-8")
            code, out = self.run_main(root)
            self.assertEqual(code, 1)
            self.assertIn("forbidden import ArkLib.Research.Bar", out)


if __name__ == "__main__":
    unittest.main()
