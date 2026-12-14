import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
AUDIT = Path(__file__).resolve().parents[1] / "proximity_prize_cleanroom_audit.py"
spec = importlib.util.spec_from_file_location("cleanroom_quoted_module", AUDIT)
audit = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = audit
spec.loader.exec_module(audit)


class QuotedModulePathTests(unittest.TestCase):
    def test_dotted_quoted_component_names_one_file(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "Foo.Bar.lean").write_text(
                "theorem x : True := trivial\n", encoding="utf-8")
            entry = audit.Entry(
                "active", "ArkLib.«Foo.Bar»", "x", "True", (), 1)
            self.assertEqual(audit.missing_local_modules([entry], root), [])

    def test_plain_module_still_resolves(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "Foo.lean").write_text(
                "theorem x : True := trivial\n", encoding="utf-8")
            entry = audit.Entry("active", "ArkLib.Foo", "x", "True", (), 1)
            self.assertEqual(audit.missing_local_modules([entry], root), [])


if __name__ == "__main__":
    unittest.main()
