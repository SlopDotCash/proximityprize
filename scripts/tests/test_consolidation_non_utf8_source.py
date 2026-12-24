"""A non-UTF-8 local source must fail consolidation, not traceback.

``check`` read every local source (and the umbrella) with bare
``read_text()``: one stray non-UTF-8 byte in a comment raised
UnicodeDecodeError out of the check, hiding every other consolidation
result behind a traceback instead of naming the file in the error
list the check exists to return.
"""
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPT_DIR = Path(__file__).resolve().parents[1] / "integration"
sys.path.insert(0, str(SCRIPT_DIR))
spec = importlib.util.spec_from_file_location(
    "check_consolidation_non_utf8", SCRIPT_DIR / "check_consolidation.py")
consolidation = importlib.util.module_from_spec(spec)
spec.loader.exec_module(consolidation)


class NonUtf8SourceTests(unittest.TestCase):
    def test_non_utf8_source_is_an_error_not_a_crash(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps({"revision": "a" * 40,
                            "files": ["ArkLib/Base.lean"]}),
                encoding="utf-8")
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Base.lean").write_bytes(
                b"import ArkLib.Base\n-- stray byte: \xff\n")
            (root / "ArkLib.lean").write_text(
                "import ArkLib.Base\n", encoding="utf-8")
            with patch.object(consolidation, "ROOT", root), \
                    patch.object(consolidation, "pinned_blobs",
                                 return_value={"ArkLib/Base.lean": "0" * 40}):
                errors, _counts = consolidation.check()
            self.assertTrue(
                any("Cannot read local source ArkLib/Base.lean" in error
                    for error in errors), errors)


if __name__ == "__main__":
    unittest.main()
