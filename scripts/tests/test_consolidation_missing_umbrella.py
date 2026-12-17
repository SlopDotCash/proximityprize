import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
CHECK = Path(__file__).resolve().parents[1] / "integration" / "check_consolidation.py"
spec = importlib.util.spec_from_file_location("check_consolidation_umbrella", CHECK)
consolidation = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = consolidation
spec.loader.exec_module(consolidation)


class MissingUmbrellaTests(unittest.TestCase):
    def test_missing_arklib_lean_is_reported_not_a_crash(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            (root / "ArkLib").mkdir()
            content = b"theorem x : True := trivial\n"
            (root / "ArkLib" / "Foo.lean").write_bytes(content)
            blob = hashlib.sha1(
                b"blob " + str(len(content)).encode() + b"\0" + content
            ).hexdigest()
            (root / "scripts" / "arklib-upstream.json").write_text(json.dumps(
                {"revision": "a" * 40, "files": ["ArkLib/Foo.lean"]}))
            old_root = consolidation.ROOT
            old_pinned = consolidation.pinned_blobs
            consolidation.ROOT = root
            consolidation.pinned_blobs = lambda revision: {
                "ArkLib/Foo.lean": blob}
            try:
                errors, _counts = consolidation.check()
            finally:
                consolidation.ROOT = old_root
                consolidation.pinned_blobs = old_pinned
        self.assertIn("Missing ArkLib.lean umbrella", errors)


if __name__ == "__main__":
    unittest.main()
