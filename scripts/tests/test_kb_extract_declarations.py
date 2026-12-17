"""Declaration extraction for roots outside the repository."""

import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations  # noqa: E402


class OutsideRepoRootTests(unittest.TestCase):
    def test_root_outside_repo_is_catalogued(self):
        with tempfile.TemporaryDirectory() as tmp:
            # macOS aliases /var to /private/var. File lookup resolves
            # these aliases before returning paths to the catalog.
            root = Path(tmp).resolve() / "lean"
            root.mkdir()
            (root / "Demo.lean").write_text(
                "theorem demo : True := trivial\n", encoding="utf-8")
            payload = extract_declarations.extract_declarations([root])
        self.assertEqual(
            payload["stats"],
            {root.as_posix(): {"files": 1, "declarations": 1}},
        )
        demo = (root / "Demo.lean").as_posix()
        self.assertEqual(list(payload["files"]), [demo])
        self.assertEqual(
            payload["files"][demo]["declarations"][0]["name"], "demo")


if __name__ == "__main__":
    unittest.main()
