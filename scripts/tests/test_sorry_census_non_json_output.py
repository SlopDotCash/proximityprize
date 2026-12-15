"""The sorry census is JSON; a non-JSON --out path is refused."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "sorry_census.py"


class SorryCensusNonJsonOutputTests(unittest.TestCase):
    def run_census(self, root, out):
        (root / "ArkLib").mkdir(exist_ok=True)
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--root", str(root),
             "--baseline", str(root / "missing-baseline.json"),
             "--out", str(out)], capture_output=True, text=True)

    def test_non_json_output_is_refused_and_kept(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("notes.md", "data.txt", "census",
                         "census.json.gz", "Foo.lean"):
                out = root / name
                out.write_text("keep me\n", encoding="utf-8")
                result = self.run_census(root, out)
                self.assertNotEqual(result.returncode, 0, name)
                self.assertEqual(out.read_text(encoding="utf-8"),
                                 "keep me\n", name)

    def test_json_output_still_writes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("census.json", "census.JSON"):
                out = root / name
                result = self.run_census(root, out)
                self.assertEqual(result.returncode, 0,
                                 result.stdout + result.stderr)
                self.assertIn('"summary"', out.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
