"""The source-trust inventory is JSON; a non-JSON --json path is refused."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "source-trust-audit.py"


class SourceTrustNonJsonOutputTests(unittest.TestCase):
    def run_audit(self, root, out):
        subprocess.run(["git", "init", "-q", str(root)], check=True,
                       capture_output=True, text=True)
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--json", str(out)],
            cwd=root, capture_output=True, text=True)

    def test_non_json_output_is_refused_and_kept(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("notes.md", "data.txt", "inventory",
                         "inventory.json.gz", "Foo.lean"):
                out = root / name
                out.write_text("keep me\n", encoding="utf-8")
                result = self.run_audit(root, out)
                self.assertNotEqual(result.returncode, 0, name)
                self.assertEqual(out.read_text(encoding="utf-8"),
                                 "keep me\n", name)

    def test_json_output_still_writes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("inventory.json", "inventory.JSON"):
                out = root / name
                result = self.run_audit(root, out)
                self.assertEqual(result.returncode, 0,
                                 result.stdout + result.stderr)
                self.assertIn('"occurrences"',
                              out.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
