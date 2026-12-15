"""A missing or malformed lake-manifest is a named refusal."""
import importlib.util
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-kernel-bypass.py"
spec = importlib.util.spec_from_file_location("check_kernel_bypass", SCRIPT)
check_kernel_bypass = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check_kernel_bypass)


class MalformedManifestTests(unittest.TestCase):
    def run_with(self, content):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        if content is not None:
            (root / "lake-manifest.json").write_text(content, encoding="utf-8")
        original = check_kernel_bypass.ROOT
        check_kernel_bypass.ROOT = root
        self.addCleanup(setattr, check_kernel_bypass, "ROOT", original)
        with self.assertRaises(SystemExit) as caught:
            check_kernel_bypass.polyfun_scripts()
        return str(caught.exception)

    def test_missing_and_corrupt_manifest_are_named(self):
        for content in (None, "{not json",
                        '{"packagesDir": "a", "packagesDir": "b"}'):
            message = self.run_with(content)
            self.assertIn("lake-manifest.json", message)

    def test_valid_manifest_keeps_the_fetch_hint(self):
        message = self.run_with('{"packagesDir": ".lake/packages"}')
        self.assertIn("lake env true", message)


if __name__ == "__main__":
    unittest.main()
