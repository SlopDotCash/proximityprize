"""The declaration audit must not write its report over a source.

``--output`` pointing inside ArkLib/ overwrote the tracked Lean file
it named with the JSON report, and a missing parent directory
tracebacked only after the full audit had run.
"""
import subprocess
import tempfile
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/integration/audit_public_declarations.py"


class AuditPublicDeclarationsOutput(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result

    def test_output_over_source_refused(self):
        target = ROOT / "ArkLib" / "audit-output-must-not-exist.lean"
        result = self.assert_refused("--output", str(target))
        self.assertIn("--output", result.stderr)
        self.assertFalse(target.exists())

    def test_output_alias_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "source.lean"
            source.write_text("theorem source : True := trivial\n")
            hard = Path(directory) / "alias.json"
            hard.hardlink_to(source)
            symlink = Path(directory) / "link.json"
            symlink.symlink_to(source)
            loop = Path(directory) / "loop"
            loop.symlink_to(loop)
            for target in (hard, symlink, loop):
                with self.subTest(target=target):
                    result = self.assert_refused("--output", str(target))
                    self.assertIn("--output", result.stderr)
            self.assertEqual(source.read_text(), "theorem source : True := trivial\n")

    def test_output_missing_parent_refused(self):
        result = self.assert_refused(
            "--output", str(ROOT / "no-such-dir-xyz" / "report.json"))
        self.assertIn("--output", result.stderr)

    def test_output_directory_refused(self):
        result = self.assert_refused("--output", str(ROOT / "scripts"))
        self.assertIn("--output", result.stderr)


if __name__ == "__main__":
    unittest.main()
