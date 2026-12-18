"""extract_downstream_extensions must refuse duplicate options.

Plain argparse ``store`` is last-wins, so a repeated ``--root`` (or
``--downstream-ref``/``--upstream-ref``/``--mapping``/``--audit``/
``--output-dir``) silently dropped the first value and re-aimed the
run -- including ``--prune-exact``, which edits current source -- at
the second. Repeated ``--self-test``/``--prune-exact`` flags were
accepted too.
"""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/integration/extract_downstream_extensions.py"


class DuplicateOptionsTests(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=ROOT)

    def test_duplicate_options_are_refused(self):
        for args in (
                ("--root", "/a", "--root", "/b"),
                ("--downstream-ref", "a", "--downstream-ref", "b"),
                ("--upstream-ref", "a", "--upstream-ref", "b"),
                ("--mapping", "a.json", "--mapping", "b.json"),
                ("--audit", "a.json", "--audit", "b.json"),
                ("--output-dir", "a", "--output-dir", "b"),
                ("--self-test", "--self-test"),
                ("--prune-exact", "--prune-exact"),
        ):
            with self.subTest(args=args):
                result = self.run_script(*args)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertIn("may only be given once", result.stderr)

    def test_single_self_test_and_help_still_work(self):
        result = self.run_script("--self-test")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("self-tests passed", result.stdout)
        self.assertEqual(self.run_script("--help").returncode, 0)


if __name__ == "__main__":
    unittest.main()
