"""Argument validation for the coupled-incidence certificate probe.

Duplicate --rates repeated the compile-and-solve for that rate, and
an unwritable --output (or one naming a probe source file, which
the output hashing reads) was only discovered after solving.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/coupled_incidence.py"


class CoupledIncidenceArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, str(PROBE), *args],
                                capture_output=True, text=True, timeout=120,
                                cwd=PROBE.parent)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_arguments_refused_before_solving(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "source.py"
            source.write_text("original")
            alias = Path(directory) / "alias.json"
            alias.hardlink_to(source)
            loop = Path(directory) / "loop"
            loop.symlink_to(loop)
            for args in [("--rates", "2", "2"),
                         ("--output", str(alias)), ("--output", str(loop)),
                         ("--output", str(Path(directory) / "absent" / "x.json")),
                         ("--output", directory),
                         ("--output", str(PROBE)),
                         ("--work-dir", str(Path(directory) / "absent" / "w"))]:
                with self.subTest(args=args):
                    self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
