"""Refuse unknown arguments to the fourth order lists monge planes probe."""

import shutil
import tempfile
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/monge_planes.py"


class TestMongePlanesArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        self.assertIn("usage:", result.stderr, f"args={args}")

    def test_unknown_arguments_refused(self):
        for args in [("--bogus",), ("extra",), ("--bogus", "extra")]:
            with self.subTest(args=args):
                self.assert_refused(*args)



class MongePlanesArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        compiler = next((c for c in ['c++', 'g++', 'clang++'] if shutil.which(c)), None)
        if compiler is None:
            self.skipTest("no C/C++ compiler available")
        with tempfile.TemporaryDirectory() as tmp:
            program = Path(tmp, "program")
            build = subprocess.run(
                [compiler, *['-O2', '-std=c++17'], "-o", str(program), str(SOURCE)],
                capture_output=True, text=True, timeout=180,
            )
            if build.returncode != 0 and False:
                self.skipTest("probe does not build on this target: " + build.stderr[-300:])
            self.assertEqual(build.returncode, 0, build.stdout + build.stderr)
            result = subprocess.run(
                [str(program), *['--bogus']],
                input='', capture_output=True, text=True, timeout=60,
            )
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("usage:", result.stderr)
        self.assertNotIn("Assertion", result.stderr)


if __name__ == "__main__":
    unittest.main()

if __name__ == "__main__":
    unittest.main()
