"""Argument validation for the mu256 joint-transfer probe.

A negative or unit --block was passed to the BKZ reduction (only
after field verification, compilation, and the ratio lattice), a
duplicate --shifts entry repeated an expensive shift check, and the
flint import at module top blocked argument handling where flint is
absent.
"""

import shutil
import tempfile
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu256_joint_transfer.py"


class Mu256JointTransferArguments(unittest.TestCase):
    def test_both_certificates_still_verify_without_flint(self):
        program = (
            "from pathlib import Path\n"
            "from scripts.probes import probe_mu256_joint_transfer as joint\n"
            "fields = joint.verify_fields(Path(joint.__file__).with_name('mu256_unit_logs.json'))\n"
            "assert len(fields) == 2 and len(joint.exponent_rows(joint.ORDER)) == 64\n"
        )
        result = subprocess.run([sys.executable, "-S", "-c", program], cwd=ROOT,
                                capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_bad_block_or_repeated_shift_refused_before_flint(self):
        for args in [("--block", "-1"), ("--block", "1"),
                     ("--shifts", "1", "1"),
                     ("--block", "-2", "--shifts", "3")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, "-S", str(PROBE), *args],
                    capture_output=True, text=True, timeout=30)
                self.assertNotEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)

    def test_abbreviated_long_options_refused(self):
        for args in [("--bl", "36"), ("--sh", "3"),
                     ("--b", "0"), ("--s", "3")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, "-S", str(PROBE), *args],
                    capture_output=True, text=True, timeout=30)
                self.assertNotEqual(result.returncode, 0, result.stderr)
                self.assertIn("unrecognized arguments", result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)



class Mu256JointTransferArgumentsTests(unittest.TestCase):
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
                [str(program), *['x']],
                input='', capture_output=True, text=True, timeout=60,
            )
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("usage:", result.stderr)
        self.assertNotIn("Assertion", result.stderr)


if __name__ == "__main__":
    unittest.main()

if __name__ == "__main__":
    unittest.main()
