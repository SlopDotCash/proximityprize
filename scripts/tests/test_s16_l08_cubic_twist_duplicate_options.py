"""s16_l08_cubic_twist must refuse duplicate/abbreviated options.

Plain argparse ``store`` is last-wins, so ``--n 16 --n 64`` silently
ran the twist probe at n=64 and dropped 16; ``--c 3`` abbreviated
``--count``.
"""
import contextlib
import importlib.util
import io
import sys
import types
import unittest
from pathlib import Path
from unittest import mock

try:
    import numpy  # noqa: F401
except ImportError:  # only argument parsing is under test
    sys.modules.setdefault("numpy", types.ModuleType("numpy"))

_SCRIPT = Path(__file__).resolve().parents[1] / "probes" / "s16_l08_cubic_twist.py"
_spec = importlib.util.spec_from_file_location("s16_l08_cubic_twist", _SCRIPT)
probe = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(probe)


class DuplicateOptionsTests(unittest.TestCase):
    def run_main(self, argv):
        stderr = io.StringIO()
        with mock.patch.object(sys, "argv", ["s16_l08_cubic_twist.py"] + argv):
            with contextlib.redirect_stderr(stderr), contextlib.redirect_stdout(
                io.StringIO()
            ):
                try:
                    code = probe.main()
                except SystemExit as error:
                    code = error.code
        return code, stderr.getvalue()

    def test_duplicate_options_are_refused(self):
        for argv in (
            ["--n", "16", "--n", "64"],
            ["--lo", "100", "--lo", "200"],
            ["--count", "1", "--count", "2"],
            ["--R", "2", "--R", "3"],
        ):
            code, err = self.run_main(argv)
            self.assertEqual(code, 2, argv)
            self.assertIn("may only be given once", err)

    def test_abbreviated_option_is_refused(self):
        code, err = self.run_main(["--c", "3"])
        self.assertEqual(code, 2)
        self.assertIn("unrecognized arguments", err)


if __name__ == "__main__":
    unittest.main()
