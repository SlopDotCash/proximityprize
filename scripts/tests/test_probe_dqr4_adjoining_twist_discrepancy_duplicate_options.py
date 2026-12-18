"""probe_dqr4_adjoining_twist_discrepancy must refuse duplicate/abbreviated options.

Plain argparse ``store`` is last-wins, so a repeated option silently
re-aimed the probe at the second value and dropped the first, and an
abbreviated long option was accepted as the full spelling.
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

_SCRIPT = Path(__file__).resolve().parents[1] / "probes" / "probe_dqr4_adjoining_twist_discrepancy.py"
_spec = importlib.util.spec_from_file_location("probe_dqr4_adjoining_twist_discrepancy", _SCRIPT)
probe = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(probe)


class DuplicateOptionsTests(unittest.TestCase):
    def run_main(self, argv):
        stderr = io.StringIO()
        with mock.patch.object(sys, "argv", ["probe_dqr4_adjoining_twist_discrepancy.py"] + argv):
            with contextlib.redirect_stderr(stderr), contextlib.redirect_stdout(
                io.StringIO()
            ):
                try:
                    code = probe.main()
                except SystemExit as error:
                    code = error.code
        return code, stderr.getvalue()

    def test_duplicate_options_are_refused(self):
        for argv in [['--max-n', '8', '--max-n', '16'], ['--primes', '257', '--primes', '12289']]:
            code, err = self.run_main(list(argv))
            self.assertEqual(code, 2, argv)
            self.assertIn("may only be given once", err)

    def test_abbreviated_option_is_refused(self):
        code, err = self.run_main(['--max', '8'])
        self.assertEqual(code, 2)
        self.assertIn("unrecognized arguments", err)


if __name__ == "__main__":
    unittest.main()
