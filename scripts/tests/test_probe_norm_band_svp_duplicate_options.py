"""probe_norm_band_svp must refuse duplicate/abbreviated options and flags.

Plain argparse ``store`` is last-wins, so ``--nu 4 --nu 5`` silently ran
the ``nu=5`` case and dropped the first; a duplicated ``--check-bch`` was
accepted and ``--ch`` abbreviated ``--check-bch``.
"""
import contextlib
import importlib.util
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

_SCRIPT = Path(__file__).resolve().parents[1] / "probes" / "probe_norm_band_svp.py"
_spec = importlib.util.spec_from_file_location("probe_norm_band_svp", _SCRIPT)
probe = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(probe)

_BASE = ["--nu", "4", "--bits", "16"]


class DuplicateOptionsTests(unittest.TestCase):
    def run_main(self, argv):
        stderr = io.StringIO()
        with mock.patch.object(sys, "argv", ["probe_norm_band_svp.py"] + argv):
            with contextlib.redirect_stderr(stderr), \
                    contextlib.redirect_stdout(io.StringIO()):
                try:
                    code = probe.main()
                except SystemExit as error:
                    code = error.code
        return code, stderr.getvalue()

    def test_duplicate_options_and_flag_are_refused(self):
        for argv in (
            _BASE + ["--nu", "5"],
            _BASE + ["--bits", "20"],
            _BASE + ["--seed", "1", "--seed", "2"],
            _BASE + ["--W", "2", "--W", "3"],
            _BASE + ["--check-bch", "--check-bch"],
        ):
            code, err = self.run_main(argv)
            self.assertEqual(code, 2, argv)
            self.assertIn("may only be given once", err)

    def test_abbreviated_option_is_refused(self):
        code, err = self.run_main(_BASE + ["--ch"])
        self.assertEqual(code, 2)
        self.assertIn("unrecognized arguments", err)

    def test_single_spelling_still_parses(self):
        with mock.patch.object(probe, "check_bch") as check:
            code, _ = self.run_main(_BASE + ["--check-bch"])
        self.assertIsNone(code)
        args = check.call_args.args[0]
        self.assertEqual((args.nu, args.bits, args.check_bch), (4, 16, True))


if __name__ == "__main__":
    unittest.main()
