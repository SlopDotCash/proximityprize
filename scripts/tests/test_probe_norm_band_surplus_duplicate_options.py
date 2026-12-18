"""probe_norm_band_surplus must refuse duplicate/abbreviated options.

Plain argparse ``store`` is last-wins, so ``--nu 3 --nu 5`` silently
swept at nu=5 and dropped 3; ``--npr 10`` abbreviated ``--nprimes``.
"""
import contextlib
import importlib.util
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

_SCRIPT = (
    Path(__file__).resolve().parents[1] / "probes" / "probe_norm_band_surplus.py"
)
_spec = importlib.util.spec_from_file_location("probe_norm_band_surplus", _SCRIPT)
probe = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(probe)


class DuplicateOptionsTests(unittest.TestCase):
    def run_main(self, argv):
        stderr = io.StringIO()
        with mock.patch.object(sys, "argv", ["probe_norm_band_surplus.py"] + argv):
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
            ["--nu", "3", "--nu", "5", "--z", "1"],
            ["--nu", "3", "--z", "1", "--z", "2"],
            ["--nu", "3", "--z", "1", "--seed", "1", "--seed", "2"],
        ):
            code, err = self.run_main(argv)
            self.assertEqual(code, 2, argv)
            self.assertIn("may only be given once", err)

    def test_abbreviated_option_is_refused(self):
        code, err = self.run_main(["--nu", "3", "--z", "1", "--npr", "10"])
        self.assertEqual(code, 2)
        self.assertIn("unrecognized arguments", err)


if __name__ == "__main__":
    unittest.main()
