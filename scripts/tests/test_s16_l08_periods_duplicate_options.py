"""s16_l08_periods must refuse duplicate/abbreviated options and flags.

Plain argparse ``store`` is last-wins, so ``--R 10 --R 30`` silently ran
at depth 30 and dropped the first; duplicated ``--validate``/``--nomodel``
were accepted and ``--val`` abbreviated ``--validate``. ``--cell`` is
append (documented repeatable in the usage) and stays repeatable.
"""
import contextlib
import importlib.util
import io
import sys
import types
import unittest
from pathlib import Path
from unittest import mock

sys.modules.setdefault("numpy", types.ModuleType("numpy"))
_sibling = types.ModuleType("s16_l08_dc_fluctuation")
_sibling.char0_energies = lambda *a, **k: None
sys.modules.setdefault("s16_l08_dc_fluctuation", _sibling)

_SCRIPT = Path(__file__).resolve().parents[1] / "probes" / "s16_l08_periods.py"
_spec = importlib.util.spec_from_file_location("s16_l08_periods", _SCRIPT)
probe = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(probe)


class DuplicateOptionsTests(unittest.TestCase):
    def run_main(self, argv):
        stderr = io.StringIO()
        with mock.patch.object(sys, "argv", ["s16_l08_periods.py"] + argv):
            with contextlib.redirect_stderr(stderr), \
                    contextlib.redirect_stdout(io.StringIO()):
                try:
                    code = probe.main()
                except SystemExit as error:
                    code = error.code
        return code, stderr.getvalue()

    def test_duplicate_options_and_flags_are_refused(self):
        for argv in (
            ["--R", "10", "--R", "30"],
            ["--jobs", "2", "--jobs", "6"],
            ["--validate", "--validate"],
            ["--nomodel", "--nomodel"],
        ):
            code, err = self.run_main(argv)
            self.assertEqual(code, 2, argv)
            self.assertIn("may only be given once", err)

    def test_abbreviated_option_is_refused(self):
        code, err = self.run_main(["--val"])
        self.assertEqual(code, 2)
        self.assertIn("unrecognized arguments", err)

    def test_single_spelling_and_append_cell_still_parse(self):
        with mock.patch.object(probe, "cell") as cell:
            code, _ = self.run_main(
                ["--cell", "64:31:1", "--cell", "64:27:1", "--R", "10"])
        self.assertIsNone(code)
        self.assertEqual(cell.call_count, 2)


if __name__ == "__main__":
    unittest.main()
