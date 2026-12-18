"""probe_tower_even_collapse must refuse duplicate/abbreviated options.

Plain argparse ``store`` is last-wins, so ``--n 16 --n 32`` silently ran
the ``n=32`` census and dropped the first; a duplicated ``--skip-c`` was
accepted and ``--pri`` abbreviated ``--primes``.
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

_SCRIPT = Path(__file__).resolve().parents[1] / "probes" / "probe_tower_even_collapse.py"
_spec = importlib.util.spec_from_file_location("probe_tower_even_collapse", _SCRIPT)
probe = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(probe)


class DuplicateOptionsTests(unittest.TestCase):
    def run_main(self, argv):
        stderr = io.StringIO()
        with mock.patch.object(sys, "argv", ["probe_tower_even_collapse.py"] + argv):
            with contextlib.redirect_stderr(stderr), \
                    contextlib.redirect_stdout(io.StringIO()):
                try:
                    code = probe.main()
                except SystemExit as error:
                    code = error.code
        return code, stderr.getvalue()

    def test_duplicate_options_and_flag_are_refused(self):
        for argv in (
            ["--n", "16", "--n", "32"],
            ["--primes", "17", "--primes", "97"],
            ["--seed", "1", "--seed", "2"],
            ["--pairs", "10", "--pairs", "20"],
            ["--skip-c", "--skip-c"],
        ):
            code, err = self.run_main(argv)
            self.assertEqual(code, 2, argv)
            self.assertIn("may only be given once", err)

    def test_abbreviated_option_is_refused(self):
        code, err = self.run_main(["--pri", "17"])
        self.assertEqual(code, 2)
        self.assertIn("unrecognized arguments", err)

    def test_single_spelling_still_parses(self):
        with mock.patch.object(probe, "part_a") as part_a, \
                mock.patch.object(probe, "part_b"), \
                mock.patch.object(probe, "part_c"):
            code, _ = self.run_main(["--primes", "17", "--n", "16", "--skip-c"])
        self.assertIsNone(code)
        self.assertEqual(part_a.call_args.args[:2], (17, 16))


if __name__ == "__main__":
    unittest.main()
