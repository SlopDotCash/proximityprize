"""probe_locator_cubic_matrix must refuse duplicate --jobs/--sparse.

Plain argparse ``store`` is last-wins, so ``--jobs 2 --jobs 4`` silently
ran with 4 workers, and ``--sparse --sparse`` was accepted as one flag
even though the sparse replay is single-process.
"""
import contextlib
import importlib.util
import io
import sys
import types
import unittest
from pathlib import Path
from unittest import mock

# Stub the sibling probe module; only argument parsing is under test.
_stub = types.ModuleType("probe_locator_annihilator")
_stub.cubic = _stub.direct = _stub.grid = lambda *a, **k: None
sys.modules.setdefault("probe_locator_annihilator", _stub)

_SCRIPT = (Path(__file__).resolve().parents[1] / "probes"
           / "probe_locator_cubic_matrix.py")
_spec = importlib.util.spec_from_file_location(
    "probe_locator_cubic_matrix", _SCRIPT)
probe = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(probe)


class DuplicateOptionsTests(unittest.TestCase):
    def run_main(self, argv):
        stderr = io.StringIO()
        with mock.patch.object(sys, "argv",
                               ["probe_locator_cubic_matrix.py"] + argv):
            with contextlib.redirect_stderr(stderr), \
                    contextlib.redirect_stdout(io.StringIO()):
                try:
                    code = probe.main()
                except SystemExit as error:
                    code = error.code
        return code, stderr.getvalue()

    def test_duplicate_options_are_refused(self):
        for argv in (
            ["--jobs", "2", "--jobs", "4"],
            ["--sparse", "--sparse"],
        ):
            code, err = self.run_main(argv)
            self.assertEqual(code, 2, argv)
            self.assertIn("may only be given once", err)


if __name__ == "__main__":
    unittest.main()
