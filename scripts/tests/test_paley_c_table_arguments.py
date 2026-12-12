"""Argument validation for the Paley C-table probe.

Every requested n must be validated before any scan starts: validating
inside the run loop meant ``128 7`` finished the expensive n=128 scan
and printed a partial table before rejecting 7, ``--help`` died with an
int() traceback, and ``1_6``/``+16`` were silently read as 16.

The probe imports numpy/sympy at module level and sympy is not in
scripts/requirements-validation.txt, so stub both before loading it;
parse_ns itself is pure.
"""

import importlib.util
import io
import sys
import types
import unittest
from contextlib import redirect_stderr
from pathlib import Path

PROBE = Path(__file__).resolve().parents[1] / "probes" / "probe_paley_C_table.py"


def import_paley_probe():
    """Load the probe, stubbing numpy/sympy only while it imports.

    Stubs are removed afterwards so later tests calling
    ``importlib.util.find_spec`` on these names are unaffected.
    """
    stubs = {}
    if importlib.util.find_spec("numpy") is None:
        np_stub = types.ModuleType("numpy")
        np_stub.ndarray = object  # only the annotation is evaluated at import
        stubs["numpy"] = np_stub
    if importlib.util.find_spec("sympy") is None:
        sympy_stub = types.ModuleType("sympy")
        sympy_stub.isprime = lambda p: True
        sympy_stub.primitive_root = lambda p: None
        stubs["sympy"] = sympy_stub
    sys.modules.update(stubs)
    try:
        spec = importlib.util.spec_from_file_location("probe_paley_C_table_args", PROBE)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        return module
    finally:
        for name in stubs:
            del sys.modules[name]


paley = import_paley_probe()

class PaleyArgumentTests(unittest.TestCase):
    def test_valid_arguments(self):
        self.assertEqual(paley.parse_ns([]), [8, 16, 32, 64, 128])
        self.assertEqual(paley.parse_ns(["256"]), [256])
        self.assertEqual(paley.parse_ns(["8", "16"]), [8, 16])

    def test_invalid_arguments_refused_before_any_scan(self):
        for args in (["128", "7"], ["--help"], ["1_6"], ["+16"], ["016"],
                     ["8", "8"], ["4"], ["512"], ["0"], ["-8"], [""],
                     ["9" * 5000]):
            with self.subTest(args=args):
                err = io.StringIO()
                with redirect_stderr(err), self.assertRaises(SystemExit) as ctx:
                    paley.parse_ns(args)
                self.assertEqual(ctx.exception.code, 2)
                self.assertIn("usage:", err.getvalue())


if __name__ == "__main__":
    unittest.main()
