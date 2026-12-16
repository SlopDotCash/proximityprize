"""g246 krylov degree two countermodel probe argument validation.

The probe takes no arguments but ignored any that were given: a typo'd flag ran the full probe and printed its verdict as if the requested run had happened."""
import importlib.util
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/g246_krylov_degree_two_countermodel.py"


class G246KrylovDegreeTwoCountermodelArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=300,
                              cwd=PROBE.parent)

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        self.assertIn("usage:", result.stderr)
        return result

    def test_unknown_arguments_refused(self):
        for args in [("--bogus",), ("extra",), ("--h",), ("--he",), ("--hel",)]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertEqual(result.stdout, '')

    @unittest.skipUnless(importlib.util.find_spec("sympy") is not None, "requires sympy")
    def test_valid_run_still_works(self):
        result = self.run_probe()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotEqual(result.stdout.strip(), '')


class G246KrylovDegreeTwoCountermodelAssertionsArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        import os
        import subprocess
        import sys
        import tempfile
        from pathlib import Path

        script = Path(__file__).resolve().parents[2] / "scripts/probes/g246_krylov_degree_two_countermodel.py"
        with tempfile.TemporaryDirectory() as tmp:
            args = [a.replace("{tmp}", tmp) for a in []]
            result = subprocess.run(
                [sys.executable, *['-O'], str(script), *args],
                capture_output=True, text=True, timeout=60,
                env={**os.environ, **{}},
            )
            self.assertFalse(Path(tmp, "table.txt").exists())
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn('assertions', result.stderr)


if __name__ == "__main__":
    unittest.main()
