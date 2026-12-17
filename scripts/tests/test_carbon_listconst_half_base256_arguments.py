"""Argument validation for the carbon list-constant half base-256 probe.

The probe takes no arguments but ignored any that were given: a typo'd flag ran the full probe and printed its verdict as if the requested run had happened."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_carbon_listconst_half_base256.py"


class CarbonListconstHalfBase256Arguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120,
                              cwd=PROBE.parent)

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        self.assertIn("usage:", result.stderr)
        return result

    def test_unknown_arguments_refused(self):
        for args in [("--bogus",), ("--h",), ("--he",), ("--hel",), ("extra",)]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertEqual(result.stdout, '')

    def test_valid_run_still_works(self):
        result = self.run_probe()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('d=8 window=54843823206610483571247644858967079601381372583432505476862817216960681061500095648494520437404399503624056200450897455233185802801914628897688163165', result.stdout)


class ProbeCarbonListconstHalfBase256AssertionsArgumentsTests(unittest.TestCase):
    def test_refuses_to_run_with_assertions_disabled(self):
        import subprocess
        import sys
        from pathlib import Path

        script = Path(__file__).resolve().parents[2] / "scripts/probes/probe_carbon_listconst_half_base256.py"
        result = subprocess.run(
            [sys.executable, "-O", str(script)],
            capture_output=True, text=True, timeout=60,
        )
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertEqual(result.stdout, "")
        self.assertIn("assertions", result.stderr)

if __name__ == "__main__":
    unittest.main()
