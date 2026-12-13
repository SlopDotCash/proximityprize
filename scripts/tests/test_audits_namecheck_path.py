"""The namecheck audit tool must run from a fresh checkout.

It hardcoded one developer's /home/shaw roots and a personal /tmp
scratchpad cache path, so on any other machine it died trying to write
the cache (and a missing FILE argument died with IndexError).
"""

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/tools/namecheck.py"


class AuditsNamecheckPath(unittest.TestCase):
    def run_probe(self, *args, cache):
        env = dict(os.environ, NAMECHECK_CACHE=str(cache))
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=300, env=env,
        )

    def test_missing_argument_refused_with_usage(self):
        with tempfile.TemporaryDirectory() as directory:
            result = self.run_probe(cache=Path(directory) / "declnames.txt")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("usage:", result.stderr)
        self.assertNotIn("Traceback", result.stderr)

    def test_reports_unknown_identifier(self):
        with tempfile.TemporaryDirectory() as directory:
            cache = Path(directory) / "declnames.txt"
            cache.write_text("knownName\n")
            lean = Path(directory) / "Sample.lean"
            lean.write_text(
                "theorem t : Foo.knownName = Bar.unknownName := rfl\n")
            result = self.run_probe(str(lean), cache=cache)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Bar.unknownName", result.stdout)
        self.assertNotIn("Foo.knownName", result.stdout)


if __name__ == "__main__":
    unittest.main()
