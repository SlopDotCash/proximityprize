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
    def run_probe(self, *args, cache, roots=None):
        env = dict(os.environ, NAMECHECK_CACHE=str(cache))
        env.pop("NAMECHECK_ROOTS", None)
        if roots is not None:
            env["NAMECHECK_ROOTS"] = str(roots)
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

    def test_extra_arguments_refused_with_usage(self):
        with tempfile.TemporaryDirectory() as directory:
            result = self.run_probe(
                "a.lean", "ArkLib", "extra",
                cache=Path(directory) / "declnames.txt")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("usage:", result.stderr)
        self.assertNotIn("Traceback", result.stderr)

    def test_no_roots_refuses_to_build_empty_cache(self):
        with tempfile.TemporaryDirectory() as directory:
            cache = Path(directory) / "declnames.txt"
            lean = Path(directory) / "Sample.lean"
            lean.write_text("theorem t : Foo.knownName = rfl\n")
            result = self.run_probe(
                str(lean), cache=cache,
                roots=Path(directory) / "does-not-exist")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("no declaration roots", result.stderr)
            self.assertNotIn("Traceback", result.stderr)
            self.assertFalse(cache.exists())

    def test_builds_cache_from_fixture_roots(self):
        with tempfile.TemporaryDirectory() as directory:
            roots = Path(directory) / "roots"
            roots.mkdir()
            (roots / "Decls.lean").write_text(
                "theorem knownName : True := trivial\n")
            cache = Path(directory) / "declnames.txt"
            lean = Path(directory) / "Sample.lean"
            lean.write_text(
                "theorem t : Foo.knownName = Bar.unknownName := rfl\n")
            result = self.run_probe(str(lean), cache=cache, roots=roots)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("Bar.unknownName", result.stdout)
            self.assertNotIn("Foo.knownName", result.stdout)
            self.assertIn("knownName", cache.read_text())


if __name__ == "__main__":
    unittest.main()
