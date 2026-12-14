"""Argument/root handling for the audits_2026_11_28 namecheck probe."""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

NAMECHECK = (
    Path(__file__).resolve().parents[1]
    / "probes" / "audits_2026_11_28" / "tools" / "namecheck.py"
)


def run_namecheck(args, env_extra):
    env = dict(os.environ)
    env.update(env_extra)
    return subprocess.run(
        [sys.executable, str(NAMECHECK), *args],
        capture_output=True, text=True, env=env,
    )


class NamecheckRootsTest(unittest.TestCase):
    def test_named_arklib_dir_that_is_missing_refuses(self):
        with tempfile.TemporaryDirectory() as d:
            src = Path(d, "Check.lean")
            src.write_text("theorem t : True := trivial\n", encoding="utf-8")
            result = run_namecheck(
                [str(src), str(Path(d, "ArkLibb"))],
                {"NAMECHECK_CACHE": str(Path(d, "cache.txt"))},
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("not a directory", result.stderr + result.stdout)

    def test_named_env_root_that_is_missing_refuses(self):
        with tempfile.TemporaryDirectory() as d:
            src = Path(d, "Check.lean")
            src.write_text("theorem t : True := trivial\n", encoding="utf-8")
            result = run_namecheck(
                [str(src)],
                {
                    "NAMECHECK_ROOTS": str(Path(d, "nope")),
                    "NAMECHECK_CACHE": str(Path(d, "cache.txt")),
                },
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("not a directory", result.stderr + result.stdout)

    def test_empty_cache_is_rebuilt_not_read_as_no_declarations(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d, "ArkLib")
            root.mkdir()
            (root / "Decl.lean").write_text(
                "theorem knownDecl : True := trivial\n", encoding="utf-8"
            )
            src = Path(d, "Check.lean")
            src.write_text(
                "theorem t : True := by exact Ns.knownDecl\n", encoding="utf-8"
            )
            cache = Path(d, "cache.txt")
            cache.write_text("", encoding="utf-8")
            result = run_namecheck(
                [str(src)],
                {
                    "NAMECHECK_ROOTS": str(root),
                    "NAMECHECK_CACHE": str(cache),
                },
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertNotIn("Ns.knownDecl", result.stdout)
            self.assertIn("knownDecl", cache.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
