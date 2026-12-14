"""Argument/root handling for the audits_2026_11_28 namecheck probe."""
from concurrent.futures import ThreadPoolExecutor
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
    env.pop("NAMECHECK_ROOTS", None)
    env.pop("NAMECHECK_CACHE", None)
    env.update(env_extra)
    return subprocess.run(
        [sys.executable, str(NAMECHECK), *args],
        capture_output=True, text=True, env=env, timeout=30,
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


class NamecheckCacheTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.root = self.base / "root"
        self.root.mkdir()
        (self.root / "Decl.lean").write_text(
            "def knownName := 1\ndef anotherName := 2\n", encoding="utf-8")
        self.src = self.base / "Sample.lean"
        self.src.write_text("#check Foo.knownName\n#check Foo.missingName\n", encoding="utf-8")
        self.cache = self.base / "cache.txt"
        self.env = {"NAMECHECK_ROOTS": str(self.root), "NAMECHECK_CACHE": str(self.cache)}

    def test_override_replaces_positional_root(self):
        result = run_namecheck([self.src, self.base / "unused"], self.env)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "Foo.missingName\n")

    def test_invalid_input_or_arity_does_not_create_cache(self):
        for args, message in [
            ([], "usage:"), ([self.src, self.root, "extra"], "usage:"),
            ([self.base / "missing"], "cannot read"), ([self.root], "cannot read"),
        ]:
            with self.subTest(args=args):
                result = run_namecheck(args, self.env)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(message, result.stderr)
                self.assertNotIn("Traceback", result.stderr)
                self.assertFalse(self.cache.exists())

    def test_one_bad_root_rejected_even_with_populated_cache(self):
        self.cache.write_text("knownName", encoding="utf-8")
        self.env["NAMECHECK_ROOTS"] = os.pathsep.join([str(self.root), str(self.src)])
        result = run_namecheck([self.src], self.env)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("not a directory", result.stderr)
        self.assertEqual(result.stdout, "")
        self.assertEqual(self.cache.read_text(encoding="utf-8"), "knownName")

    def test_concurrent_runs_leave_complete_readable_cache(self):
        self.cache.touch()
        with ThreadPoolExecutor(max_workers=4) as pool:
            futures = [pool.submit(run_namecheck, [self.src], self.env) for _ in range(8)]
        for future in futures:
            result = future.result()
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout, "Foo.missingName\n")
        self.assertEqual(self.cache.read_text(encoding="utf-8"), "anotherName\nknownName")
        self.assertEqual(set(self.base.iterdir()), {self.src, self.root, self.cache})

    def test_failed_replace_cleans_sibling_temp(self):
        self.cache.mkdir()
        result = run_namecheck([self.src], self.env)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("cannot write cache", result.stderr)
        self.assertNotIn("Traceback", result.stderr)
        self.assertTrue(self.cache.is_dir())
        self.assertEqual(set(self.base.iterdir()), {self.src, self.root, self.cache})


if __name__ == "__main__":
    unittest.main()
