"""A nested registry mutation must not publish stale rows under HEAD.

prepare-research read only top-level literal assignments/appends and
refused other top-level mutations, but `if True: RECORDS = [...]` (or a
nested append) was silently ignored: the published rows were the stale
top-level ones, stamped with a HEAD whose registry says otherwise.
"""
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[2]
          / "website" / "deltastar-paper" / "scripts" / "prepare-research.py")


class NestedMutationTests(unittest.TestCase):
    def run_prepare(self, registry_text: str):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        site = root / "website" / "deltastar-paper"
        (site / "scripts").mkdir(parents=True)
        (root / "scripts" / "probes").mkdir(parents=True)
        shutil.copyfile(SCRIPT, site / "scripts" / "prepare-research.py")
        (root / "scripts" / "probes" / "hdd_certificates.py").write_text(
            registry_text, encoding="utf-8")
        env = {"GIT_CONFIG_NOSYSTEM": "1", "HOME": str(root),
               "PATH": "/usr/bin:/bin:/usr/local/bin"}
        def git(*args):
            result = subprocess.run(["git", *args], cwd=root, env=env,
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
        git("init", "-q", "-b", "main")
        git("add", ".")
        git("-c", "user.name=Test", "-c", "user.email=test@example.com",
            "commit", "-qm", "fixture")
        result = subprocess.run(
            [sys.executable, str(site / "scripts" / "prepare-research.py")],
            cwd=root, env=env, capture_output=True, text=True)
        return result, site / "data" / "research.json"

    BASE = (
        "NEXP = 18\n"
        "RECORDS = [(2, 1, 1, 0, 0, 1000), (4, 1, 1, 0, 0, 2000),"
        " (8, 1, 1, 0, 0, 3000), (16, 1, 1, 0, 0, 4000)]\n"
        "RECORDS_LOOSE = []\n")

    def test_nested_reassignment_refused(self):
        result, output = self.run_prepare(
            self.BASE + "if True:\n"
            "    RECORDS = [(2, 1, 1, 0, 0, 999), (4, 1, 1, 0, 0, 2000),"
            " (8, 1, 1, 0, 0, 3000), (16, 1, 1, 0, 0, 4000)]\n")
        self.assertNotEqual(result.returncode, 0,
                            result.stdout + result.stderr)
        self.assertNotIn("Traceback", result.stderr)
        self.assertIn("Unsupported nested certificate registry mutation", result.stderr)
        self.assertFalse(output.exists())

    def test_unmodified_registry_succeeds(self):
        result, output = self.run_prepare(self.BASE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(output.exists())

    def test_nested_unpack_and_inline_store_refused(self):
        for mutation in ("if True:\n    RECORDS, other = [], 1\n",
                         "if (RECORDS := []):\n    pass\n",
                         "for NEXP in [20]:\n    pass\n"):
            with self.subTest(mutation=mutation):
                result, output = self.run_prepare(self.BASE + mutation)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("Unsupported nested certificate registry mutation", result.stderr)
                self.assertFalse(output.exists())

    def test_nested_subscript_mutation_refused(self):
        for mutation in ("RECORDS[0][5] = 999\n",
                         "del RECORDS[0][5]\n",
                         "RECORDS[0][5] += 1\n",
                         "row = RECORDS[0]\nrow[5] = 999\n"):
            with self.subTest(mutation=mutation.strip()):
                result, output = self.run_prepare(self.BASE + mutation)
                self.assertNotEqual(result.returncode, 0,
                                    result.stdout + result.stderr)
                self.assertNotIn("Traceback", result.stderr)
                self.assertIn("Unsupported", result.stderr)
                self.assertFalse(output.exists())

    def test_nested_append_refused(self):
        result, output = self.run_prepare(
            self.BASE + "for _ in [1]:\n"
            "    RECORDS.append((2, 1, 1, 0, 0, 999))\n")
        self.assertNotEqual(result.returncode, 0,
                            result.stdout + result.stderr)
        self.assertNotIn("Traceback", result.stderr)
        self.assertIn("Unsupported nested certificate registry mutation", result.stderr)
        self.assertFalse(output.exists())


if __name__ == "__main__":
    unittest.main()
