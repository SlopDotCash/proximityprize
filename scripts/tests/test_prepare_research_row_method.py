"""A mutating method on a registry row must not publish stale rows.

prepare-research refused subscript stores (`RECORDS[0][5] = 999`) and
aliasing assignments, but a mutating method call on a row --
`RECORDS[0].__setitem__(5, 999)` or `RECORDS[0].clear()` with list
rows -- has a Subscript base rather than a Name, so no check saw it:
the literal reader published the row it had read before the mutation,
stamped with a HEAD whose registry says otherwise.
"""
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[2]
          / "website" / "deltastar-paper" / "scripts" / "prepare-research.py")

BASE = (
    "NEXP = 18\n"
    "RECORDS = [[2, 1, 1, 0, 0, 1000], [4, 1, 1, 0, 0, 2000],"
    " [8, 1, 1, 0, 0, 3000], [16, 1, 1, 0, 0, 4000]]\n"
    "RECORDS_LOOSE = []\n")


class RowMethodMutationTests(unittest.TestCase):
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

    def test_row_method_mutations_refused(self):
        for mutation in ("RECORDS[0].__setitem__(5, 999)\n",
                         "RECORDS[0].clear()\n",
                         "RECORDS[-1].append(999)\n",
                         "if True:\n    RECORDS[1].pop()\n"):
            with self.subTest(mutation=mutation.strip()):
                result, output = self.run_prepare(BASE + mutation)
                self.assertNotEqual(result.returncode, 0,
                                    result.stdout + result.stderr)
                self.assertNotIn("Traceback", result.stderr)
                self.assertIn("Unsupported nested certificate registry mutation",
                              result.stderr)
                self.assertFalse(output.exists())

    def test_read_only_row_method_and_plain_registry_succeed(self):
        for registry in (BASE, BASE + "RECORDS[0].count(1)\n"):
            result, output = self.run_prepare(registry)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(output.exists())


if __name__ == "__main__":
    unittest.main()
