"""A shallow copy of the registry still aliases its rows.

``alias = RECORDS + []`` (or ``RECORDS * 1``, or ``[row for row in
RECORDS]``) creates a new outer list, so the direct-alias guard missed
it, but the row objects are shared: ``alias[0][5] = 999`` mutated a list
row after the literal reader read it, and prepare-research published the
stale agreement stamped with HEAD on a success exit.
"""
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[2]
          / "website" / "deltastar-paper" / "scripts" / "prepare-research.py")


class AliasCopyTests(unittest.TestCase):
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
        "RECORDS = [[2, 1, 1, 0, 0, 1000], [4, 1, 1, 0, 0, 2000],"
        " [8, 1, 1, 0, 0, 3000], [16, 1, 1, 0, 0, 4000]]\n"
        "RECORDS_LOOSE = []\n")

    def test_shallow_copy_alias_refused(self):
        escapes = (
            "alias = RECORDS + []\nalias[0][5] = 999\n",
            "alias = [] + RECORDS\nalias[0][5] = 999\n",
            "alias = RECORDS * 1\nalias[0][5] = 999\n",
            "alias = [row for row in RECORDS]\nalias[0][5] = 999\n",
            "alias = [row for rows in [RECORDS] for row in rows]\n"
            "alias[0][5] = 999\n",
        )
        for escape in escapes:
            with self.subTest(escape=escape):
                result, output = self.run_prepare(self.BASE + escape)
                self.assertNotEqual(result.returncode, 0,
                                    result.stdout + result.stderr)
                self.assertNotIn("Traceback", result.stderr)
                self.assertIn(
                    "Unsupported nested certificate registry mutation",
                    result.stderr)
                self.assertFalse(output.exists())

    def test_unmodified_registry_succeeds(self):
        result, output = self.run_prepare(self.BASE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(output.exists())


if __name__ == "__main__":
    unittest.main()
