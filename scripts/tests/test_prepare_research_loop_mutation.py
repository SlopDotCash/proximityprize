"""A loop variable bound from the registry must not mutate it unseen.

``for row in RECORDS: row[5] = 999`` (and the comprehension spelling)
changes the registry after the literal reader has read it, so the rows
published under HEAD were the pre-mutation ones. Read-only loops over
the registry stay allowed.
"""
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[2]
          / "website" / "deltastar-paper" / "scripts" / "prepare-research.py")


class LoopMutationTests(unittest.TestCase):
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

    def test_loop_mutations_refused(self):
        mutations = (
            "for row in RECORDS:\n    row[5] = 999\n",
            "for rows in [RECORDS]:\n"
            "    rows.append([2, 1, 1, 0, 0, 999])\n",
            "[row.__setitem__(5, 999) for row in RECORDS]\n",
            "for row in RECORDS:\n    alias = row\n    alias[5] = 999\n",
        )
        for mutation in mutations:
            with self.subTest(mutation=mutation):
                result, output = self.run_prepare(self.BASE + mutation)
                self.assertNotEqual(result.returncode, 0,
                                    result.stdout + result.stderr)
                self.assertNotIn("Traceback", result.stderr)
                self.assertIn(
                    "Unsupported nested certificate registry mutation",
                    result.stderr)
                self.assertFalse(output.exists())

    def test_read_only_loop_succeeds(self):
        result, output = self.run_prepare(
            self.BASE
            + "for (rate, d, m, smax, jcap, agreement) in RECORDS:\n"
            + "    print(rate, agreement)\n")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(output.exists())


if __name__ == "__main__":
    unittest.main()
