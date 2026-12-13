import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[2]
          / "website" / "deltastar-paper" / "scripts" / "prepare-research.py")


class RegistryEscapeTests(unittest.TestCase):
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

    def test_registry_escape_refused(self):
        escapes = (
            "alias = RECORDS\nalias.append((2, 1, 1, 0, 0, 999))\n",
            "pair = (RECORDS, 1)\npair[0].append((2, 1, 1, 0, 0, 999))\n",
            "def add(rows):\n    rows.append((2, 1, 1, 0, 0, 999))\n"
            "add(RECORDS)\n",
            "def get():\n    return RECORDS\n"
            "get().append((2, 1, 1, 0, 0, 999))\n",
            "def RECORDS():\n    pass\n",
            "from collections import OrderedDict as RECORDS\n",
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
