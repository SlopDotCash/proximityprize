"""A loop variable over the registry must not publish stale rows under HEAD.

prepare-research refused aliasing assignments (`row = RECORDS[0]`), but a
for/comprehension variable binds the same row alias with no assignment:
`for row in RECORDS: row[5] = 999` mutated the registry while the literal
reader published the stale top-level rows, stamped with a HEAD whose
registry says otherwise. A default argument binds the alias the same way.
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
    "RECORDS = [(2, 1, 1, 0, 0, 1000), (4, 1, 1, 0, 0, 2000),"
    " (8, 1, 1, 0, 0, 3000), (16, 1, 1, 0, 0, 4000)]\n"
    "RECORDS_LOOSE = []\n")


class LoopAliasTests(unittest.TestCase):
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

    def test_loop_alias_mutations_refused(self):
        for mutation in (
                "for row in RECORDS:\n    row[5] = 999\n",
                "[row.__setitem__(5, 999) for row in RECORDS]\n",
                "def tweak(row=RECORDS[0]):\n    row[5] = 999\n",
                "tweak = lambda rows=RECORDS: rows.clear()\n"):
            with self.subTest(mutation=mutation.strip()):
                result, output = self.run_prepare(BASE + mutation)
                self.assertNotEqual(result.returncode, 0,
                                    result.stdout + result.stderr)
                self.assertNotIn("Traceback", result.stderr)
                self.assertIn("Unsupported nested certificate registry mutation",
                              result.stderr)
                self.assertFalse(output.exists())

    def test_tuple_unpacking_loop_succeeds(self):
        # The registry's own reporting loops unpack row fields read-only;
        # only a whole-row alias binding is refused.
        result, output = self.run_prepare(
            BASE + "for (rate, d, m, smax, jcap, agreement) in RECORDS:\n"
            "    pass\n")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(output.exists())

    def test_unmodified_registry_succeeds(self):
        result, output = self.run_prepare(BASE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(output.exists())


if __name__ == "__main__":
    unittest.main()
