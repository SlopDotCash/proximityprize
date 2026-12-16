"""A match/except rebinding must not replace the registry unseen.

``case [RECORDS]:`` and ``except E as RECORDS:``
rebind a registry name without a plain store, so the literal reader
published the pre-rebinding rows under HEAD. Read-only spellings that
bind other names stay allowed.
"""
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[2]
          / "website" / "deltastar-paper" / "scripts" / "prepare-research.py")


class RebindingTests(unittest.TestCase):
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

    def test_registry_rebindings_refused(self):
        rebindings = (
            "match [[2, 1, 1, 0, 0, 999]]:\n    case [*RECORDS]:\n        pass\n",
            "match [[2, 1, 1, 0, 0, 999]]:\n    case [RECORDS]:\n        pass\n",
            "match {'rows': []}:\n    case {**RECORDS}:\n        pass\n",
            "try:\n    raise ValueError\nexcept ValueError as RECORDS:\n    pass\n",
            "match [17]:\n    case [NEXP]:\n        pass\n",
        )
        for rebinding in rebindings:
            with self.subTest(rebinding=rebinding):
                result, output = self.run_prepare(self.BASE + rebinding)
                self.assertNotEqual(result.returncode, 0,
                                    result.stdout + result.stderr)
                self.assertNotIn("Traceback", result.stderr)
                self.assertIn(
                    "Unsupported nested certificate registry mutation",
                    result.stderr)
                self.assertFalse(output.exists())

    def test_other_names_stay_allowed(self):
        result, output = self.run_prepare(
            self.BASE
            + "(snapshot := len(RECORDS))\n"
            + "match [snapshot]:\n    case [count]:\n        pass\n"
            + "try:\n    raise ValueError\nexcept ValueError as error:\n    pass\n")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue(output.exists())


if __name__ == "__main__":
    unittest.main()
