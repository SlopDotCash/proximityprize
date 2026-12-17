"""prepare-research must validate registry values before publishing them.

A malformed registry either crashed with a traceback (a float ``NEXP``, a
short record, a non-literal assignment) or published nonsense rows (an
agreement above the code length gives a negative radius) stamped with the
source commit.
"""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


SCRIPT = (Path(__file__).resolve().parents[2]
          / "website/deltastar-paper/scripts/prepare-research.py")
BASE_RECORDS = """[
    (2, 12, 128, 102, 205, 173563),
    (4, 8, 96, 120, 154, 113400),
    (8, 8, 128, 160, 205, 73389),
    (16, 6, 128, 102, 205, 50264),
]"""


class PrepareResearchValidationTests(unittest.TestCase):
    def run_prepare(self, registry: str) -> subprocess.CompletedProcess:
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        site_scripts = root / "website/deltastar-paper/scripts"
        site_scripts.mkdir(parents=True)
        shutil.copyfile(SCRIPT, site_scripts / "prepare-research.py")
        registry_path = root / "scripts/probes/hdd_certificates.py"
        registry_path.parent.mkdir(parents=True)
        registry_path.write_text(registry)
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        subprocess.run(["git", "add", "-A"], cwd=root, check=True)
        subprocess.run(
            ["git", "-c", "user.name=Test", "-c", "user.email=test@example.com",
             "commit", "-qm", "fixture"], cwd=root, check=True)
        result = subprocess.run(
            ["python3", str(site_scripts / "prepare-research.py")],
            capture_output=True, text=True)
        result.research = None
        output = root / "website/deltastar-paper/data/research.json"
        if output.is_file():
            result.research = json.loads(output.read_text())
        return result

    def registry(self, records=BASE_RECORDS, nexp="18", loose="[]"):
        return f"NEXP = {nexp}\nRECORDS = {records}\nRECORDS_LOOSE = {loose}\n"

    def test_malformed_values_fail_without_traceback_or_output(self):
        cases = {
            "syntax error": self.registry(records="["),
            "invalid append": self.registry() + "RECORDS += 1\n",
            "float nexp": self.registry(nexp="18.0"),
            "negative nexp": self.registry(nexp="-1"),
            "records not a list": self.registry(records="{2: 173563}"),
            "short record": self.registry(
                records="[(2, 12, 128), (4, 8, 96, 120, 154, 113400),"
                        " (8, 8, 128, 160, 205, 73389),"
                        " (16, 6, 128, 102, 205, 50264)]"),
            "agreement above code length": self.registry(
                records=BASE_RECORDS.replace("173563", "999999")),
            "negative agreement": self.registry(
                records=BASE_RECORDS.replace("173563", "-1")),
            "non-literal assignment":
                "OTHER = []\nNEXP = 18\nRECORDS = OTHER\nRECORDS_LOOSE = []\n",
        }
        for name, registry in cases.items():
            with self.subTest(case=name):
                result = self.run_prepare(registry)
                self.assertNotEqual(result.returncode, 0,
                                    result.stdout + result.stderr)
                self.assertNotIn("Traceback", result.stderr)
                self.assertIsNone(result.research)

    def test_tuple_and_list_registry_is_valid(self):
        result = self.run_prepare(self.registry(loose="()"))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(len(result.research["records"]), 4)

    def test_valid_registry_still_publishes(self):
        result = self.run_prepare(self.registry())
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(len(result.research["records"]), 4)


if __name__ == "__main__":
    unittest.main()
