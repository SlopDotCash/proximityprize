"""Regression coverage for the site's certificate-registry reader."""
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


class PrepareResearchTests(unittest.TestCase):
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

    def test_appended_records_are_not_silently_ignored(self):
        result = self.run_prepare(
            f"NEXP = 18\nRECORDS = {BASE_RECORDS}\n"
            "RECORDS += [(2, 24, 128, 160, 282, 100000)]\n"
            "RECORDS_LOOSE = []\n")
        self.assertEqual(result.returncode, 0, result.stderr)
        rate_two = next(row for row in result.research["records"] if row["rate"] == 2)
        self.assertEqual(rate_two["agreement"], 100000)

    def test_tuple_appended_records_are_read(self):
        result = self.run_prepare(
            f"NEXP = 18\nRECORDS = {BASE_RECORDS}\n"
            "RECORDS += ((2, 24, 128, 160, 282, 100000),)\n"
            "RECORDS_LOOSE = []\n"
            "RECORDS_LOOSE += ((2, 24, 128, 160, 282, 100000),)\n")
        self.assertEqual(result.returncode, 0, result.stderr)
        rate_two = next(row for row in result.research["records"] if row["rate"] == 2)
        self.assertEqual(rate_two["agreement"], 100000)

    def test_append_and_extend_records_are_read(self):
        result = self.run_prepare(
            f"NEXP = 18\nRECORDS = {BASE_RECORDS}\n"
            "RECORDS.append((2, 24, 128, 160, 282, 100000))\n"
            "RECORDS_LOOSE = []\n"
            "RECORDS_LOOSE.extend([(4, 8, 96, 120, 154, 90000)])\n")
        self.assertEqual(result.returncode, 0, result.stderr)
        rows = {row["rate"]: row for row in result.research["records"]}
        self.assertEqual(rows[2]["agreement"], 100000)
        self.assertEqual(rows[4]["agreement"], 90000)

    def test_other_registry_mutations_are_refused(self):
        for mutation in ("RECORDS.pop()\n",
                         "RECORDS[0] = (2, 24, 128, 160, 282, 100000)\n",
                         "del RECORDS[0]\n"):
            with self.subTest(mutation=mutation.strip()):
                result = self.run_prepare(
                    f"NEXP = 18\nRECORDS = {BASE_RECORDS}\n"
                    f"{mutation}"
                    "RECORDS_LOOSE = []\n")
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("Unsupported certificate registry mutation",
                              result.stderr)
                self.assertIsNone(result.research)

    def test_annotated_assignments_are_read(self):
        result = self.run_prepare(
            f"NEXP: int = 18\nRECORDS: list = {BASE_RECORDS}\n"
            "RECORDS_LOOSE: list = []\n")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(len(result.research["records"]), 4)

    def test_missing_registry_value_is_named_without_a_traceback(self):
        result = self.run_prepare(f"NEXP = 18\nRECORDS = {BASE_RECORDS}\n")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("RECORDS_LOOSE", result.stderr)
        self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
