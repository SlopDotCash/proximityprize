"""prepare-research must not write research.json through a linked output.

With ``data/research.json`` left as a symlink or hard link, generation
overwrote the link target with the research rows; left as a directory
(or ``data`` as a file) it crashed with a traceback. The output is
refused cleanly before writing, as copy-mine already refuses its
destinations.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPT = (Path(__file__).resolve().parents[2]
          / "website/deltastar-paper/scripts/prepare-research.py")
REGISTRY = """NEXP = 18
RECORDS = [
    (2, 12, 128, 102, 205, 173563),
    (4, 8, 96, 120, 154, 113400),
    (8, 8, 128, 160, 205, 73389),
    (16, 6, 128, 102, 205, 50264),
]
RECORDS_LOOSE = []
"""


class SquattedOutputTests(unittest.TestCase):
    def run_prepare(self, squat):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        site_scripts = root / "website/deltastar-paper/scripts"
        site_scripts.mkdir(parents=True)
        shutil.copyfile(SCRIPT, site_scripts / "prepare-research.py")
        registry_path = root / "scripts/probes/hdd_certificates.py"
        registry_path.parent.mkdir(parents=True)
        registry_path.write_text(REGISTRY)
        data = root / "website/deltastar-paper/data"
        victim = root / "victim.txt"
        victim.write_text("original\n")
        if squat == "data-file":
            data.parent.mkdir(parents=True, exist_ok=True)
            data.write_text("not a directory\n")
        else:
            data.mkdir(parents=True)
            output = data / "research.json"
            if squat == "symlink":
                output.symlink_to(victim)
            elif squat == "hardlink":
                os.link(victim, output)
            elif squat == "directory":
                output.mkdir()
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        subprocess.run(["git", "add", "-A"], cwd=root, check=True)
        subprocess.run(
            ["git", "-c", "user.name=Test", "-c", "user.email=test@example.com",
             "commit", "-qm", "fixture"], cwd=root, check=True)
        result = subprocess.run(
            ["python3", str(site_scripts / "prepare-research.py")],
            capture_output=True, text=True)
        return result, victim

    def test_linked_or_squatted_output_is_refused(self):
        for squat in ("symlink", "hardlink", "directory", "data-file"):
            with self.subTest(squat=squat):
                result, victim = self.run_prepare(squat)
                self.assertNotEqual(result.returncode, 0,
                                    result.stdout + result.stderr)
                self.assertNotIn("Traceback", result.stderr)
                self.assertEqual(victim.read_text(), "original\n")


if __name__ == "__main__":
    unittest.main()
