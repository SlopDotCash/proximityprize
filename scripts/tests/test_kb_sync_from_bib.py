"""Bibliography export accepts a --bib file outside the repository."""
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
KB = SCRIPTS / "kb"
sys.path.insert(0, str(KB))
spec = importlib.util.spec_from_file_location("sync_from_bib", KB / "sync_from_bib.py")
sync_from_bib = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sync_from_bib)

BIB = "@misc{doe2020, author={Doe, Jane}, title={A Title}, year={2020}}\n"


class ExternalBib(unittest.TestCase):
    def test_cli_exports_a_bib_outside_the_repo(self):
        with tempfile.TemporaryDirectory() as directory:
            bib = Path(directory) / "refs.bib"
            bib.write_text(BIB, encoding="utf-8")
            output = Path(directory) / "references.json"
            result = subprocess.run(
                [sys.executable, str(KB / "sync_from_bib.py"),
                 "--bib", str(bib), "--output", str(output)],
                capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            payload = json.loads(output.read_text(encoding="utf-8"))
            self.assertEqual(payload["count"], 1)
            self.assertEqual(payload["source_bib"], bib.resolve().as_posix())
            self.assertEqual(payload["entries"]["doe2020"]["title"], "A Title")

    def test_in_repo_bib_keeps_its_relative_source_path(self):
        payload = sync_from_bib.build_payload(sync_from_bib.DEFAULT_BIB_PATH)
        self.assertEqual(
            payload["source_bib"], "website/blueprint/src/references.bib")
        self.assertGreater(payload["count"], 0)


if __name__ == "__main__":
    unittest.main()
