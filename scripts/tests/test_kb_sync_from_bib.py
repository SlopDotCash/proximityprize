"""Bibliography export accepts a --bib file outside the repository.

A --bib file outside the repo must not crash build_payload; one inside the
repository keeps its repo-relative source path.
"""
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
sync = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sync)
sync_from_bib = sync

BIB = "@misc{doe2026, author = {Doe, Jane}, title = {A Paper}, year = {2026}}\n"
CLI_BIB = "@misc{doe2020, author={Doe, Jane}, title={A Title}, year={2020}}\n"


class BuildPayload(unittest.TestCase):
    def test_bib_outside_repo_keeps_its_path_as_label(self):
        with tempfile.TemporaryDirectory() as directory:
            bib = Path(directory) / "refs.bib"
            bib.write_text(BIB, encoding="utf-8")
            payload = sync.build_payload(bib)
            self.assertEqual(payload["count"], 1)
            self.assertEqual(payload["source_bib"], bib.as_posix())

    def test_bib_inside_repo_stays_repo_relative(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            bib = root / "website" / "references.bib"
            bib.parent.mkdir(parents=True)
            bib.write_text(BIB, encoding="utf-8")
            original = sync.REPO_ROOT
            sync.REPO_ROOT = root
            try:
                payload = sync.build_payload(bib)
            finally:
                sync.REPO_ROOT = original
            self.assertEqual(payload["source_bib"], "website/references.bib")


class ExternalBib(unittest.TestCase):
    def test_cli_exports_a_bib_outside_the_repo(self):
        with tempfile.TemporaryDirectory() as directory:
            bib = Path(directory) / "refs.bib"
            bib.write_text(CLI_BIB, encoding="utf-8")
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

    def test_abbreviated_long_options_are_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            bib = Path(directory) / "refs.bib"
            bib.write_text(CLI_BIB, encoding="utf-8")
            output = Path(directory) / "references.json"
            result = subprocess.run(
                [sys.executable, str(KB / "sync_from_bib.py"),
                 "--bi", str(bib), "--out", str(output)],
                capture_output=True, text=True)
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertFalse(output.exists())

    def test_in_repo_bib_keeps_its_relative_source_path(self):
        payload = sync_from_bib.build_payload(sync_from_bib.DEFAULT_BIB_PATH)
        self.assertEqual(
            payload["source_bib"], "website/blueprint/src/references.bib")
        self.assertGreater(payload["count"], 0)


if __name__ == "__main__":
    unittest.main()
