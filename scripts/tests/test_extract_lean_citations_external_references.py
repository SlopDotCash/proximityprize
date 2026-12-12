"""A --references-json outside the repo must not crash the citation map."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "kb" / "extract_lean_citations.py"


class ExternalReferencesJson(unittest.TestCase):
    def run_cli(self, extra):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            lean = root / "lean"
            lean.mkdir()
            (lean / "A.lean").write_text("theorem t : True := trivial -- [key1]\n")
            refs = root / "refs.json"
            refs.write_text(json.dumps({"entries": {"key1": {}}}))
            output = root / "out.json"
            result = subprocess.run(
                [sys.executable, str(SCRIPT), "--lean-root", str(lean),
                 "--output", str(output), *extra(refs)],
                capture_output=True, text=True)
            payload = json.loads(output.read_text()) if output.exists() else None
            return result, payload, refs

    def test_references_json_outside_repo(self):
        result, payload, refs = self.run_cli(
            lambda refs: ["--references-json", str(refs)])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(payload["reference_source"], refs.as_posix())
        self.assertEqual(payload["counts"]["keys_cited"], 1)

    def test_bib_outside_repo_when_references_json_missing(self):
        def extra(refs):
            bib = refs.parent / "refs.bib"
            bib.write_text("@article{key1, title={T}}\n")
            return ["--references-json", str(refs.parent / "missing.json"),
                    "--bib", str(bib)]
        result, payload, refs = self.run_cli(extra)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(payload["reference_source"].endswith("refs.bib"))


if __name__ == "__main__":
    unittest.main()
