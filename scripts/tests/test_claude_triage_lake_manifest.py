"""The triage protected-path gate must cover lake-manifest.json.

The manifest pins every dependency's git URL and revision, so editing it is
dependency substitution -- the same class the gate already blocks for
lakefile* and .gitmodules. Both merge gates (auto_merge and the research
verdict) must refuse it, while lookalike paths still pass.
"""

import re
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WORKFLOW = ROOT / ".github" / "workflows" / "claude-pr-triage.yml"


def gate_patterns() -> list[str]:
    text = WORKFLOW.read_text()
    return re.findall(r"grep -Eq '([^']+)' \"\$WORKDIR/changed_files\.txt\"", text)


class LakeManifestGateTest(unittest.TestCase):
    def test_both_gates_block_the_manifest(self) -> None:
        patterns = gate_patterns()
        self.assertEqual(len(patterns), 2, patterns)
        self.assertEqual(patterns[0], patterns[1])
        for pattern in patterns:
            for path in ["lake-manifest.json", "lakefile.toml", ".github/workflows/ci.yml"]:
                with tempfile.TemporaryDirectory() as tmp:
                    changed = Path(tmp) / "changed_files.txt"
                    changed.write_text(path + "\n")
                    result = subprocess.run(
                        ["grep", "-Eq", pattern, str(changed)],
                        check=False,
                    )
                    self.assertEqual(result.returncode, 0, (pattern, path))

    def test_lookalikes_still_pass(self) -> None:
        pattern = gate_patterns()[0]
        for path in [
            "docs/lake-manifest.json",
            "lake-manifest.json.bak",
            "my-lake-manifest.json",
            "docs/guide.md",
        ]:
            with tempfile.TemporaryDirectory() as tmp:
                changed = Path(tmp) / "changed_files.txt"
                changed.write_text(path + "\n")
                result = subprocess.run(
                    ["grep", "-Eq", pattern, str(changed)],
                    check=False,
                )
                self.assertEqual(result.returncode, 1, (pattern, path))


if __name__ == "__main__":
    unittest.main()
