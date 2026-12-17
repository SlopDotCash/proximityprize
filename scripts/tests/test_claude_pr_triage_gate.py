"""The deterministic protected-path gate in claude-pr-triage.yml.

The workflow header (and .github/claude/README.md) promise that changes to
.github/, docs/research/proximity-gap/DISPROOF_LOG.md, CLAUDE.md, AGENTS.md,
lean-toolchain, lakefile*, .gitmodules, and the pinned ArkLib inventory are
never auto-merged, enforced by a bash gate independent of the model.  These
tests extract the gate's grep pattern(s) and the changed-files jq filter from
the workflow itself, so they fail if the gate drifts from that promise.
"""

import json
import re
import shutil
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WORKFLOW = ROOT / ".github" / "workflows" / "claude-pr-triage.yml"


def gate_patterns():
    text = WORKFLOW.read_text()
    # The workflow separately checks the SHA with grep. Only the two
    # changed-files gates determine which paths may be merged.
    pattern = r"grep -Eq '([^']+)'\s+" r'"\$WORKDIR/changed_files\.txt"'
    return re.findall(pattern, text)


def changed_files_filter():
    text = WORKFLOW.read_text()
    match = re.search(r"--jq '([^']+)' \\\n\s*> \"\$WORKDIR/changed_files\.txt\"", text)
    assert match, "changed-files jq filter not found in workflow"
    return match.group(1)


def blocked(pattern, paths):
    proc = subprocess.run(
        ["grep", "-Eq", pattern],
        input="\n".join(paths) + "\n",
        capture_output=True,
        text=True,
    )
    return proc.returncode == 0


class ProtectedPathGateTest(unittest.TestCase):
    def test_both_merge_paths_use_the_same_gate(self):
        patterns = gate_patterns()
        # auto_merge gate + research-verdict merge gate.
        self.assertEqual(len(patterns), 2)
        self.assertEqual(patterns[0], patterns[1])

    def test_documented_protected_paths_are_blocked(self):
        pattern = gate_patterns()[0]
        for path in [
            ".github/workflows/ci.yml",
            "docs/research/proximity-gap/DISPROOF_LOG.md",
            "CLAUDE.md",
            "AGENTS.md",
            "docs/research/proximity-gap/CLAUDE.md",
            "docs/research/proximity-gap/AGENTS.md",
            "lean-toolchain",
            "lakefile.toml",
            "lakefile.lean",
            ".gitmodules",
            "scripts/arklib-upstream.json",
        ]:
            with self.subTest(path=path):
                self.assertTrue(blocked(pattern, ["docs/ordinary.md", path]))

    def test_ordinary_and_lookalike_paths_pass(self):
        pattern = gate_patterns()[0]
        for path in [
            "docs/research/proximity-gap/notes.md",
            "docs/research/proximity-gap/DISPROOF_LOG.md.bak",
            "docs/myCLAUDE.md",
            "docs/CLAUDE.md.txt",
            "ArkLib/Data/CodingTheory/ProximityGap/Basic.lean",
        ]:
            with self.subTest(path=path):
                self.assertFalse(blocked(pattern, [path]))

    @unittest.skipUnless(shutil.which("jq"), "jq not available")
    def test_renamed_away_protected_file_is_listed(self):
        # The files API reports a rename under the new name, with the old
        # name in previous_filename; the gate must see both, or renaming a
        # protected file out of its protected path slips past it.
        payload = [
            {
                "filename": "docs/ci.yml",
                "previous_filename": ".github/workflows/ci.yml",
                "status": "renamed",
            },
            {"filename": "docs/ordinary.md", "status": "modified"},
        ]
        proc = subprocess.run(
            ["jq", "-r", changed_files_filter()],
            input=json.dumps(payload),
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(
            proc.stdout.splitlines(),
            ["docs/ci.yml", ".github/workflows/ci.yml", "docs/ordinary.md"],
        )


if __name__ == "__main__":
    unittest.main()
