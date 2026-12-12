"""copy-mine must not half-publish when a destination is unwritable.

Every source was read and every destination validated before writing, but
writability was only discovered while writing each file in turn: with
``public/skill.md`` read-only, ``mission.md`` was already overwritten with
the new copy before the run failed, leaving ``public/`` holding a mix of
old and new onboarding files.
"""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import unittest


SCRIPT = (Path(__file__).resolve().parents[2]
          / "website/deltastar-paper/scripts/copy-mine.mjs")
SOURCES = [
    ("docs/contributing/agent-workflows/MISSION.md", "mission\n"),
    ("docs/contributing/agent-workflows/claude/proximity-prize/SKILL.md",
     "skill\n"),
    ("docs/contributing/agent-workflows/codex/AGENTS.md", "codex\n"),
]


class CopyMineUnwritableDestinationTests(unittest.TestCase):
    def test_unwritable_destination_publishes_nothing(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            scripts = root / "website/deltastar-paper/scripts"
            scripts.mkdir(parents=True)
            shutil.copyfile(SCRIPT, scripts / "copy-mine.mjs")
            for relative, text in SOURCES:
                path = root / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            public = root / "website/deltastar-paper/public"
            public.mkdir(parents=True)
            (public / "mission.md").write_text("old mission\n",
                                               encoding="utf-8")
            skill = public / "skill.md"
            skill.write_text("old skill\n", encoding="utf-8")
            skill.chmod(0o444)
            # Root ignores the read-only bit, so drop privileges for the
            # child when possible; a non-root runner is blocked by the
            # bit directly. Either way skill.md cannot be opened to write,
            # while mission.md (world-writable) can.
            (public / "mission.md").chmod(0o666)
            for path in [root, *root.rglob("*")]:
                if path.is_dir():
                    path.chmod(0o777)
            drop = (lambda: os.setuid(65534)) if os.geteuid() == 0 else None
            result = subprocess.run(
                ["node", str(scripts / "copy-mine.mjs")],
                capture_output=True, text=True, preexec_fn=drop)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertEqual((public / "mission.md").read_text(
                encoding="utf-8"), "old mission\n")
            self.assertFalse((public / "codex.md").exists())

            (public / "mission.md").unlink()
            result = subprocess.run(
                ["node", str(scripts / "copy-mine.mjs")],
                capture_output=True, text=True, preexec_fn=drop)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse((public / "mission.md").exists())


if __name__ == "__main__":
    unittest.main()
