import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path


class UpdateStyleExceptionsTest(unittest.TestCase):
    def test_tracked_path_with_space_reaches_lint_whole(self):
        script = Path(__file__).resolve().parents[1] / "update-style-exceptions.sh"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "scripts").mkdir()
            shutil.copy(script, root / "scripts" / "update-style-exceptions.sh")
            lint = root / "scripts" / "lint-style.py"
            lint.write_text(
                "#!/usr/bin/env python3\n"
                "import sys\n"
                "for path in sys.argv[1:]:\n"
                "    print(f\"{path} : 1 : ERR_FAKE : fixture\")\n"
                "sys.exit(1 if sys.argv[1:] else 0)\n"
            )
            lint.chmod(0o755)
            (root / "scripts" / "style-exceptions.txt").write_text("")
            spaced = root / "ArkLib" / "Research" / "ProximityGap" / "Has Space.lean"
            spaced.parent.mkdir(parents=True)
            spaced.write_text("theorem fixture : True := trivial\n")
            env = {**os.environ, "HOME": str(root)}
            subprocess.run(["git", "init", "-q"], cwd=root, env=env, check=True)
            subprocess.run(["git", "add", "."], cwd=root, env=env, check=True)

            result = subprocess.run(
                ["bash", "scripts/update-style-exceptions.sh"],
                cwd=root,
                env=env,
                capture_output=True,
                text=True,
            )

            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            baseline = (root / "scripts" / "style-exceptions.txt").read_text()
            self.assertIn(
                "ArkLib/Research/ProximityGap/Has Space.lean : 1 : ERR_FAKE",
                baseline,
            )


    def test_crashing_lint_batch_fails_closed_and_keeps_baseline(self):
        # xargs collapses a crashing batch (exit 2+) and a batch with
        # findings (exit 1) both to 123; accepting 123 let the partial
        # output of a crashed run replace the baseline, exit 0.
        script = Path(__file__).resolve().parents[1] / "update-style-exceptions.sh"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "scripts").mkdir()
            shutil.copy(script, root / "scripts" / "update-style-exceptions.sh")
            lint = root / "scripts" / "lint-style.py"
            lint.write_text(
                "#!/usr/bin/env python3\n"
                "import sys\n"
                "print('ArkLib/Research/ProximityGap/A.lean : 1 : ERR_FAKE : x')\n"
                "sys.exit(3)\n"
            )
            lint.chmod(0o755)
            (root / "scripts" / "style-exceptions.txt").write_text("OLD\n")
            target = root / "ArkLib" / "Research" / "ProximityGap" / "A.lean"
            target.parent.mkdir(parents=True)
            target.write_text("theorem fixture : True := trivial\n")
            env = {**os.environ, "HOME": str(root)}
            subprocess.run(["git", "init", "-q"], cwd=root, env=env, check=True)
            subprocess.run(["git", "add", "."], cwd=root, env=env, check=True)
            result = subprocess.run(
                ["bash", "scripts/update-style-exceptions.sh"],
                cwd=root, env=env, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(
                (root / "scripts" / "style-exceptions.txt").read_text(), "OLD\n")

    def test_lint_style_crash_exits_3_not_1(self):
        lint = Path(__file__).resolve().parents[1] / "lint-style.py"
        result = subprocess.run(
            ["python3", str(lint), "/nonexistent/NoSuchFile.lean"],
            capture_output=True, text=True)
        self.assertEqual(result.returncode, 3, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
