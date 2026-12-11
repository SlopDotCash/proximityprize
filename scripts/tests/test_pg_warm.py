"""Exercise warm-up diagnostics without invoking Lean or taking build locks."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class WarmDiagnostics(unittest.TestCase):
    def run_warm(self, fail):
        with tempfile.TemporaryDirectory(prefix="pg-warm-test-") as directory:
            root = Path(directory)
            script = root / "pg-warm.sh"
            shutil.copy2(Path(__file__).resolve().parents[1] / "pg-warm.sh", script)
            wrapper = root / "lake-locked.sh"
            wrapper.write_text('''#!/usr/bin/env bash
echo "first compiler diagnostic"
echo "second compiler diagnostic" >&2
echo "last compiler diagnostic"
if [[ "${FAIL_WARM:-0}" == "1" ]]; then
  exit 37
fi
''')
            wrapper.chmod(0o755)
            result = subprocess.run(
                ["bash", str(script)], capture_output=True, text=True,
                env={**os.environ, "TMPDIR": str(root), "FAIL_WARM": str(int(fail))},
                check=False,
            )
            self.assertEqual(list(root.glob("pg-warm.??????")), [])
            return result

    def test_failure_preserves_full_log_status_and_omits_ready_message(self):
        result = self.run_warm(fail=True)
        self.assertEqual(result.returncode, 37)
        self.assertEqual(result.stderr.splitlines(), [
            "first compiler diagnostic", "second compiler diagnostic", "last compiler diagnostic"])
        self.assertNotIn("Done.", result.stdout)

    def test_symlink_invocation_warms_the_scripts_own_checkout(self):
        # Invoked through a symlink from another directory, pg-warm must
        # still find its sibling lake-locked.sh and run it from the
        # checkout the script lives in -- not the caller's cwd, where
        # lake-locked.sh would warm (or create .lake in) the wrong tree
        # and still report success.
        with tempfile.TemporaryDirectory(prefix="pg-warm-test-") as directory:
            root = Path(directory).resolve()
            scripts = root / "repo" / "scripts"
            scripts.mkdir(parents=True)
            shutil.copy2(Path(__file__).resolve().parents[1] / "pg-warm.sh",
                         scripts / "pg-warm.sh")
            wrapper = scripts / "lake-locked.sh"
            wrapper.write_text('#!/usr/bin/env bash\necho "WRAPPER_CWD=$(pwd)"\n')
            wrapper.chmod(0o755)
            bindir = root / "bin"
            bindir.mkdir()
            link = bindir / "pg-warm.sh"
            link.symlink_to(scripts / "pg-warm.sh")
            elsewhere = root / "elsewhere"
            elsewhere.mkdir()
            result = subprocess.run(
                ["bash", str(link)], capture_output=True, text=True,
                cwd=elsewhere, env={**os.environ, "TMPDIR": str(root)},
                check=False,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(f"WRAPPER_CWD={root / 'repo'}", result.stdout)
            self.assertIn("Done.", result.stdout)

    def test_symlinked_scripts_directory_warms_the_scripts_own_checkout(self):
        # The script itself is not a symlink, but it is invoked through a
        # symlinked scripts directory: the logical path would land in the
        # link's parent instead of the checkout root.
        with tempfile.TemporaryDirectory(prefix="pg-warm-test-") as directory:
            root = Path(directory).resolve()
            scripts = root / "repo" / "scripts"
            scripts.mkdir(parents=True)
            shutil.copy2(Path(__file__).resolve().parents[1] / "pg-warm.sh",
                         scripts / "pg-warm.sh")
            wrapper = scripts / "lake-locked.sh"
            wrapper.write_text('#!/usr/bin/env bash\necho "WRAPPER_CWD=$(pwd)"\n')
            wrapper.chmod(0o755)
            other = root / "other"
            other.mkdir()
            (other / "scripts-link").symlink_to(scripts, target_is_directory=True)
            elsewhere = root / "elsewhere"
            elsewhere.mkdir()
            result = subprocess.run(
                ["bash", str(other / "scripts-link" / "pg-warm.sh")],
                capture_output=True, text=True,
                cwd=elsewhere, env={**os.environ, "TMPDIR": str(root)},
                check=False,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(f"WRAPPER_CWD={root / 'repo'}", result.stdout)
            self.assertIn("Done.", result.stdout)

    def test_success_keeps_only_last_two_build_lines(self):
        result = self.run_warm(fail=False)
        self.assertEqual(result.returncode, 0)
        self.assertNotIn("first compiler diagnostic", result.stdout)
        self.assertIn("second compiler diagnostic\nlast compiler diagnostic\nDone.", result.stdout)
        self.assertEqual(result.stderr, "")


if __name__ == "__main__":
    unittest.main()
