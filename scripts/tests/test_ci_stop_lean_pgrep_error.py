"""A pgrep failure must not be read as "no Lean worker is running".

pgrep exits 0 on a match, 1 when nothing matches, and 2/3 on its own
errors. The old ``if ! pgrep`` check treated every non-zero status as
"workers stopped", so a broken pgrep let the cache step archive a build
tree a still-running worker might be writing.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "ci-stop-lean.sh"

PGREP_STUB = """#!/usr/bin/env bash
case "$PGREP_MODE" in
  error) exit 3 ;;
  none) exit 1 ;;
  then-none)
    count_file="$(dirname "$0")/pgrep-count"
    count=0
    [ -f "$count_file" ] && count="$(cat "$count_file")"
    echo $((count + 1)) > "$count_file"
    [ "$count" -eq 0 ] && exit 0
    exit 1
    ;;
esac
exit 3
"""


@unittest.skipUnless(shutil.which("bash"), "bash is required")
class CiStopLeanPgrepErrorTests(unittest.TestCase):
    def run_script(self, mode: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as directory:
            stub_dir = Path(directory)
            for name, body in (
                ("pgrep", PGREP_STUB),
                ("pkill", "#!/usr/bin/env bash\nexit 1\n"),
                ("sleep", "#!/usr/bin/env bash\nexit 0\n"),
            ):
                stub = stub_dir / name
                stub.write_text(body, encoding="utf-8")
                stub.chmod(0o755)
            env = {
                **os.environ,
                "GITHUB_ACTIONS": "true",
                "RUNNER_ENVIRONMENT": "github-hosted",
                "RUNNER_OS": "Linux",
                "PGREP_MODE": mode,
                "PATH": f"{stub_dir}{os.pathsep}{os.environ['PATH']}",
            }
            return subprocess.run(
                ["bash", str(SCRIPT)], env=env, capture_output=True, text=True,
            )

    def test_pgrep_error_refuses_instead_of_reporting_stopped(self):
        result = self.run_script("error")
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertNotIn("stopped", result.stdout)
        self.assertIn("pgrep failed", result.stderr)

    def test_no_worker_still_reports_stopped(self):
        result = self.run_script("none")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Lean workers stopped", result.stdout)

    def test_worker_then_no_worker_still_reports_stopped(self):
        result = self.run_script("then-none")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Lean workers stopped", result.stdout)


if __name__ == "__main__":
    unittest.main()
