"""A leading-zero owner pid is decimal, not octal.

Bash arithmetic reads a leading zero as octal, so an owner file recording
a live pid such as ``029853`` made the ``owner_pid > 0`` test error out
(``value too great for base``) and the stale-heartbeat path treated the
live owner as dead and stole its lock. The knob validation in the same
script already rejects leading zeros for exactly this reason.
"""

import os
import signal
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest

WRAPPER = Path(__file__).resolve().parents[1] / "lake-locked.sh"


def live_pid_with_octal_digit():
    if not hasattr(os, "fork"):
        raise unittest.SkipTest("requires fork")
    for _ in range(500):
        pid = os.fork()
        if pid == 0:
            time.sleep(30)
            os._exit(0)
        if any(digit in str(pid) for digit in "89"):
            return pid
        os.kill(pid, signal.SIGTERM)
        os.waitpid(pid, 0)
    raise unittest.SkipTest("no live pid containing 8 or 9 available")


class LeadingZeroOwnerTests(unittest.TestCase):
    def run_wrapper(self, owner_pid):
        with tempfile.TemporaryDirectory(prefix="lake-lock-zero-") as tmp:
            root = Path(tmp)
            checkout = root / "checkout"
            checkout.mkdir()
            subprocess.run(["git", "init", "-q", str(checkout)], check=True)
            binaries = root / "bin"
            binaries.mkdir()
            fake_lake = binaries / "lake"
            fake_lake.write_text("#!/bin/sh\ntouch \"$FAKE_LAKE_RAN\"\n",
                                 encoding="utf-8")
            fake_lake.chmod(0o755)
            lock = checkout / ".lake" / "agent-build.lock"
            lock.mkdir(parents=True)
            (lock / "owner").write_text(f"{owner_pid} holder\n", encoding="utf-8")
            (lock / "heartbeat").write_text(str(int(time.time()) - 100),
                                            encoding="utf-8")
            ran = root / "lake-ran"
            env = {
                **os.environ,
                "PATH": str(binaries) + os.pathsep + os.environ["PATH"],
                "FAKE_LAKE_RAN": str(ran),
                "LAKE_LOCKED_DISABLE": "0",
                "LAKE_LOCKED_SLOTS": "1",
                "LAKE_LOCKED_SLOT_DIR": str(root / "slots"),
                "LAKE_LOCKED_STALE_SECS": "2",
                "LAKE_LOCKED_HEARTBEAT_SECS": "1",
                "LAKE_LOCKED_TIMEOUT_SECS": "1",
            }
            result = subprocess.run(
                ["bash", str(WRAPPER), "--version"], cwd=checkout, env=env,
                capture_output=True, text=True, timeout=20)
            return result, ran.exists(), lock.exists()

    def test_live_owner_with_leading_zero_pid_is_not_stolen(self):
        sleeper = live_pid_with_octal_digit()
        try:
            result, ran, lock_exists = self.run_wrapper(f"0{sleeper}")
        finally:
            os.kill(sleeper, signal.SIGTERM)
            os.waitpid(sleeper, 0)
        self.assertEqual(result.returncode, 75, result.stdout + result.stderr)
        self.assertFalse(ran)
        self.assertTrue(lock_exists)

    def test_dead_owner_lock_is_still_reclaimed(self):
        dead = subprocess.Popen([sys.executable, "-c", "pass"])
        dead.wait()
        result, ran, lock_exists = self.run_wrapper(str(dead.pid))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue(ran)
        self.assertFalse(lock_exists)


if __name__ == "__main__":
    unittest.main()
