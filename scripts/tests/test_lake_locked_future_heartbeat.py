import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest

WRAPPER = Path(__file__).resolve().parents[1] / "lake-locked.sh"


class FutureHeartbeatTests(unittest.TestCase):
    def run_wrapper(self, heartbeat):
        with tempfile.TemporaryDirectory(prefix="lake-lock-future-") as tmp:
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
            dead = subprocess.Popen([sys.executable, "-c", "pass"])
            dead.wait()
            lock = checkout / ".lake" / "agent-build.lock"
            lock.mkdir(parents=True)
            (lock / "owner").write_text(f"{dead.pid} dead holder\n",
                                        encoding="utf-8")
            (lock / "heartbeat").write_text(heartbeat, encoding="utf-8")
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

    def test_dead_owner_with_future_heartbeat_is_reclaimed(self):
        result, ran, lock_exists = self.run_wrapper(
            str(int(time.time()) + 100000))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue(ran)
        self.assertFalse(lock_exists)

    def test_dead_owner_with_corrupt_heartbeat_is_reclaimed(self):
        result, ran, lock_exists = self.run_wrapper("not-a-timestamp")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue(ran)
        self.assertFalse(lock_exists)


if __name__ == "__main__":
    unittest.main()
