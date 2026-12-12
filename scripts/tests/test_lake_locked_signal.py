"""lake-locked.sh must stop on SIGINT/SIGTERM, not release and carry on.

The wrapper trapped ``EXIT INT TERM`` with a handler that only released
the locks and returned. Bash resumes after a signal handler returns, so a
SIGTERM sent while the wrapper waited for a machine build slot released
the per-checkout lock, was otherwise ignored, and the wrapper then ran
lake holding no checkout lock at all -- the unserialized race the wrapper
exists to prevent.
"""

import os
from pathlib import Path
import shutil
import signal
import subprocess
import tempfile
import time
import unittest

WRAPPER = Path(__file__).resolve().parents[1] / "lake-locked.sh"


@unittest.skipUnless(hasattr(signal, "SIGTERM"), "POSIX signals required")
class SignalWhileWaitingForSlot(unittest.TestCase):
    def run_case(self, sig, expected_status):
        with tempfile.TemporaryDirectory(prefix="lake-lock-signal-") as tmp:
            root = Path(tmp)
            checkout = root / "checkout"
            checkout.mkdir()
            subprocess.run(["git", "init", "-q", str(checkout)], check=True)
            binaries = root / "bin"
            binaries.mkdir()
            fake_lake = binaries / "lake"
            fake_lake.write_text('#!/bin/sh\ntouch "$FAKE_LAKE_RAN"\n',
                                 encoding="utf-8")
            fake_lake.chmod(0o755)
            # Occupy the only machine slot with a live owner so the wrapper
            # holds the checkout lock while it waits for a slot.
            slots = root / "slots"
            slot = slots / "slot-1"
            slot.mkdir(parents=True)
            (slot / "owner").write_text(f"{os.getpid()} test holder\n",
                                        encoding="utf-8")
            (slot / "heartbeat").write_text(str(int(time.time())),
                                            encoding="utf-8")
            env = {
                **os.environ,
                "PATH": str(binaries) + os.pathsep + os.environ["PATH"],
                "FAKE_LAKE_RAN": str(root / "lake-ran"),
                "LAKE_LOCKED_DISABLE": "0",
                "LAKE_LOCKED_SLOTS": "1",
                "LAKE_LOCKED_SLOT_DIR": str(slots),
            }
            process = subprocess.Popen(
                ["bash", str(WRAPPER), "--version"], cwd=checkout, env=env,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            lock = checkout / ".lake" / "agent-build.lock"
            try:
                deadline = time.monotonic() + 15
                while not (lock / "owner").exists():
                    self.assertLess(time.monotonic(), deadline,
                                    "wrapper never took the checkout lock")
                    self.assertIsNone(process.poll())
                    time.sleep(0.05)
                # Signal only the wrapper, as a supervisor/timeout would.
                process.send_signal(sig)
                # The trap may be deferred until the slot-wait sleep ends.
                status = process.wait(timeout=20)
                self.assertEqual(status, expected_status)
                self.assertFalse(lock.exists(), "checkout lock not released")
                # Even once a slot frees, the signalled wrapper is gone:
                # lake must never have run without the checkout lock.
                shutil.rmtree(slot)
                time.sleep(0.2)
                self.assertFalse((root / "lake-ran").exists(),
                                 "lake ran after the wrapper was signalled")
            finally:
                if process.poll() is None:
                    process.kill()
                    process.wait(timeout=10)
                if process.stdout:
                    process.stdout.close()

    def test_sigterm_while_waiting_for_slot_stops_wrapper(self):
        self.run_case(signal.SIGTERM, 143)

    def test_sigint_while_waiting_for_slot_stops_wrapper(self):
        self.run_case(signal.SIGINT, 130)


if __name__ == "__main__":
    unittest.main()
