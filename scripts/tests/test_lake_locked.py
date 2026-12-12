#!/usr/bin/env python3
"""Exercise checkout-lock heartbeats without using Lean or real machine slots."""

import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import unittest

WRAPPER = Path(os.environ.get(
    "LAKE_WRAPPER_UNDER_TEST", Path(__file__).resolve().parents[1] / "lake-locked.sh"
)).resolve()


def eventually(predicate, timeout=20):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if predicate():
            return
        time.sleep(0.1)
    raise AssertionError("Timed out waiting for test process state")


@unittest.skipUnless(
    hasattr(os, "killpg") and hasattr(signal, "SIGSTOP"),
    "lake-locked test requires POSIX process groups (os.killpg) and signal.SIGSTOP",
)
class WaitingCheckoutHeartbeat(unittest.TestCase):
    def test_waiting_checkout_stays_owned_and_serialized(self):
        with tempfile.TemporaryDirectory(prefix="lake-lock-test-") as tmp:
            root = Path(tmp)
            checkout = root / "checkout"
            checkout.mkdir()
            subprocess.run(["git", "init", "-q", str(checkout)], check=True)
            binaries = root / "bin"
            binaries.mkdir()
            fake_lake = binaries / "lake"
            fake_lake.write_text('''#!/usr/bin/env python3
import os
from pathlib import Path
import sys
import time
root = Path(os.environ["FAKE_LAKE_STATE"])
role = sys.argv[-1]
if role.endswith(":shared"):
    # The wrapper links the source-policy plugins before each build; answer at once.
    sys.exit(0)
active = root / "active"
try:
    active.mkdir()
except FileExistsError:
    (root / "overlap").touch()
    sys.exit(2)
(root / (role + ".started")).touch()
while not (root / (role + ".release")).exists():
    time.sleep(0.1)
active.rmdir()
''', encoding="utf-8")
            fake_lake.chmod(0o755)
            slots = root / "slots"
            occupied = [slots / "slot-1", slots / "slot-2"]
            for slot in occupied:
                slot.mkdir(parents=True)
                (slot / "owner").write_text(f"{os.getpid()} test holder\n", encoding="utf-8")
            stop_holder = threading.Event()

            def refresh_holder():
                while not stop_holder.is_set():
                    for slot in occupied:
                        pending = slot / "heartbeat.test"
                        pending.write_text(str(int(time.time())), encoding="utf-8")
                        pending.replace(slot / "heartbeat")
                    stop_holder.wait(0.2)

            holder = threading.Thread(target=refresh_holder)
            holder.start()
            env = {
                **os.environ,
                "PATH": str(binaries) + os.pathsep + os.environ["PATH"],
                "FAKE_LAKE_STATE": str(root),
                "LAKE_LOCKED_DISABLE": "0",
                "LAKE_LOCKED_SLOTS": "2",
                "LAKE_LOCKED_SLOT_DIR": str(slots),
                "LAKE_LOCKED_STALE_SECS": "2",
                "LAKE_LOCKED_HEARTBEAT_SECS": "1",
                "LAKE_LOCKED_TIMEOUT_SECS": "30",
            }
            processes = []
            logs = []

            def launch(role):
                log = (root / (role + ".log")).open("w")
                logs.append(log)
                process = subprocess.Popen(
                    ["bash", str(WRAPPER), "build", role], cwd=checkout, env=env,
                    stdout=log, stderr=subprocess.STDOUT, start_new_session=True,
                )
                processes.append(process)
                return process

            lock = checkout / ".lake" / "agent-build.lock"
            try:
                first = launch("first")
                eventually(lambda: (lock / "owner").exists())
                self.assertEqual(int((lock / "owner").read_text(encoding="utf-8").split()[0]), first.pid)
                initial_heartbeat = int((lock / "heartbeat").read_text(encoding="utf-8"))
                # Wait longer than the stale threshold while every machine slot is occupied.
                time.sleep(4)
                self.assertIsNone(first.poll())
                self.assertFalse((root / "first.started").exists())
                eventually(lambda: int((lock / "heartbeat").read_text(encoding="utf-8")) > initial_heartbeat)
                second = launch("second")
                time.sleep(1)
                self.assertEqual(int((lock / "owner").read_text(encoding="utf-8").split()[0]), first.pid)
                stop_holder.set()
                holder.join()
                for slot in occupied:
                    shutil.rmtree(slot)
                eventually(lambda: (root / "first.started").exists())
                # Pause the owner and its heartbeat beyond both stale and poll periods.
                os.killpg(first.pid, signal.SIGSTOP)
                time.sleep(7)
                self.assertFalse((root / "second.started").exists())
                self.assertEqual(int((lock / "owner").read_text(encoding="utf-8").split()[0]), first.pid)
                os.killpg(first.pid, signal.SIGCONT)
                (root / "first.release").touch()
                self.assertEqual(first.wait(timeout=15), 0)
                eventually(lambda: (root / "second.started").exists())
                (root / "second.release").touch()
                self.assertEqual(second.wait(timeout=15), 0)
                self.assertFalse((root / "overlap").exists())
                self.assertFalse(lock.exists())
                self.assertTrue(all(not slot.exists() for slot in occupied))
            finally:
                stop_holder.set()
                holder.join()
                for process in processes:
                    if process.poll() is not None:
                        continue
                    try:
                        os.killpg(process.pid, signal.SIGCONT)
                        os.killpg(process.pid, signal.SIGTERM)
                    except ProcessLookupError:
                        pass
                    if process.poll() is None:
                        process.wait(timeout=10)
                for log in logs:
                    log.close()


class InvalidKnobs(unittest.TestCase):
    def test_non_positive_integer_knobs_fail_fast(self):
        # A malformed knob must not hang the wrapper (SLOTS=0 makes the slot
        # loop spin forever while holding the checkout lock) or spin the
        # heartbeat loop (HEARTBEAT_SECS=0/abc makes `sleep` return at once).
        cases = [
            ("LAKE_LOCKED_SLOTS", "0"),
            ("LAKE_LOCKED_SLOTS", "abc"),
            ("LAKE_LOCKED_STALE_SECS", "abc"),
            ("LAKE_LOCKED_HEARTBEAT_SECS", "0"),
            ("LAKE_LOCKED_TIMEOUT_SECS", "-1"),
            # Leading zeros are rejected, not read as octal (010 would be 8).
            ("LAKE_LOCKED_SLOTS", "010"),
            # Beyond signed-64-bit bash arithmetic the slot loop bound
            # wraps non-positive and spins holding the checkout lock.
            ("LAKE_LOCKED_SLOTS", "9223372036854775808"),
            ("LAKE_LOCKED_SLOTS", "18446744073709551616"),
            ("LAKE_LOCKED_TIMEOUT_SECS", "1000000000"),
        ]
        with tempfile.TemporaryDirectory(prefix="lake-lock-knobs-") as tmp:
            root = Path(tmp)
            checkout = root / "checkout"
            checkout.mkdir()
            subprocess.run(["git", "init", "-q", str(checkout)], check=True)
            binaries = root / "bin"
            binaries.mkdir()
            fake_lake = binaries / "lake"
            fake_lake.write_text("#!/bin/sh\ntouch \"$FAKE_LAKE_RAN\"\n", encoding="utf-8")
            fake_lake.chmod(0o755)
            for knob, value in cases:
                with self.subTest(knob=knob, value=value):
                    ran = root / "lake-ran"
                    ran.unlink(missing_ok=True)
                    env = {
                        **os.environ,
                        "PATH": str(binaries) + os.pathsep + os.environ["PATH"],
                        "FAKE_LAKE_RAN": str(ran),
                        "LAKE_LOCKED_DISABLE": "0",
                        "LAKE_LOCKED_SLOT_DIR": str(root / "slots"),
                        knob: value,
                    }
                    log = (root / "wrapper.log").open("w")
                    process = subprocess.Popen(
                        ["bash", str(WRAPPER), "--version"], cwd=checkout, env=env,
                        stdout=log, stderr=subprocess.STDOUT, start_new_session=True,
                    )
                    try:
                        status = process.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        os.killpg(process.pid, signal.SIGKILL)
                        process.wait()
                        self.fail(f"{knob}={value} hung instead of failing fast")
                    finally:
                        log.close()
                    self.assertNotEqual(status, 0)
                    self.assertIn(knob, (root / "wrapper.log").read_text(encoding="utf-8"))
                    self.assertFalse(ran.exists(), "lake ran despite the invalid knob")
                    self.assertFalse((checkout / ".lake" / "agent-build.lock").exists())

    def test_huge_slots_value_does_not_stall_when_slot_free(self):
        # A huge but valid SLOTS must not stall slot acquisition when slot-1
        # is free: expanding `seq 1 "$SLOTS"` materialises the whole list
        # before the first iteration, while holding the checkout lock.
        with tempfile.TemporaryDirectory(prefix="lake-lock-huge-slots-") as tmp:
            root = Path(tmp)
            checkout = root / "checkout"
            checkout.mkdir()
            subprocess.run(["git", "init", "-q", str(checkout)], check=True)
            binaries = root / "bin"
            binaries.mkdir()
            fake_lake = binaries / "lake"
            fake_lake.write_text("#!/bin/sh\ntouch \"$FAKE_LAKE_RAN\"\n", encoding="utf-8")
            fake_lake.chmod(0o755)
            ran = root / "lake-ran"
            env = {
                **os.environ,
                "PATH": str(binaries) + os.pathsep + os.environ["PATH"],
                "FAKE_LAKE_RAN": str(ran),
                "LAKE_LOCKED_DISABLE": "0",
                "LAKE_LOCKED_SLOT_DIR": str(root / "slots"),
                "LAKE_LOCKED_SLOTS": "100000000",
            }
            log = (root / "wrapper.log").open("w")
            process = subprocess.Popen(
                ["bash", str(WRAPPER), "--version"], cwd=checkout, env=env,
                stdout=log, stderr=subprocess.STDOUT, start_new_session=True,
            )
            try:
                status = process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
                self.fail("SLOTS=100000000 stalled instead of taking free slot-1")
            finally:
                log.close()
            self.assertEqual(status, 0, (root / "wrapper.log").read_text(encoding="utf-8"))
            self.assertTrue(ran.exists(), "lake did not run")


@unittest.skipUnless(
    hasattr(os, "killpg") and hasattr(signal, "SIGKILL"),
    "lake-locked test requires POSIX process groups (os.killpg) and signal.SIGKILL",
)
class KilledOwnerHeartbeat(unittest.TestCase):
    def test_heartbeat_stops_when_the_owner_is_killed(self):
        # SIGKILL to the wrapper alone (an OOM kill, a crashed agent shell)
        # cannot run the EXIT trap. The heartbeat worker must notice that its
        # owner is gone and stop refreshing the lock; otherwise the orphaned
        # worker keeps the heartbeat fresh forever, the lock never goes stale,
        # and every later invocation waits out the full timeout instead of
        # reclaiming the dead owner's lock.
        with tempfile.TemporaryDirectory(prefix="lake-lock-test-") as tmp:
            root = Path(tmp)
            checkout = root / "checkout"
            checkout.mkdir()
            subprocess.run(["git", "init", "-q", str(checkout)], check=True)
            binaries = root / "bin"
            binaries.mkdir()
            fake_lake = binaries / "lake"
            fake_lake.write_text('''#!/usr/bin/env python3
import os
from pathlib import Path
import sys
import time
root = Path(os.environ["FAKE_LAKE_STATE"])
role = sys.argv[-1]
if role.endswith(":shared"):
    sys.exit(0)
(root / (role + ".started")).touch()
while not (root / (role + ".release")).exists():
    time.sleep(0.1)
''', encoding="utf-8")
            fake_lake.chmod(0o755)
            env = {
                **os.environ,
                "PATH": str(binaries) + os.pathsep + os.environ["PATH"],
                "FAKE_LAKE_STATE": str(root),
                "LAKE_LOCKED_DISABLE": "0",
                "LAKE_LOCKED_SLOTS": "1",
                "LAKE_LOCKED_SLOT_DIR": str(root / "slots"),
                "LAKE_LOCKED_STALE_SECS": "2",
                "LAKE_LOCKED_HEARTBEAT_SECS": "1",
                "LAKE_LOCKED_TIMEOUT_SECS": "30",
            }
            processes = []

            def launch(role):
                process = subprocess.Popen(
                    ["bash", str(WRAPPER), "build", role], cwd=checkout, env=env,
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                    start_new_session=True,
                )
                processes.append(process)
                return process

            lock = checkout / ".lake" / "agent-build.lock"
            try:
                first = launch("first")
                eventually(lambda: (root / "first.started").exists())
                self.assertEqual(
                    int((lock / "owner").read_text(encoding="utf-8").split()[0]), first.pid)
                # Kill only the wrapper, not its process group: the heartbeat
                # worker and the lake child survive as orphans.
                os.kill(first.pid, signal.SIGKILL)
                first.wait(timeout=10)
                (root / "first.release").touch()
                # Give the worker a full heartbeat cycle to notice, then the
                # heartbeat must stop advancing so the lock can go stale.
                time.sleep(2.5)
                heartbeat = int((lock / "heartbeat").read_text(encoding="utf-8"))
                time.sleep(2.2)
                self.assertEqual(
                    int((lock / "heartbeat").read_text(encoding="utf-8")), heartbeat,
                    "heartbeat kept advancing after the lock owner was killed")
                # A later invocation reclaims the dead owner's lock and runs.
                second = launch("second")
                eventually(lambda: (root / "second.started").exists())
                (root / "second.release").touch()
                self.assertEqual(second.wait(timeout=15), 0)
                self.assertFalse(lock.exists())
            finally:
                for process in processes:
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except (ProcessLookupError, PermissionError):
                        pass
                    if process.poll() is None:
                        process.wait(timeout=10)


class NonDirectoryLockPath(unittest.TestCase):
    def run_with_blocked_path(self, block):
        # A lock/slot path occupied by a regular file can never be released
        # or go stale. The checkout-lock wait used to busy-spin on it (the
        # `[[ -d ]] || continue` retry never reaches the timeout check), and
        # the slot wait slept on it forever, both without running lake.
        with tempfile.TemporaryDirectory(prefix="lake-lock-file-") as tmp:
            root = Path(tmp)
            checkout = root / "checkout"
            checkout.mkdir()
            subprocess.run(["git", "init", "-q", str(checkout)], check=True)
            binaries = root / "bin"
            binaries.mkdir()
            fake_lake = binaries / "lake"
            fake_lake.write_text("#!/bin/sh\ntouch \"$FAKE_LAKE_RAN\"\n", encoding="utf-8")
            fake_lake.chmod(0o755)
            blocked = block(root, checkout)
            env = {
                **os.environ,
                "PATH": str(binaries) + os.pathsep + os.environ["PATH"],
                "FAKE_LAKE_RAN": str(root / "lake-ran"),
                "LAKE_LOCKED_DISABLE": "0",
                "LAKE_LOCKED_SLOTS": "1",
                "LAKE_LOCKED_SLOT_DIR": str(root / "slots"),
                "LAKE_LOCKED_TIMEOUT_SECS": "30",
            }
            log = (root / "wrapper.log").open("w")
            process = subprocess.Popen(
                ["bash", str(WRAPPER), "--version"], cwd=checkout, env=env,
                stdout=log, stderr=subprocess.STDOUT, start_new_session=True,
            )
            try:
                status = process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
                self.fail("non-directory lock path hung instead of failing fast")
            finally:
                log.close()
            self.assertEqual(status, 2, (root / "wrapper.log").read_text(encoding="utf-8"))
            self.assertIn("not a directory",
                          (root / "wrapper.log").read_text(encoding="utf-8"))
            self.assertFalse((root / "lake-ran").exists(), "lake ran despite the blocked lock")
            self.assertTrue(blocked.is_file(), "the blocking file must be left in place")

    def test_checkout_lock_as_regular_file_fails_fast(self):
        def block(root, checkout):
            lock = checkout / ".lake" / "agent-build.lock"
            lock.parent.mkdir(parents=True)
            lock.write_text("stray file\n", encoding="utf-8")
            return lock

        self.run_with_blocked_path(block)

    def test_only_slot_as_regular_file_fails_fast(self):
        def block(root, checkout):
            slot = root / "slots" / "slot-1"
            slot.parent.mkdir(parents=True)
            slot.write_text("stray file\n", encoding="utf-8")
            return slot

        self.run_with_blocked_path(block)


class SlotWaitTimeout(unittest.TestCase):
    def test_occupied_slot_times_out_instead_of_hanging(self):
        # LAKE_LOCKED_TIMEOUT_SECS bounded only the checkout-lock wait;
        # the machine-wide slot wait looped forever, holding the checkout
        # lock, when every slot was held by a live owner.
        with tempfile.TemporaryDirectory(prefix="lake-lock-slot-") as tmp:
            root = Path(tmp)
            checkout = root / "checkout"
            checkout.mkdir()
            subprocess.run(["git", "init", "-q", str(checkout)], check=True)
            binaries = root / "bin"
            binaries.mkdir()
            fake_lake = binaries / "lake"
            fake_lake.write_text("#!/bin/sh\ntouch \"$FAKE_LAKE_RAN\"\n", encoding="utf-8")
            fake_lake.chmod(0o755)
            slot = root / "slots" / "slot-1"
            slot.mkdir(parents=True)
            (slot / "owner").write_text(f"{os.getpid()} test holder\n", encoding="utf-8")
            (slot / "heartbeat").write_text(str(int(time.time())), encoding="utf-8")
            env = {
                **os.environ,
                "PATH": str(binaries) + os.pathsep + os.environ["PATH"],
                "FAKE_LAKE_RAN": str(root / "lake-ran"),
                "LAKE_LOCKED_DISABLE": "0",
                "LAKE_LOCKED_SLOTS": "1",
                "LAKE_LOCKED_SLOT_DIR": str(root / "slots"),
                "LAKE_LOCKED_HEARTBEAT_SECS": "1",
                "LAKE_LOCKED_TIMEOUT_SECS": "1",
            }
            log = (root / "wrapper.log").open("w")
            process = subprocess.Popen(
                ["bash", str(WRAPPER), "--version"], cwd=checkout, env=env,
                stdout=log, stderr=subprocess.STDOUT, start_new_session=True,
            )
            try:
                status = process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
                self.fail("slot wait hung past LAKE_LOCKED_TIMEOUT_SECS")
            finally:
                log.close()
            self.assertEqual(status, 75, (root / "wrapper.log").read_text(encoding="utf-8"))
            self.assertIn("timed out", (root / "wrapper.log").read_text(encoding="utf-8"))
            self.assertFalse((root / "lake-ran").exists(), "lake ran without a slot")
            self.assertFalse((checkout / ".lake" / "agent-build.lock").exists(),
                             "checkout lock not released on slot timeout")
            self.assertTrue(slot.is_dir(), "the holder's slot must be left in place")


class StaleLockStealRace(unittest.TestCase):
    def test_two_waiters_stealing_one_stale_lock_stay_serialized(self):
        # Both waiters pass the stale check on the same dead lock. The steal
        # must be claimed so the second waiter's removal cannot delete the
        # first waiter's fresh lock and let both run lake at once.
        with tempfile.TemporaryDirectory(prefix="lake-lock-test-") as tmp:
            root = Path(tmp)
            checkout = root / "checkout"
            checkout.mkdir()
            subprocess.run(["git", "init", "-q", str(checkout)], check=True)
            binaries = root / "bin"
            binaries.mkdir()
            fake_lake = binaries / "lake"
            fake_lake.write_text('''#!/usr/bin/env python3
import os
from pathlib import Path
import sys
import time
root = Path(os.environ["FAKE_LAKE_STATE"])
role = sys.argv[-1]
if role.endswith(":shared"):
    sys.exit(0)
active = root / "active"
try:
    active.mkdir()
except FileExistsError:
    (root / "overlap").touch()
    sys.exit(2)
(root / (role + ".started")).touch()
time.sleep(1)
active.rmdir()
''', encoding="utf-8")
            fake_lake.chmod(0o755)
            # A stale checkout lock: heartbeat long past the stale threshold
            # and an owner pid that has already exited.
            dead = subprocess.Popen([sys.executable, "-c", "pass"])
            dead.wait()
            lock = checkout / ".lake" / "agent-build.lock"
            lock.mkdir(parents=True)
            (lock / "owner").write_text(f"{dead.pid} dead holder\n", encoding="utf-8")
            (lock / "heartbeat").write_text(str(int(time.time()) - 1000), encoding="utf-8")
            env = {
                **os.environ,
                "PATH": str(binaries) + os.pathsep + os.environ["PATH"],
                "FAKE_LAKE_STATE": str(root),
                "LAKE_LOCKED_DISABLE": "0",
                "LAKE_LOCKED_SLOTS": "2",
                "LAKE_LOCKED_SLOT_DIR": str(root / "slots"),
                "LAKE_LOCKED_STALE_SECS": "2",
                "LAKE_LOCKED_HEARTBEAT_SECS": "1",
                "LAKE_LOCKED_TIMEOUT_SECS": "30",
            }
            processes = [
                subprocess.Popen(
                    ["bash", str(WRAPPER), "build", role], cwd=checkout, env=env,
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                    start_new_session=True,
                )
                for role in ("first", "second")
            ]
            try:
                for process in processes:
                    self.assertEqual(process.wait(timeout=30), 0)
            finally:
                for process in processes:
                    if process.poll() is None:
                        process.kill()
                        process.wait(timeout=10)
            self.assertTrue((root / "first.started").exists())
            self.assertTrue((root / "second.started").exists())
            self.assertFalse((root / "overlap").exists())
            self.assertFalse(lock.exists())


if __name__ == "__main__":
    unittest.main()
