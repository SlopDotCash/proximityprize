"""Protect contact-certificate execution on macOS and stricter Unix workers."""
import subprocess
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

from scripts.probes.fourth_order_lists import worker_limit


class ContactLimitTests(unittest.TestCase):
    def test_alias_warns_without_setting_an_unrelated_limit(self):
        with patch.object(worker_limit, "resource") as r:
            r.RLIMIT_AS = r.RLIMIT_RSS = 5
            with self.assertWarnsRegex(RuntimeWarning, "aliases"):
                worker_limit.cap_address_space(4)
            r.setrlimit.assert_not_called()

    def test_inherits_the_tighter_cap(self):
        with patch.object(worker_limit, "resource") as r:
            r.RLIMIT_AS, r.RLIMIT_RSS, r.RLIM_INFINITY = 9, 5, -1
            for limits, cap in [((-1, -1), 4 << 30), ((10, 20), 10), ((30, -1), 30)]:
                with self.subTest(limits=limits):
                    r.getrlimit.return_value = limits
                    worker_limit.cap_address_space(4)
                    r.setrlimit.assert_called_with(9, (cap, cap))

    def test_real_limit_errors_are_not_suppressed(self):
        with patch.object(worker_limit, "resource") as r:
            r.RLIMIT_AS, r.RLIMIT_RSS = 9, 5
            r.getrlimit.return_value = (1, 2)
            r.setrlimit.side_effect = ValueError("rejected")
            with self.assertRaisesRegex(ValueError, "rejected"):
                worker_limit.cap_address_space(3)

    def test_quarter_worker_entry_points(self):
        # Each real resource limit stays local to its subprocess.
        root = Path(__file__).resolve().parents[2]
        for name in (
            "probe_quarter_mca_reserved", "probe_quarter_eighth_contact",
            "probe_quarter_joint_two_extension", "probe_quarter_high_tail",
        ):
            for invocation in ([f"scripts/probes/{name}.py"], ["-m", f"scripts.probes.{name}"]):
                with self.subTest(invocation=invocation):
                    result = subprocess.run(
                        [sys.executable, "-B", "-Wdefault", *invocation, "--help"],
                        cwd=root, capture_output=True, text=True, timeout=60,
                    )
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertIn("usage:", result.stdout)
                    resource = worker_limit.resource
                    if resource.RLIMIT_AS == getattr(resource, "RLIMIT_RSS", None):
                        self.assertIn("RLIMIT_AS aliases RLIMIT_RSS", result.stderr)

    def test_joint_boundary_uses_the_worker_cap(self):
        from scripts.probes import probe_joint_boundary_list as joint

        with patch.object(joint, "cap_address_space") as cap:
            if __debug__:
                joint.memory_limit()
            else:
                with self.assertRaisesRegex(ArithmeticError, "enabled assertions"):
                    joint.memory_limit()
            cap.assert_called_once_with(4)

    def test_joint_boundary_entry_points(self):
        root = Path(__file__).resolve().parents[2]
        for invocation in (
            ["scripts/probes/probe_joint_boundary_list.py"],
            ["-m", "scripts.probes.probe_joint_boundary_list"],
        ):
            with self.subTest(invocation=invocation):
                result = subprocess.run(
                    [sys.executable, "-B", *invocation, "--help"],
                    cwd=root, capture_output=True, text=True, timeout=60,
                )
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("--component", result.stdout)
