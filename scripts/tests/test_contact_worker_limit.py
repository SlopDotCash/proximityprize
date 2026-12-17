"""Protect contact-certificate execution on macOS and stricter Unix workers."""
import unittest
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
