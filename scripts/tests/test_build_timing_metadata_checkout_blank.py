"""A blank BUILD_TIMING_CHECKOUT_SHA must fall back to the checkout.

``_checkout_sha`` returned any truthy supplied value, so a
whitespace-only CI variable (``" "``) suppressed the
``git rev-parse HEAD`` fallback the empty string takes, and
``_optional_sha`` then normalised it to ``None`` -- the artifact lost
its checkout attribution instead of recording the checked-out commit.
"""
import os
import sys
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_timing_metadata
from build_timing_metadata import _checkout_sha

HEAD = "b" * 40


def fake_git(*args, **kwargs):
    return mock.Mock(stdout=HEAD + "\n")


class CheckoutBlankTests(unittest.TestCase):
    def checkout(self, supplied):
        env = {} if supplied is None else {"BUILD_TIMING_CHECKOUT_SHA": supplied}
        with mock.patch.dict(os.environ, env, clear=True), \
                mock.patch.object(build_timing_metadata.subprocess, "run",
                                  side_effect=fake_git) as run:
            return _checkout_sha(), run

    def test_absent_or_blank_falls_back_to_git(self):
        for supplied in (None, "", " ", "  \n\t"):
            with self.subTest(supplied=supplied):
                sha, run = self.checkout(supplied)
                self.assertEqual(sha, HEAD)
                run.assert_called_once()

    def test_supplied_sha_wins_without_git(self):
        for supplied in ("a" * 40, " " + "a" * 40 + " \n"):
            with self.subTest(supplied=supplied):
                sha, run = self.checkout(supplied)
                self.assertEqual(sha, "a" * 40)
                run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
