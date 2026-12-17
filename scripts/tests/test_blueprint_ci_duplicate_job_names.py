"""Duplicate blueprint job names must all succeed before publishing.

``wait_for_job`` returned the first completed job carrying the name,
so with two jobs sharing the name ``blueprint`` (a matrix or a
reused workflow) one success released the staging step while its
namesake was still running, or had already failed.
"""

import importlib.util
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "blueprint_ci", Path(__file__).parents[1] / "blueprint-ci.py")
blueprint_ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(blueprint_ci)


def wait(polls):
    iterator = iter(polls)
    calls = []

    def fetch():
        calls.append(1)
        return next(iterator)

    result = blueprint_ci.wait_for_job(
        "blueprint", fetch=fetch,
        timeout=10, interval=1, sleep=lambda seconds: None)
    return result, len(calls)


class DuplicateJobNameTests(unittest.TestCase):
    def test_waits_for_every_namesake(self):
        result, calls = wait([
            [{"name": "blueprint", "status": "completed",
              "conclusion": "success"},
             {"name": "blueprint", "status": "in_progress",
              "conclusion": None}],
            [{"name": "blueprint", "status": "completed",
              "conclusion": "success"},
             {"name": "blueprint", "status": "completed",
              "conclusion": "success"}],
        ])
        self.assertEqual(result, "success")
        self.assertEqual(calls, 2)

    def test_failed_namesake_is_reported(self):
        result, _ = wait([
            [{"name": "blueprint", "status": "completed",
              "conclusion": "success"},
             {"name": "blueprint", "status": "completed",
              "conclusion": "failure"}],
        ])
        self.assertEqual(result, "failure")

    def test_single_job_unchanged(self):
        result, _ = wait([
            [{"name": "blueprint", "status": "completed",
              "conclusion": "success"}],
        ])
        self.assertEqual(result, "success")


if __name__ == "__main__":
    unittest.main()
