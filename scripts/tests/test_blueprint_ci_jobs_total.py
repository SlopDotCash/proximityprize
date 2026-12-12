"""A bogus `total_count` must not truncate the jobs pagination.

`total_count: true` passed the int check (bool is an int) and read as 1,
so a 100-job first page satisfied `len(jobs) >= total_count` and the
blueprint job on page two was never seen; a negative or missing
total_count truncated the same way instead of counting as the malformed
payload the waiter retries.
"""
import importlib.util
import json
import os
import unittest
from pathlib import Path
from unittest.mock import patch

spec = importlib.util.spec_from_file_location(
    "blueprint_ci_jobs", Path(__file__).parents[1] / "blueprint-ci.py")
blueprint_ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(blueprint_ci)


class JobsTotalTests(unittest.TestCase):
    def fetch(self, payload):
        class Response:
            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

            def read(self):
                return json.dumps(payload).encode()

        env = {"GITHUB_REPOSITORY": "o/r", "GITHUB_RUN_ID": "1",
               "GITHUB_TOKEN": "t"}
        with patch.dict(os.environ, env), patch.object(
                blueprint_ci.urllib.request, "urlopen",
                lambda request, timeout: Response()):
            return blueprint_ci.fetch_run_jobs()

    def test_bool_total_count_is_malformed(self):
        with self.assertRaises(ValueError):
            self.fetch({"total_count": True,
                        "jobs": [{"name": f"job-{i}"} for i in range(100)]})

    def test_empty_page_before_total_is_malformed(self):
        with self.assertRaises(ValueError):
            self.fetch({"total_count": 2, "jobs": []})
        self.assertEqual(self.fetch({"total_count": 0, "jobs": []}), [])

    def test_negative_total_count_is_malformed(self):
        with self.assertRaises(ValueError):
            self.fetch({"total_count": -1, "jobs": [{"name": "a"}]})

    def test_missing_total_count_is_malformed(self):
        with self.assertRaises(ValueError):
            self.fetch({"jobs": [{"name": f"job-{i}"} for i in range(100)]})

    def test_total_count_below_batch_is_malformed(self):
        with self.assertRaises(ValueError):
            self.fetch({"total_count": 1,
                        "jobs": [{"name": "a"}, {"name": "b"}]})


if __name__ == "__main__":
    unittest.main()
