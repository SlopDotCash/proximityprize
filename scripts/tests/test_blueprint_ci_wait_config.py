"""A misconfigured blueprint wait must fail fast, not poll for 45 minutes.

`wait_for_job` retried on every `KeyError` from the fetch, treating it as a
malformed API payload.  But `fetch_run_jobs` also raises `KeyError` when a
required environment variable (`GITHUB_TOKEN`, `GITHUB_REPOSITORY`,
`GITHUB_RUN_ID`) is missing — a permanent configuration error that no
amount of polling fixes, so the job burned the whole 2700-second timeout
before failing.  A payload whose `jobs` entries are not objects likewise
crashed the wait with `AttributeError` instead of being retried as the
malformed payload it is.
"""

import importlib.util
import os
import unittest
from pathlib import Path
from unittest import mock

spec = importlib.util.spec_from_file_location(
    "blueprint_ci", Path(__file__).parents[1] / "blueprint-ci.py")
blueprint_ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(blueprint_ci)


class WaitConfigTest(unittest.TestCase):
    def test_missing_env_fails_fast(self):
        env = {k: v for k, v in os.environ.items()
               if k not in ("GITHUB_TOKEN", "GITHUB_REPOSITORY", "GITHUB_RUN_ID")}
        sleeps = []
        with mock.patch.dict(os.environ, env, clear=True):
            with self.assertRaises(KeyError):
                blueprint_ci.wait_for_job(
                    "blueprint", timeout=2700, interval=15,
                    sleep=sleeps.append)
        self.assertEqual(sleeps, [])

    def test_malformed_job_entries_raise_value_error(self):
        import json as json_module

        class Response:
            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

            def read(self):
                return json_module.dumps(
                    {"total_count": 1, "jobs": ["not-a-job-object"]}).encode()

        env = {"GITHUB_REPOSITORY": "o/r", "GITHUB_RUN_ID": "1",
               "GITHUB_TOKEN": "t"}
        with mock.patch.dict(os.environ, env), \
                mock.patch.object(blueprint_ci.urllib.request, "urlopen",
                                  lambda request, timeout: Response()):
            with self.assertRaises(ValueError):
                blueprint_ci.fetch_run_jobs()


if __name__ == "__main__":
    unittest.main()
