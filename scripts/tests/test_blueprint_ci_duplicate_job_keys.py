"""Jobs payload JSON with duplicate keys is malformed, not last-wins."""
import importlib.util
import io
import os
import sys
import unittest
import urllib.request
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
SPEC = importlib.util.spec_from_file_location(
    "blueprint_ci", SCRIPTS / "blueprint-ci.py")
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class Response(io.BytesIO):
    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()


class BlueprintCIDuplicateJobKeysTests(unittest.TestCase):
    def fetch(self, payload):
        env = {
            "GITHUB_REPOSITORY": "owner/repo",
            "GITHUB_RUN_ID": "123",
            "GITHUB_TOKEN": "test-token",
        }
        with mock.patch.dict(os.environ, env):
            with mock.patch.object(
                    urllib.request, "urlopen",
                    lambda request, timeout: Response(payload.encode())):
                return MODULE.fetch_run_jobs()

    def test_duplicate_keys_are_malformed(self):
        for payload in (
            '{"total_count": 999, "total_count": 1,'
            ' "jobs": [{"name": "blueprint"}]}',
            '{"total_count": 1, "jobs": [],'
            ' "jobs": [{"name": "blueprint"}]}',
            '{"total_count": 1, "jobs":'
            ' [{"name": "other", "name": "blueprint"}]}',
        ):
            with self.subTest(payload=payload):
                with self.assertRaisesRegex(ValueError, "duplicate"):
                    self.fetch(payload)

    def test_valid_payload_still_reads(self):
        jobs = self.fetch(
            '{"total_count": 1, "jobs": [{"name": "blueprint"}]}')
        self.assertEqual(jobs, [{"name": "blueprint"}])


if __name__ == "__main__":
    unittest.main()
