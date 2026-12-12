"""The cached table's commit must be a Git SHA, not arbitrary text.

CI records ``$GITHUB_SHA`` and the timing report interpolates the
value into a Markdown link in the bot's PR comment, so a hand-edited
or corrupt cache commit such as ``aaaaaaa](https://tracker.example)``
rendered as a live link (and any ``@mention`` in it pinged) instead
of a commit reference. A non-SHA commit is a corrupt cache: no
baseline, like every other malformed envelope field.
"""

import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import module_times  # noqa: E402


def load(commit):
    payload = {"schema_version": 1, "commit": commit, "modules": {}}
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "module-times.json"
        path.write_text(json.dumps(payload), encoding="utf-8")
        return module_times.load_table(path)


class CommitShaTests(unittest.TestCase):
    def test_sha_and_absent_commit_load(self):
        self.assertIsNotNone(load("a" * 40))
        self.assertIsNotNone(load("0123456789abcdef" * 2 + "01234567"))
        self.assertIsNotNone(load(None))

    def test_non_sha_commit_is_no_baseline(self):
        for commit in (
            "",
            "old",
            "a" * 39,
            "a" * 41,
            "A" * 40,
            "g" * 40,
            "aaaaaaa](https://tracker.example) @someone",
            "a" * 40 + "\n",
            123,
        ):
            with self.subTest(commit=commit):
                self.assertIsNone(load(commit))

    def test_update_refuses_to_write_a_non_sha_commit(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            table = root / "module-times.json"
            log = root / "build.log"
            log.write_text("Built ArkLib.Foo (1.5s)\n", encoding="utf-8")
            argv = sys.argv
            sys.argv = [
                "module_times.py", "update", str(table),
                "--commit", "not-a-sha", "--root", str(root), str(log),
            ]
            try:
                with self.assertRaises(SystemExit) as raised:
                    module_times.main()
            finally:
                sys.argv = argv
            self.assertNotEqual(raised.exception.code, 0)
            self.assertFalse(table.exists())


if __name__ == "__main__":
    unittest.main()
