"""verify-live must refuse a bad origin argument before the retry loop.

An unparseable origin (or a non-http scheme, or one carrying a path the
readback URLs silently drop) was only discovered inside the fetch loop, so
a typo burned all 12 attempts with 10-second sleeps before failing; extra
arguments were silently ignored altogether.
"""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


SCRIPT = (Path(__file__).resolve().parents[2]
          / "website/deltastar-paper/scripts/verify-live.mjs")


class VerifyLiveOriginTests(unittest.TestCase):
    def run_verify(self, *args):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        site = Path(temp.name) / "website/deltastar-paper"
        (site / "scripts").mkdir(parents=True)
        shutil.copyfile(SCRIPT, site / "scripts/verify-live.mjs")
        (site / "out").mkdir()
        (site / "out/deployment.json").write_text(json.dumps({
            "commit": "a" * 40,
            "files": {name: "b" * 64 for name in
                      ("index.html", "mission.md", "skill.md", "codex.md")},
        }), encoding="utf-8")
        try:
            return subprocess.run(
                ["node", str(site / "scripts/verify-live.mjs"), *args],
                capture_output=True, text=True, timeout=10)
        except subprocess.TimeoutExpired:
            self.fail(f"verify-live kept retrying for args {args!r} "
                      "instead of refusing them up front")

    def test_bad_origins_and_extra_arguments_fail_fast(self):
        for args in (("not a url",),
                     ("ftp://example.com",),
                     ("",),
                     ("https:example.com",),
                     ("https://example.com?",),
                     ("https://user:example_password@example.com/",),
                     ("https://example.com/subpath",),
                     ("https://example.com", "extra")):
            with self.subTest(args=args):
                result = self.run_verify(*args)
                self.assertNotEqual(result.returncode, 0,
                                    result.stdout + result.stderr)
                self.assertIn("origin", (result.stdout + result.stderr).lower())
                self.assertNotIn("Readback", result.stdout)
                self.assertNotIn("example_password", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
