"""Naming `ArkLib` explicitly is a full scan, lakefile check included.

`scan_plan(["ArkLib"])` reports a full-ArkLib scan, but `lakefile_paths`
only recognised the no-argument form, a directory containing `ArkLib/`,
and an explicitly named lakefile. So `forbidden_tokens.py ArkLib` never
scanned the checkout's `lakefile.toml` for kernel-skipping debug options,
while `forbidden_tokens.py` and `forbidden_tokens.py .` did.
"""
import os
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import forbidden_tokens


class ExplicitArkLibLakefileTests(unittest.TestCase):
    def test_explicit_arklib_dir_scans_parent_lakefile(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "A.lean").write_text(
                "theorem ok : True := trivial\n", encoding="utf-8")
            (root / "lakefile.toml").write_text(
                '[leanOptions]\n"debug.skipKernelTC" = true\n', encoding="utf-8"
            )
            previous = Path.cwd()
            os.chdir(root)
            try:
                for spelling in ("ArkLib", "./ArkLib", "ArkLib/"):
                    with self.subTest(spelling=spelling):
                        _files, full, errors = forbidden_tokens.scan_plan([spelling])
                        self.assertTrue(full)
                        self.assertEqual(errors, [])
                        self.assertEqual(
                            forbidden_tokens.lakefile_paths([spelling]),
                            [root.resolve() / "lakefile.toml"],
                        )
            finally:
                os.chdir(previous)


if __name__ == "__main__":
    unittest.main()
