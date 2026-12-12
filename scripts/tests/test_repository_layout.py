# Copyright (c) 2026 nubs
# SPDX-License-Identifier: MIT OR Apache-2.0
# Authors: nubs (with Codex assistance)
"""Keep removed scratch roots from returning through later contributions."""
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib
import unittest

spec = importlib.util.spec_from_file_location("repository_layout", Path(__file__).parents[1] / "check-layout.py")
layout = importlib.util.module_from_spec(spec)
spec.loader.exec_module(layout)


class RepositoryLayoutTests(unittest.TestCase):
    def test_non_utf8_tracked_names_are_reported_not_a_crash(self):
        paths = layout.tracked_paths(b"README.md\0scratch/\xff.py\0\xff/x.py\0")
        self.assertEqual(["README.md", r"scratch/\xff.py", r"\xff/x.py"], paths)
        self.assertEqual([r"\xff/x.py", r"scratch/\xff.py"], layout.violations(paths))

    def test_configured_library_roots_exist_after_relocation(self):
        config = tomllib.loads((layout.ROOT / "lakefile.toml").read_text())
        for library in config["lean_lib"]:
            for module in library.get("roots", []):
                with self.subTest(library=library["name"], module=module):
                    source = (layout.ROOT / library.get("srcDir", ".")
                              / Path(*module.split(".")).with_suffix(".lean"))
                    self.assertTrue(source.is_file(), f"Missing configured Lean root: {source}")

    def test_authored_html_is_visible_and_generated_output_stays_ignored(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / ".gitignore").write_bytes((layout.ROOT / ".gitignore").read_bytes())
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            for path, expected in [("website/library/new-source.html", 1),
                                   ("website/library/nested/new-source.html", 1),
                                   ("build/site/index.html", 0),
                                   ("downloaded-paper.html", 0)]:
                with self.subTest(path=path):
                    result = subprocess.run(
                        ["git", "-c", "core.excludesFile=/dev/null", "check-ignore",
                         "--no-index", "-q", path], cwd=root)
                    self.assertEqual(result.returncode, expected)

    def test_conventional_roots_and_nested_research_are_allowed(self):
        self.assertEqual([], layout.violations([
            "README.md", ".github/workflows/ci.yml", "ArkLib.lean",
            "ArkLib/Research/ProximityGap/All.lean", "ArkLib/Tests/Data/Basic.lean",
            "docs/research/proximity-gap/DOSSIER.md", "website/library/index.html",
            "website/blueprint/src/web.tex", "scripts/probes/lean/Witness.lean",
            "external/zk-payments-confetti",
        ]))

    def test_legacy_and_unclassified_root_files_are_rejected(self):
        paths = ["scratchpad/probe.py", "_nubs_research/witness.lean", "Research/Foo.lean",
                 "ProximityPrize/Extensions.lean", "ArkLibTest/Test.lean", "home_page/index.html",
                 "blueprint/src/web.tex", "mine/MISSION.md", "notes.txt"]
        self.assertEqual(sorted(paths), layout.violations(paths))


    def test_stray_arguments_are_refused(self):
        for arg in ("--bogus-flag", "--help"):
            with self.subTest(arg=arg):
                result = subprocess.run(
                    [sys.executable, str(Path(__file__).parents[1] / "check-layout.py"), arg],
                    capture_output=True, text=True)
                self.assertEqual(2, result.returncode)
                self.assertIn("Usage:", result.stderr)


if __name__ == "__main__":
    unittest.main()
