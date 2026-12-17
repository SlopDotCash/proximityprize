#!/usr/bin/env python3
"""An absolute source_metadata path must not pass kb lint.

``source_metadata_ok`` documents that an absolute path is not source
metadata for the paper, but it only checked the resolved location:
a page carrying ``source_metadata: /home/<author>/.../sources/K/
metadata.yml`` passed lint on the author's machine, where that path
exists, and broke in every other checkout.  Scaffold writes the
repo-relative spelling; lint must require it.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint

PAGE = (
    "---\nkind: paper\nbibkey: Alpha2020\n"
    "source_metadata: {target}\n---\n\n"
    "## At A Glance\n## What ArkLib Uses From This Paper\n"
    "## Main ArkLib Touchpoints\n## Source Access\n"
)


class AbsoluteSourceMetadataTests(unittest.TestCase):
    def lint_page(self, make_target):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers = root / "docs" / "kb" / "papers"
            sources = root / "docs" / "kb" / "sources"
            metadata = sources / "Alpha2020" / "metadata.yml"
            metadata.parent.mkdir(parents=True)
            metadata.write_text("bibkey: Alpha2020\n", encoding="utf-8")
            papers.mkdir(parents=True)
            (papers / "Alpha2020.md").write_text(
                PAGE.format(target=make_target(sources)), encoding="utf-8")
            with mock.patch.object(lint, "REPO_ROOT", root), \
                    mock.patch.object(lint, "PAPERS_DIR", papers), \
                    mock.patch.object(lint, "SOURCES_DIR", sources):
                errors, _warnings, _keys = lint.lint_paper_pages(
                    {"Alpha2020"})
                return errors

    def test_absolute_own_metadata_is_an_error(self):
        errors = self.lint_page(
            lambda sources: str(sources / "Alpha2020" / "metadata.yml"))
        self.assertTrue(
            any("source_metadata" in e for e in errors), errors)

    def test_anchored_windows_paths_and_loop(self):
        for path in (r"C:\sources\Alpha2020\metadata.yml", r"\sources\metadata.yml", "C:metadata.yml"):
            errors = self.lint_page(lambda _sources: path)
            self.assertTrue(any("must be a relative path" in e for e in errors), errors)

        def loop(sources):
            (sources / "loop").symlink_to("loop")
            return "../sources/loop/metadata.yml"

        self.assertTrue(any("Missing source_metadata" in e for e in self.lint_page(loop)))

    def test_relative_own_metadata_passes(self):
        errors = self.lint_page(
            lambda sources: "../sources/Alpha2020/metadata.yml")
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
