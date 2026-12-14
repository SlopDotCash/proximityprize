"""Regression coverage for the source/documentation boundary."""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib
import unittest
from unittest.mock import patch


class DocumentationBoundaryTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity", Path(__file__).resolve().parents[1] / "check-docs-integrity.py")
        self.checker = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.checker)
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.checker.REPO_ROOT = self.root
        self.checker.AGENTS_PATH = self.root / "AGENTS.md"
        self.checker.CLAUDE_PATH = self.root / "CLAUDE.md"

    def test_docbuild_bad_inputs_are_integrity_issues(self):
        self.assertIn("lean-toolchain", self.checker.check_docbuild_toolchain()[0])
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0")
        (self.root / "docbuild").mkdir()
        config = self.root / "docbuild/lakefile.toml"
        for data in (b"\xff", b"[[broken", b'require = ["doc-gen4"]',
                     b'[[require]]\nname="doc-gen4"\nrev="v4.35.0"'):
            with self.subTest(data=data):
                config.write_bytes(data)
                self.assertIn("docbuild/lakefile.toml", self.checker.check_docbuild_toolchain()[0])

    def test_lean_source_is_allowed(self):
        folder = self.root / "ArkLib" / "Data"
        folder.mkdir(parents=True)
        (folder / "Basic.lean").write_text("namespace Example\nend Example\n")
        self.assertEqual(self.checker.check_lean_tree_markdown(), [])

    def test_nested_markdown_is_rejected(self):
        folder = self.root / "ArkLib" / "Data"
        folder.mkdir(parents=True)
        (folder / "README.md").write_text("A misplaced document.\n")
        self.assertEqual(self.checker.check_lean_tree_markdown(),
                         ["Markdown belongs outside ArkLib: ArkLib/Data/README.md"])

    def test_links_in_comments_and_fenced_examples_are_ignored(self):
        docs = self.root / "docs"
        docs.mkdir()
        (self.root / "AGENTS.md").write_text("")
        (self.root / "README.md").write_text("")
        (self.root / "CONTRIBUTING.md").write_text("")
        scripts = self.root / "scripts"
        scripts.mkdir()
        (scripts / "README.md").write_text("")
        (docs / "example.md").write_text(
            "<!-- [commented link](missing-comment.md) -->\n"
            "~~~markdown\n[example](missing-tilde.md)\n~~~\n"
            "```markdown\n[example](missing-backtick.md)\n```\n"
            "[real link](missing-real.md)\n"
        )
        self.assertEqual(self.checker.check_markdown_links(),
                         ["Broken link in docs/example.md: missing-real.md"])

    def test_reference_style_link_definitions_are_checked(self):
        docs = self.root / "docs"
        docs.mkdir()
        (self.root / "AGENTS.md").write_text("")
        (self.root / "README.md").write_text("")
        (self.root / "CONTRIBUTING.md").write_text("")
        scripts = self.root / "scripts"
        scripts.mkdir()
        (scripts / "README.md").write_text("")
        (docs / "target.md").write_text("Target.\n")
        (docs / "example.md").write_text(
            "See [the suffix][rsg], [the target][ok] and a footnote.[^1]\n\n"
            "[rsg]: ../ArkLib/NoSuchFile.lean\n"
            "[ok]: <target.md> \"Target\"\n"
            "[^1]: Not a link definition.\n"
        )
        self.assertEqual(self.checker.check_markdown_links(),
                         ["Broken link in docs/example.md: ../ArkLib/NoSuchFile.lean"])

    def test_reference_style_and_code_text_links_are_checked(self):
        docs = self.root / "docs"
        docs.mkdir()
        (self.root / "AGENTS.md").write_text("")
        (self.root / "README.md").write_text("")
        (self.root / "CONTRIBUTING.md").write_text("")
        scripts = self.root / "scripts"
        scripts.mkdir()
        (scripts / "README.md").write_text("")
        (docs / "present.md").write_text("")
        (docs / "example.md").write_text(
            "[consumer][gone] and [other][here]\n"
            "[`code text`](missing-code-text.md)\n"
            "\n"
            "[gone]: missing-reference.md\n"
            "[here]: present.md \"a title\"\n"
            "[^note]: a footnote, not a link definition\n"
        )
        self.assertCountEqual(self.checker.check_markdown_links(), [
            "Broken link in docs/example.md: missing-reference.md",
            "Broken link in docs/example.md: missing-code-text.md",
        ])

    def test_research_documents_are_checked(self):
        folder = self.root / "docs" / "research" / "proximity-gap"
        folder.mkdir(parents=True)
        doc = folder / "AGENTS.md"
        doc.write_text("Research guide.\n")
        self.assertIn(doc, self.checker.tracked_markdown_files())

    def test_root_overview_and_contribution_documents_are_checked(self):
        (self.root / "AGENTS.md").write_text("")
        scripts = self.root / "scripts"
        scripts.mkdir()
        (scripts / "README.md").write_text("")
        for name in ("README.md", "CONTRIBUTING.md"):
            (self.root / name).write_text("[missing](missing.md)\n")
        self.assertCountEqual(self.checker.check_markdown_links(), [
            "Broken link in README.md: missing.md",
            "Broken link in CONTRIBUTING.md: missing.md",
        ])

    def test_markdown_visibility_boundaries(self):
        cases = {
            "multiline comment": "<!--\n[hidden](missing.md)\n-->\n",
            "comment with fence": "<!--\n~~~\n-->\n",
            "longer closing fence": "~~~md\n[hidden](missing.md)\n~~~~\n",
            "short fence does not close": "~~~~\n~~~\n[hidden](missing.md)\n~~~~\n",
            "mixed markers do not close": "~~~\n```\n[hidden](missing.md)\n~~~\n",
            "closing fence with text": "~~~\n~~~text\n[hidden](missing.md)\n~~~\n",
            "indented fence": "   ~~~md\n[hidden](missing.md)\n   ~~~\n",
            "comment opener inside fence": "~~~html\n<!--\n~~~\n",
            "comment closer inside fence": "~~~html\n-->\n~~~\n",
            "backticks inside tilde fence": "~~~\n```\n[hidden](missing.md)\n~~~\n",
            "inline code": "`[hidden](missing.md)`\n",
            "inline comment example": "`<!--`\n",
            "double backtick inline code": "``[hidden](missing.md) ` <!--``\n",
            "four backtick fence": "````md\n```\n[hidden](missing.md)\n````\n",
        }
        doc = self.root / "example.md"
        for name, example in cases.items():
            with self.subTest(name=name):
                doc.write_text(example + "[real](missing-real.md)\n", encoding="utf-8")
                with patch.object(self.checker, "tracked_markdown_files", return_value=[doc]):
                    self.assertEqual(self.checker.check_markdown_links(),
                                     ["Broken link in example.md: missing-real.md"])

    def test_unclosed_blocks_hide_links_to_end_of_file(self):
        doc = self.root / "example.md"
        for opener in ("<!--", "~~~markdown", "```markdown"):
            with self.subTest(opener=opener):
                doc.write_text(opener + "\n[hidden](missing.md)\n", encoding="utf-8")
                with patch.object(self.checker, "tracked_markdown_files", return_value=[doc]):
                    self.assertEqual(self.checker.check_markdown_links(), [])

    def test_existing_links_and_links_next_to_comments(self):
        doc = self.root / "example.md"
        (self.root / "exists.md").write_text("", encoding="utf-8")
        doc.write_text("[valid](exists.md)\n<!-- hidden -->[real](missing.md)\n"
                       "[split]<!-- hidden -->(missing-split.md)\n", encoding="utf-8")
        with patch.object(self.checker, "tracked_markdown_files", return_value=[doc]):
            self.assertEqual(self.checker.check_markdown_links(),
                             ["Broken link in example.md: missing.md"])

    def test_url_encoded_link_target_resolves_to_decoded_path(self):
        doc = self.root / "example.md"
        (self.root / "my file.md").write_text("", encoding="utf-8")
        doc.write_text("[valid](my%20file.md)\n", encoding="utf-8")
        with patch.object(self.checker, "tracked_markdown_files", return_value=[doc]):
            self.assertEqual(self.checker.check_markdown_links(), [])

    def test_titled_and_angle_bracket_links_resolve_to_destination(self):
        doc = self.root / "example.md"
        (self.root / "exists.md").write_text("", encoding="utf-8")
        (self.root / "my file.md").write_text("", encoding="utf-8")
        doc.write_text(
            '[double](exists.md "Title")\n'
            "[single](exists.md 'Title')\n"
            "[paren](exists.md (Title))\n"
            "[angle](<exists.md>)\n"
            '[angle titled](<my file.md> "Title")\n'
            '[broken](missing.md "Title")\n',
            encoding="utf-8")
        with patch.object(self.checker, "tracked_markdown_files", return_value=[doc]):
            self.assertEqual(self.checker.check_markdown_links(),
                             ['Broken link in example.md: missing.md "Title"'])

    def test_link_destination_with_balanced_parentheses_resolves(self):
        doc = self.root / "example.md"
        (self.root / "file_(1).md").write_text("", encoding="utf-8")
        (self.root / "deep_(a_(b)).md").write_text("", encoding="utf-8")
        doc.write_text("[valid](file_(1).md)\n[deep](deep_(a_(b)).md)\n"
                       "[broken](missing_(2).md)\n", encoding="utf-8")
        with patch.object(self.checker, "tracked_markdown_files", return_value=[doc]):
            self.assertEqual(self.checker.check_markdown_links(),
                             ["Broken link in example.md: missing_(2).md"])

    def test_link_destination_with_escaped_parentheses_resolves(self):
        doc = self.root / "example.md"
        (self.root / "file_(1).md").write_text("", encoding="utf-8")
        doc.write_text("[escaped](file_\\(1\\).md)\n", encoding="utf-8")
        with patch.object(self.checker, "tracked_markdown_files", return_value=[doc]):
            self.assertEqual(self.checker.check_markdown_links(), [])

    def test_link_destination_with_angle_bracket_parentheses_resolves(self):
        doc = self.root / "example.md"
        (self.root / "file_(1).md").write_text("", encoding="utf-8")
        doc.write_text("[angled](<file_(1).md>)\n[angled-broken](<missing_(2).md>)\n", encoding="utf-8")
        with patch.object(self.checker, "tracked_markdown_files", return_value=[doc]):
            self.assertEqual(self.checker.check_markdown_links(),
                             ["Broken link in example.md: <missing_(2).md>"])

    def test_local_image_targets_are_checked_like_links(self):
        doc = self.root / "example.md"
        (self.root / "exists.png").write_bytes(b"")
        doc.write_text(
            "![present](exists.png)\n"
            "![missing](missing.png)\n"
            "![](missing-empty-alt.png)\n"
            "![badge](https://example.com/badge.svg)\n"
            "![inline](data:image/png;base64,iVBORw0KGgo=)\n",
            encoding="utf-8")
        with patch.object(self.checker, "tracked_markdown_files", return_value=[doc]):
            self.assertEqual(self.checker.check_markdown_links(),
                             ["Broken link in example.md: missing.png",
                              "Broken link in example.md: missing-empty-alt.png"])

    def test_link_escaping_repository_is_broken_even_when_target_exists(self):
        # A link that resolves outside the repository is broken for every
        # reader of the repository, even when the escaping path happens to
        # exist on the machine running the check (e.g. ../../etc/passwd
        # from docs/ on a Linux CI runner).
        outside = Path(self.temp.name).parent / "outside-target-1900.md"
        outside.write_text("", encoding="utf-8")
        self.addCleanup(outside.unlink, missing_ok=True)
        docs = self.root / "docs"
        docs.mkdir()
        (self.root / "exists.md").write_text("", encoding="utf-8")
        doc = docs / "example.md"
        doc.write_text(
            "[escape](../../outside-target-1900.md)\n"
            "[inside](../exists.md)\n",
            encoding="utf-8",
        )
        with patch.object(self.checker, "tracked_markdown_files", return_value=[doc]):
            self.assertEqual(
                self.checker.check_markdown_links(),
                ["Broken link in docs/example.md: ../../outside-target-1900.md"],
            )

    def test_query_string_is_not_part_of_the_linked_path(self):
        doc = self.root / "example.md"
        (self.root / "exists.md").write_text("", encoding="utf-8")
        doc.write_text("[plain](exists.md?plain=1#L1)\n"
                       "[missing](missing.md?plain=1)\n", encoding="utf-8")
        with patch.object(self.checker, "tracked_markdown_files", return_value=[doc]):
            self.assertEqual(self.checker.check_markdown_links(),
                             ["Broken link in example.md: missing.md?plain=1"])

    def test_empty_link_text_is_still_checked(self):
        # Markdown allows a link with empty text; its target can still break.
        doc = self.root / "example.md"
        (self.root / "exists.md").write_text("", encoding="utf-8")
        doc.write_text("[](exists.md)\n[](missing.md)\n", encoding="utf-8")
        with patch.object(self.checker, "tracked_markdown_files", return_value=[doc]):
            self.assertEqual(self.checker.check_markdown_links(),
                             ["Broken link in example.md: missing.md"])

    def test_links_with_nested_brackets_in_text_are_checked(self):
        doc = self.root / "example.md"
        (self.root / "exists.md").write_text("", encoding="utf-8")
        doc.write_text("[see [1]](missing.md)\n[the [sic] note](exists.md)\n"
                       "[plain](also-missing.md)\n", encoding="utf-8")
        with patch.object(self.checker, "tracked_markdown_files", return_value=[doc]):
            self.assertEqual(self.checker.check_markdown_links(), [
                "Broken link in example.md: missing.md",
                "Broken link in example.md: also-missing.md",
            ])

    def test_claude_symlink_checks(self):
        self.assertEqual(self.checker.check_claude_symlink(), ["Missing AGENTS.md"])
        self.checker.AGENTS_PATH.write_text("# Agents\n", encoding="utf-8")
        self.assertEqual(self.checker.check_claude_symlink(), ["Missing CLAUDE.md"])

    def test_git_symlink_text_checkout_requires_index_mode_and_config(self):
        def git(*args, input=None):
            return subprocess.run(
                ["git", "-C", str(self.root), *args], input=input,
                capture_output=True, check=True,
            ).stdout

        self.checker.AGENTS_PATH.write_text("# Agents\n", encoding="utf-8")
        self.checker.CLAUDE_PATH.write_bytes(b"AGENTS.md")
        git("init", "-q")
        git("config", "core.symlinks", "false")
        blob = git("hash-object", "-w", "--stdin", input=b"AGENTS.md").strip().decode("ascii")
        error = ["CLAUDE.md must be a symlink to AGENTS.md"]

        git("update-index", "--add", "--cacheinfo", f"100644,{blob},CLAUDE.md")
        self.assertEqual(self.checker.check_claude_symlink(), error)

        git("update-index", "--add", "--cacheinfo", f"120000,{blob},CLAUDE.md")
        self.assertEqual(self.checker.check_claude_symlink(), [])

        git("config", "core.symlinks", "true")
        self.assertEqual(self.checker.check_claude_symlink(), error)

        git("config", "core.symlinks", "false")
        self.checker.CLAUDE_PATH.write_bytes(b"AGENTS.md\n")
        self.assertEqual(self.checker.check_claude_symlink(), error)


class WebsiteDocumentationTargets(unittest.TestCase):
    def test_local_site_build_selects_all_default_library_docs_and_blueprint(self):
        """Exercise the actual shell flow with fake tools, without invoking Lake or TeX."""
        repo = Path(__file__).resolve().parents[2]
        config = tomllib.loads((repo / "lakefile.toml").read_text())
        libraries = {lib["name"] for lib in config["lean_lib"]}
        expected = {target + ":docs" for target in config["defaultTargets"]
                    if target in libraries} | {"ArkLibBlueprint:docs"}
        with tempfile.TemporaryDirectory(prefix="site-docs-test-") as tmp:
            root = Path(tmp)
            scripts = root / "scripts"
            scripts.mkdir()
            (scripts / "build-web.sh").write_text((repo / "scripts/build-web.sh").read_text())
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            shutil.copy2(repo / "scripts/prepare-docbuild.sh", scripts / "prepare-docbuild.sh")
            for name in ("blueprint-ci.py", "inject_nav.py"):
                (scripts / name).write_text((repo / "scripts" / name).read_text())
            shutil.copytree(repo / "website/library", root / "website/library")
            calls = root / "calls.jsonl"
            lake = scripts / "lake-locked.sh"
            lake.write_text("#!/usr/bin/env python3\n"
                            "import json, os, pathlib, sys\n"
                            "with open(os.environ['DOCS_TEST_CALLS'], 'a') as f:\n"
                            " f.write(json.dumps(sys.argv[1:]) + '\\n')\n"
                            "if any(arg.endswith(':docs') for arg in sys.argv[1:]):\n"
                            " p = pathlib.Path('docbuild/.lake/build/doc')\n"
                            " p.mkdir(parents=True, exist_ok=True)\n"
                            " (p / 'index.html').write_text('<html><head></head><body>API fixture</body></html>')\n")
            lake.chmod(0o755)
            binary = root / "bin"
            binary.mkdir()
            for name, output in (("latexmk", "../print/print.pdf"),
                                 ("plastex", "../web/index.html")):
                tool = binary / name
                tool.write_text("#!/usr/bin/env python3\n"
                                "import pathlib\n"
                                f"p = pathlib.Path({output!r})\n"
                                "p.parent.mkdir(parents=True, exist_ok=True)\n"
                                "p.write_text('<html><head></head><body>blueprint fixture</body></html>')\n"
                                "pathlib.Path('../lean_decls').write_text('Nat.add')\n")
                tool.chmod(0o755)
            uv = binary / "uv"
            uv.write_text("#!/usr/bin/env python3\n"
                          "import subprocess, sys\n"
                          "args = sys.argv[1:]\n"
                          "raise SystemExit(subprocess.call([sys.executable, *args[args.index('python')+1:]]))\n")
            uv.chmod(0o755)
            (root / "website/blueprint/src").mkdir(parents=True)
            (root / "website/blueprint/src/references.bib").write_text("test reference")
            env = dict(os.environ, DOCS_TEST_CALLS=str(calls),
                       PATH=str(binary) + os.pathsep + os.environ["PATH"])
            subprocess.run(["bash", "scripts/build-web.sh"], cwd=root, env=env,
                           check=True, capture_output=True, text=True)
            commands = [json.loads(line) for line in calls.read_text().splitlines()]
            docs = [target for command in commands if command[:3] == ["-d", "docbuild", "build"]
                    for target in command[3:] if target.endswith(":docs")]
            self.assertCountEqual(docs, expected)
            self.assertIn(["build", "ArkLibBlueprint"], commands)
            self.assertIn(["-d", "docbuild", "update", "Arklib"], commands)
            self.assertIn(["-d", "docbuild", "build", "BlueprintDecls"], commands)
            self.assertIn(["-d", "docbuild", "exe", "checkdecls",
                           str(root.resolve() / "website/blueprint/lean_decls")], commands)
            self.assertEqual((root / "docbuild/docs/references.bib").read_text(), "test reference")
            self.assertTrue((root / "build/site/index.html").is_file())
            self.assertTrue((root / "build/site/docs/index.html").is_file())
            self.assertTrue((root / "build/site/blueprint/index.html").is_file())
            self.assertTrue((root / "build/site/blueprint.pdf").is_file())
            self.assertFalse((root / "website/library/docs").exists())
            self.assertFalse((root / "website/library/blueprint").exists())
            self.assertFalse((root / "blueprint").exists())


if __name__ == "__main__":
    unittest.main()
