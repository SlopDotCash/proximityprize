"""Docs integrity checks form action destinations like link destinations.

Raw HTML in the maintained docs is rendered Markdown, and a form's
``action`` (or a submit button's/input's ``formaction`` override) sends
readers to its destination exactly as an ``href`` does. Those
attributes were missing from the checked set, so a form pointing at a
missing local page passed the gate.
"""
import importlib.util
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "check_docs_integrity",
    Path(__file__).parents[1] / "check-docs-integrity.py")
docs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(docs)


class FormActionTargetTests(unittest.TestCase):
    def test_form_action_is_a_target(self):
        self.assertEqual(
            docs.html_link_targets('<form action="guide.md">go</form>'),
            ["guide.md"])

    def test_button_and_input_formaction_are_targets(self):
        self.assertEqual(
            docs.html_link_targets(
                '<button formaction="a.md">go</button>'
                '<input type="submit" formaction="b.md">'),
            ["a.md", "b.md"])

    def test_input_src_still_counts_beside_formaction(self):
        self.assertEqual(
            docs.html_link_targets(
                '<input type="image" src="go.png" formaction="c.md">'),
            ["go.png", "c.md"])

    def test_formaction_on_non_submit_controls_is_ignored(self):
        for markup in (
                '<input formaction="gone.md">',
                '<input type="text" formaction="gone.md">',
                '<input type="checkbox" formaction="gone.md">',
                '<button type="button" formaction="gone.md">x</button>',
                '<button TYPE="Reset" formaction="gone.md">x</button>',
                '<input type="text" type="submit" formaction="gone.md">'):
            with self.subTest(markup=markup):
                self.assertEqual(docs.html_link_targets(markup), [])

    def test_formaction_on_submit_controls_counts(self):
        self.assertEqual(
            docs.html_link_targets(
                '<button type="SUBMIT" formaction="a.md">x</button>'
                '<input type="Image" formaction="b.md">'),
            ["a.md", "b.md"])

    def test_repeated_action_keeps_the_first_value(self):
        self.assertEqual(
            docs.html_link_targets(
                '<form action="first.md" action="second.md"></form>'),
            ["first.md"])


if __name__ == "__main__":
    unittest.main()
