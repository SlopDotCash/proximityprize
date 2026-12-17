"""The source-trust report must not let source text break its code spans.

The report is appended to the GitHub step summary. Occurrence lines were
interpolated into single-backtick spans, so a source line containing a
backtick (a name quotation such as `` `Foo.sorry ``, or a stray backtick
in a path) terminated the span early and the rest of the line rendered
as live Markdown -- links/images included -- in the summary.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "source-trust-audit.py"
spec = importlib.util.spec_from_file_location("source_trust_markdown", SCRIPT)
audit = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = audit
spec.loader.exec_module(audit)


class MarkdownReportTests(unittest.TestCase):
    def test_backticks_in_source_stay_inside_the_code_span(self):
        added = [audit.Occurrence(
            "ArkLib/Foo.lean", 3, 5, "admission", "sorry",
            "theorem x := `Bar.sorry ![x](https://example.invalid/i.png)")]
        report = audit.markdown_report(added, [], "base")
        line = next(l for l in report.splitlines() if "ArkLib/Foo.lean" in l)
        # The whole source text sits inside one code span whose fence is
        # longer than any backtick run in the text itself.
        self.assertIn("`` theorem x := `Bar.sorry", line)
        self.assertTrue(line.rstrip().endswith("``"), line)

    def test_plain_source_keeps_single_backtick_span(self):
        added = [audit.Occurrence(
            "ArkLib/Foo.lean", 3, 5, "admission", "sorry",
            "theorem x : True := sorry")]
        report = audit.markdown_report(added, [], "base")
        self.assertIn("`theorem x : True := sorry`", report)


if __name__ == "__main__":
    unittest.main()
