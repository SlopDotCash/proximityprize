"""LaTeX URL wrappers may carry spacing and escaped braces.

TeX ignores whitespace after a control word, so ``\\href {url} {text}``
and ``\\url {url}`` are the same wrappers as their glued spellings; the
unwrapper required the brace immediately after the command and emitted
the whole wrapper as the canonical URL. A brace-protected value whose
URL contains an escaped brace (``{{https://example.com/a\\}b}}``) also
kept its protective braces, because the outer-brace check counted the
escaped ``\\}`` as a closing brace while the brace matcher used for
``\\href`` already honoured the escape.
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import common


class LatexWrapperSpacingTests(unittest.TestCase):
    def test_spaced_href_and_url_unwrap(self):
        self.assertEqual(
            common.canonical_url(
                {"url": r"\href {https://example.com/paper} {Paper}"}),
            "https://example.com/paper",
        )
        self.assertEqual(
            common.canonical_url(
                {"url": r"\href{https://example.com/paper} {Paper}"}),
            "https://example.com/paper",
        )
        self.assertEqual(
            common.canonical_url({"url": r"\url {https://example.com/paper}"}),
            "https://example.com/paper",
        )

    def test_brace_protected_escaped_brace_unwraps(self):
        self.assertEqual(
            common.canonical_url({"url": r"{{https://example.com/a\}b}}"}),
            r"https://example.com/a\}b",
        )

    def test_trailing_group_is_not_folded_in(self):
        value = r"\url{https://example.com/paper} {mirror}"
        self.assertEqual(common.canonical_url({"url": value}), value)


if __name__ == "__main__":
    unittest.main()
