"""The copy fallback must not leak its temporary textarea.

CopyCommand's fallback appends a hidden textarea, selects it, and calls
execCommand("copy"). The removal sat after the copy call inside the same
try, so a throwing select/copy left the textarea in the document (and the
selection/focus with it) on every failed attempt. The site has no
component test runner, so this pins the cleanup statically, like the
other site tests here.
"""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
COMPONENT = ROOT / "website" / "deltastar-paper" / "components" / "CopyCommand.tsx"


class CopyCommandFallbackCleanupTest(unittest.TestCase):
    def test_textarea_is_removed_in_finally(self):
        tsx = COMPONENT.read_text(encoding="utf-8")
        fallback = re.search(r"function fallback\(\) \{(.*?)\n  \}\n", tsx, re.S)
        self.assertIsNotNone(fallback, "fallback() not found")
        body = fallback.group(1)
        self.assertIn("appendChild(ta)", body)
        finally_block = re.search(r"finally \{(.*?)\}", body, re.S)
        self.assertIsNotNone(finally_block, "fallback() has no finally cleanup")
        self.assertRegex(finally_block.group(1), r"ta\.remove\(\)|removeChild\(ta\)")


if __name__ == "__main__":
    unittest.main()
