"""The copy feedback timer must belong to the latest copy.

CopyCommand flashed "copied" with a bare setTimeout per copy, so a
second copy inside the 1.5s window was cut short when the first
copy's timer fired. The site has no component test runner, so this
pins the timer ownership statically, like the other site tests here.
"""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
COMPONENT = ROOT / "website" / "deltastar-paper" / "components" / "CopyCommand.tsx"


class CopyCommandTimerTest(unittest.TestCase):
    def test_latest_copy_owns_the_timer(self):
        tsx = COMPONENT.read_text(encoding="utf-8")
        flash = re.search(r"function flash\(\) \{(.*?)\n  \}", tsx, re.S)
        self.assertIsNotNone(flash, "flash() not found")
        body = flash.group(1)
        # The previous timer is cancelled before a new one is armed, and
        # the new timer is the one remembered.
        self.assertIn("clearTimeout", body)
        self.assertLess(body.index("clearTimeout"), body.index("setTimeout"))
        self.assertRegex(body, r"\.current\s*=\s*window\.setTimeout")

    def test_timer_is_cleared_on_unmount(self):
        tsx = COMPONENT.read_text(encoding="utf-8")
        self.assertRegex(tsx, r"useEffect\(\(\) => \(\) => [^;]*clearTimeout")


if __name__ == "__main__":
    unittest.main()
