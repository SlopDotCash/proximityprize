import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RIG = ROOT / "website" / "truthmining" / "components" / "MiningRig.tsx"
CSS = ROOT / "website" / "truthmining" / "app" / "globals.css"


def reduced_motion_rules(css):
    """Return {selector: declarations} for rules inside reduced-motion blocks."""
    css = re.sub(r"/\*.*?\*/", "", css, flags=re.S)
    rules = {}
    for match in re.finditer(r"@media\s*\(prefers-reduced-motion:\s*reduce\)\s*\{", css):
        depth = 1
        i = match.end()
        start = i
        while i < len(css) and depth:
            if css[i] == "{":
                depth += 1
            elif css[i] == "}":
                depth -= 1
            i += 1
        block = css[start:i - 1]
        for selectors, declarations in re.findall(r"([^{}]+)\{([^{}]*)\}", block):
            for selector in selectors.split(","):
                rules.setdefault(selector.strip(), []).append(declarations)
    return rules


class TruthminingReducedMotionTest(unittest.TestCase):
    def test_rig_layers_have_marker_classes(self):
        tsx = RIG.read_text(encoding="utf-8")
        for name in ("rig-scan", "rig-hash", "rig-proof"):
            self.assertRegex(tsx, rf'className="{name}\b', name)

    def test_reduced_motion_pins_resolved_state(self):
        rules = reduced_motion_rules(CSS.read_text(encoding="utf-8"))
        for selector, expected in (
            (".rig-hash", ("opacity: 0",)),
            (".rig-scan", ("opacity: 0",)),
            (".rig-proof", ("opacity: 1", "transform: none")),
        ):
            declarations = " ".join(rules.get(selector, []))
            self.assertTrue(declarations, f"no reduced-motion rule for {selector}")
            for needle in expected:
                self.assertIn(needle, declarations, f"{selector} missing {needle}")


if __name__ == "__main__":
    unittest.main()
