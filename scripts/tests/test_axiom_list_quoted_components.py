"""Quoted axiom components may contain commas and closing brackets.

`#print axioms` can list a name like «custom,axiom» or «custom]axiom».
Splitting the printed list on every comma invented two bogus axioms from
the first, and stopping the list at the first `]` hid every axiom after
the second in the cleanroom parser.
"""
import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import axiom_audit
import proximity_prize_cleanroom_audit as cleanroom


OUTPUT = (
    "'foo' depends on axioms: [propext, «custom,axiom», Classical.choice]\n"
    "'bar' depends on axioms: [«custom]axiom», sorryAx]\n"
)
EXPECTED = {
    "foo": {"propext", "«custom,axiom»", "Classical.choice"},
    "bar": {"«custom]axiom»", "sorryAx"},
}


class QuotedAxiomComponents(unittest.TestCase):
    def test_cleanroom_keeps_quoted_components_whole(self):
        self.assertEqual(cleanroom.parse_axioms(OUTPUT), EXPECTED)

    def test_axiom_audit_keeps_quoted_components_whole(self):
        reported = {}
        for match in axiom_audit.DEP_RE.finditer(OUTPUT):
            reported[match.group(1)] = axiom_audit.split_axiom_list(match.group(2))
        self.assertEqual(reported, EXPECTED)


if __name__ == "__main__":
    unittest.main()
