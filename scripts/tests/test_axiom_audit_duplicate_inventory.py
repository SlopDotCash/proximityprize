"""Two axioms reporting one inventory row do not collapse into one.

Private names are printed without their ``_private`` prefix, so a
pinned public residual and a same-named private axiom in the same
module arrive as two identical inventory rows. Collecting rows in a
set erased the second axiom and the audit passed on the pin alone.
"""

from pathlib import Path
import sys
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import axiom_audit
import forbidden_tokens

DIGEST = "sha256:" + "0" * 64


def pins():
    return {"Ns.residual": forbidden_tokens.Pin(
        "Ns.residual", "ArkLib/A/B.lean", DIGEST, "#2", 1)}


def lean_output(*rows):
    return "".join(f"AXIOM-INVENTORY\t{n}\t{m}\n" for n, m in rows)


class DuplicateInventoryTests(unittest.TestCase):
    def test_duplicate_row_for_pinned_axiom_fails(self):
        row = ("Ns.residual", "ArkLib.A.B")
        failures, warnings = axiom_audit.check_inventory(
            lean_output(row, row), pins())
        self.assertEqual(warnings, [])
        self.assertEqual(len(failures), 1)
        self.assertIn("duplicate axiom inventory", failures[0])

    def test_single_row_for_pinned_axiom_passes(self):
        self.assertEqual(
            axiom_audit.check_inventory(
                lean_output(("Ns.residual", "ArkLib.A.B")), pins()),
            ([], []))


if __name__ == "__main__":
    unittest.main()
