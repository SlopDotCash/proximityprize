import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from common import load_bib_entries  # noqa: E402


def load(text):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "references.bib"
        path.write_text(text, encoding="utf-8")
        return load_bib_entries(path)


class FieldWithoutEqualsTests(unittest.TestCase):
    def test_junk_token_does_not_swallow_the_next_field(self):
        with self.assertRaisesRegex(ValueError, "without '=': garbage"):
            load("@misc{ok, title={T}, garbage year={2020}, author={A}}\n")

    def test_trailing_junk_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "without '='"):
            load("@misc{ok, title={T}, stray}\n")

    def test_well_formed_entry_still_loads(self):
        entries = load("@misc{ok, title={T}, year={2020}}\n")
        self.assertEqual(entries[0].fields["year"], "2020")


if __name__ == "__main__":
    unittest.main()
