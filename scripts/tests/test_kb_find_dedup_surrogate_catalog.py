"""A catalog carrying lone surrogates is malformed, not a crash.

JSON can spell a lone surrogate (``"\\ud800"``) that ``json.loads``
accepts, so a corrupt catalog passed validation, built a report
containing the surrogate, and then crashed writing it as UTF-8 with
a bare UnicodeEncodeError instead of the named malformed-catalog
error every other bad shape gets.
"""

import sys
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))

from find_dedup_candidates import build_report


def catalog(doc="alpha bravo charlie delta echo", fpath="A.lean",
            root="ArkLib"):
    return {
        "files": {fpath: {"declarations": [{
            "short_name": "alpha", "name": "Ns.alpha", "kind": "theorem",
            "namespace": "Ns", "line": 1, "doc": doc}]}},
        "stats": {root: {"files": 1, "declarations": 1}},
    }


class SurrogateCatalogTests(unittest.TestCase):
    def test_surrogate_docstring_is_malformed(self):
        with self.assertRaisesRegex(ValueError, "malformed declaration catalog"):
            build_report(catalog(doc="bad \ud800 doc"))

    def test_surrogate_file_path_is_malformed(self):
        with self.assertRaisesRegex(ValueError, "malformed declaration catalog"):
            build_report(catalog(fpath="A\ud800.lean"))

    def test_surrogate_stats_root_is_malformed(self):
        with self.assertRaisesRegex(ValueError, "malformed declaration catalog"):
            build_report(catalog(root="Ark\ud800Lib"))

    def test_plain_catalog_still_builds(self):
        self.assertIn("dedup-candidate report", build_report(catalog()))


if __name__ == "__main__":
    unittest.main()
