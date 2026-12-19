#!/usr/bin/env python3
"""An underscore-emphasised evidence filename mention is a reference.

Asterisk/strikethrough wrapping (``**probe.py**``) already counts, but
Markdown underscore emphasis (``_probe.py_``, ``__probe.py__``) kept its
underscores through variant generation and never reached the by-name
lookup, so the evidence read as unreferenced. Only a balanced run on
both ends is wrapping: ``__init__.py`` must not become a reference to a
different ``init__.py``.
"""
import importlib.util
from pathlib import Path
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "kb" / "audit_probe_retention.py"
spec = importlib.util.spec_from_file_location(
    "audit_probe_retention_underscore_emphasis", SCRIPT)
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)

BY_NAME = {
    "probe_a.py": ["scripts/probes/probe_a.py"],
    "shared.py": ["scripts/probes/one/shared.py", "scripts/probes/two/shared.py"],
    "init__.py": ["scripts/probes/init__.py"],
}


class UnderscoreEmphasisMentionTests(unittest.TestCase):
    def test_underscore_emphasised_bare_mentions_count(self):
        for text in ("See _probe_a.py_ for the census.",
                     "See __probe_a.py__ for the census.",
                     "See _probe_a.py_.",
                     "See **_probe_a.py_** for the census.",
                     "See _**probe_a.py**_ for the census."):
            with self.subTest(text=text):
                self.assertEqual(
                    audit.reference_targets(text, BY_NAME),
                    {"scripts/probes/probe_a.py"})

    def test_underscore_emphasised_path_mention_stays_path_qualified(self):
        targets = audit.reference_targets(
            "See _scripts/probes/one/shared.py_.", BY_NAME)
        self.assertEqual(targets, {"scripts/probes/one/shared.py"})

    def test_unbalanced_underscores_do_not_invent_a_reference(self):
        self.assertEqual(
            audit.reference_targets("See __init__.py for the census.", BY_NAME),
            set())
        self.assertEqual(
            audit.reference_targets("See _missing.py_ and __other.py__.", BY_NAME),
            set())


if __name__ == "__main__":
    unittest.main()
