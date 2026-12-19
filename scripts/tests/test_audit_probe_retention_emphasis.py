#!/usr/bin/env python3
"""An emphasised evidence filename mention is still a reference.

The token pattern keeps ``*`` and ``~``, so a Markdown mention wrapped
in emphasis or strikethrough (``**probe.py**``, ``*probe.py*``,
``~~probe.py~~``) never reached the by-name lookup and the evidence
read as unreferenced, while the bare spelling counted.
"""
import importlib.util
from pathlib import Path
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "kb" / "audit_probe_retention.py"
spec = importlib.util.spec_from_file_location("audit_probe_retention_emphasis", SCRIPT)
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)

BY_NAME = {
    "probe_a.py": ["scripts/probes/probe_a.py"],
    "probe_b.py": ["scripts/probes/nested/probe_b.py"],
    "shared.py": ["scripts/probes/one/shared.py", "scripts/probes/two/shared.py"],
}


class EmphasisMentionTests(unittest.TestCase):
    def test_emphasised_bare_mentions_count(self):
        for text in ("See **probe_a.py** for the census.",
                     "See *probe_a.py* for the census.",
                     "See ~~probe_a.py~~ for the census.",
                     "See ***probe_b.py*** for the census."):
            with self.subTest(text=text):
                self.assertEqual(len(audit.reference_targets(text, BY_NAME)), 1)

    def test_emphasised_path_mention_stays_path_qualified(self):
        targets = audit.reference_targets(
            "See **scripts/probes/one/shared.py**.", BY_NAME)
        self.assertEqual(targets, {"scripts/probes/one/shared.py"})

    def test_emphasis_does_not_invent_a_reference(self):
        self.assertEqual(
            audit.reference_targets("See **missing.py** and *other.py*.", BY_NAME),
            set())
        self.assertEqual(
            audit.reference_targets("See **scripts/probes/elsewhere/shared.py**.",
                                    BY_NAME),
            set())


if __name__ == "__main__":
    unittest.main()
