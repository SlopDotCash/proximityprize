#!/usr/bin/env python3
"""References in TeX/TOML/C++/JSONL sources must count too.

``inventory()`` scanned only a short suffix allowlist
(md/lean/py/json/txt/yml/yaml/sh), but the repo also carries blueprint
``.tex`` files, ``lakefile.toml``, C/C++ and ``.jsonl`` sources: a
probe referenced only from one of those read as unreferenced, which
is exactly the false signal the retention audit exists to avoid.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))
import audit_probe_retention as audit


class AuditProbeReferenceSuffixTests(unittest.TestCase):
    def test_text_sources_beyond_the_old_allowlist_count(self):
        files = {
            "scripts/probes/foo.py": "print(1)\n",
            "scripts/probes/bar.py": "print(2)\n",
            "scripts/probes/baz.py": "print(3)\n",
            "scripts/probes/qux.py": "print(4)\n",
            "website/blueprint/src/chapter.tex": "see foo.py\n",
            "lakefile.toml": "# reruns bar.py\n",
            "scripts/native/check.cpp": "// mirrors baz.py\n",
            "docs/records.jsonl": '{"probe": "qux.py"}\n',
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for rel, text in files.items():
                path = root / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            tracked = "\0".join(sorted(files)) + "\0"
            with mock.patch.object(audit, "REPO_ROOT", root), \
                    mock.patch.object(
                        audit.subprocess, "check_output",
                        return_value=tracked.encode()):
                result = audit.inventory()
        refs = {row["path"]: row["references"]
                for row in result["records"]}
        self.assertEqual(refs["scripts/probes/foo.py"],
                         ["website/blueprint/src/chapter.tex"])
        self.assertEqual(refs["scripts/probes/bar.py"], ["lakefile.toml"])
        self.assertEqual(refs["scripts/probes/baz.py"],
                         ["scripts/native/check.cpp"])
        self.assertEqual(refs["scripts/probes/qux.py"],
                         ["docs/records.jsonl"])
        self.assertEqual(result["files_with_direct_references"], 4)


if __name__ == "__main__":
    unittest.main()
