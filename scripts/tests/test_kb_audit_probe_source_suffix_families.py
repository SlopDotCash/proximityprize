"""References in .h/.cc/.jsx/.markdown sources must count too.

``inventory()`` scanned C/C++ sources spelled ``.c``/``.cpp``/``.hpp``
and JS/TS sources spelled ``.js``/``.ts``/``.tsx``, but not the rest
of those families (``.h``, ``.cc``, ``.jsx``, ...) or the long
``.markdown`` spelling: a probe referenced only from a header, a JSX
file, or a ``.markdown`` note read as unreferenced.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))
import audit_probe_retention as audit


class AuditProbeSourceSuffixFamilyTests(unittest.TestCase):
    def test_header_jsx_and_markdown_sources_count(self):
        files = {
            "scripts/probes/foo.py": "print(1)\n",
            "scripts/probes/bar.py": "print(2)\n",
            "scripts/probes/baz.py": "print(3)\n",
            "scripts/probes/qux.py": "print(4)\n",
            "scripts/native/check.h": "// mirrors foo.py\n",
            "scripts/native/check.cc": "// mirrors bar.py\n",
            "website/src/Probe.jsx": "// reruns baz.py\n",
            "docs/notes.markdown": "see qux.py\n",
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
                         ["scripts/native/check.h"])
        self.assertEqual(refs["scripts/probes/bar.py"],
                         ["scripts/native/check.cc"])
        self.assertEqual(refs["scripts/probes/baz.py"],
                         ["website/src/Probe.jsx"])
        self.assertEqual(refs["scripts/probes/qux.py"],
                         ["docs/notes.markdown"])
        self.assertEqual(result["files_with_direct_references"], 4)


if __name__ == "__main__":
    unittest.main()
