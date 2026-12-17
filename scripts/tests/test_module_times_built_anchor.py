"""Only Lake's own Built lines are timing samples.

`parse_logs` searched each log line for `Built <module> (<time>)`
anywhere in the line, so a warning or `#check` output quoting that text
(e.g. a docstring example echoed into the build log) recorded a timing
sample for a module Lake never built -- and, coming later in the log,
overwrote the real sample. Lake prints the caption at the start of the
line, optionally preceded by its status symbol and `[n/m]` progress.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "module_times_anchor", Path(__file__).resolve().parents[1] / "module_times.py"
)
module_times = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module_times)


class BuiltAnchorTests(unittest.TestCase):
    def parse(self, log):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "log.txt"
            path.write_text(log)
            return module_times.parse_logs([path])

    def test_quoted_built_text_is_not_a_sample(self):
        built = self.parse(
            "Built ArkLib.Foo (1.5s)\n"
            "warning: ArkLib/Doc.lean:3:0: example: Built ArkLib.Foo (999s)\n"
            "info: not Built ArkLib.Bar (2s) either\n"
        )
        self.assertEqual(built, {"ArkLib.Foo": {"seconds": 1.5, "decimals": 1}})

    def test_lake_progress_prefix_still_counts(self):
        built = self.parse(
            "✔ [1/5] Built ArkLib.Fast (1.0s)\n"
            "⚠ [2/5] Built ArkLib.Slow (12s)\n"
        )
        self.assertEqual(set(built), {"ArkLib.Fast", "ArkLib.Slow"})


if __name__ == "__main__":
    unittest.main()
