import importlib.util
import tempfile
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "module_times", Path(__file__).resolve().parents[1] / "module_times.py"
)
module_times = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module_times)


class LatestModuleTimeTest(unittest.TestCase):
    def parse(self, *logs):
        with tempfile.TemporaryDirectory() as tmp:
            paths = []
            for index, log in enumerate(logs):
                path = Path(tmp) / f"log{index}.txt"
                path.write_text(log)
                paths.append(path)
            return module_times.parse_logs(paths)

    def test_later_log_replaces_earlier_sample(self):
        built = self.parse(
            "Built ArkLib.Fast (1.0s)\nBuilt ArkLib.Slow (12s)\n",
            "Built ArkLib.Fast (4.2s)\n",
        )
        self.assertEqual(built["ArkLib.Fast"], {"seconds": 4.2, "decimals": 1})
        self.assertEqual(built["ArkLib.Slow"], {"seconds": 12.0, "decimals": 0})

    def test_quoted_component_module_is_kept_with_its_source_path(self):
        # Lake quotes a component that is not a plain identifier, so the
        # caption for ArkLib/Foo-Bar.lean is ArkLib.«Foo-Bar». Mapping that
        # name back to a path must drop the quotes, or update_table sees a
        # missing ArkLib/«Foo-Bar».lean and drops the sample it just parsed.
        built = self.parse("Built ArkLib.«Foo-Bar» (1.0s)\n")
        self.assertEqual(module_times.source_path("ArkLib.«Foo-Bar»"),
                         "ArkLib/Foo-Bar.lean")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Foo-Bar.lean").write_text("")
            updated = module_times.update_table(
                module_times.empty_table(), built, None, root)
        self.assertEqual(updated["modules"], built)

    def test_colon_inside_quoted_component_is_not_a_facet(self):
        built = self.parse(
            "Built ArkLib.«Foo:Bar» (2.0s)\n"
            "Built ArkLib.«Foo-Bar»:c.o (3.0s)\n")
        self.assertEqual(list(built), ["ArkLib.«Foo:Bar»"])
        self.assertEqual(module_times.source_path("ArkLib.«Foo:Bar»"),
                         "ArkLib/Foo:Bar.lean")

    def test_rebuild_within_one_log_keeps_last(self):
        built = self.parse("Built ArkLib.Fast (1.0s)\nBuilt ArkLib.Fast (850ms)\n")
        self.assertEqual(built["ArkLib.Fast"], {"seconds": 0.85, "decimals": 3})


if __name__ == "__main__":
    unittest.main()
