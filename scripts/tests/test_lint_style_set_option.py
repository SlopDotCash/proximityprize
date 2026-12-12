"""set_option lint must see through repeated spaces and tabs."""
import importlib.util
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location(
    "lint_style", Path(__file__).parents[1] / "lint-style.py")
lint_style = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint_style)


class SetOptionCheckTests(unittest.TestCase):
    def errors_for(self, line):
        errors, _ = lint_style.set_option_check([(1, line)], "Fixture.lean")
        return errors

    def test_repeated_spaces_do_not_hide_forbidden_option(self):
        self.assertEqual(1, len(self.errors_for("set_option  pp.all true\n")))

    def test_tab_separator_does_not_crash_and_is_checked(self):
        self.assertEqual(1, len(self.errors_for("set_option\tprofiler true\n")))

    def test_bare_set_option_does_not_crash(self):
        self.assertEqual([], self.errors_for("set_option\n"))

    def test_allowed_option_still_passes(self):
        self.assertEqual([], self.errors_for("set_option  maxHeartbeats 1000\n"))


if __name__ == "__main__":
    unittest.main()
