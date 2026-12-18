#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Check a pull request title against the format in CONTRIBUTING.md.

The format is `<type>(<optional-scope>)<optional !>: <subject>`. The allowed types are the
backticked names in the `**Types:**` list of CONTRIBUTING.md, so that list is the only copy.

Usage: check-pr-title.py [--strict] [TITLE]. Without a title argument, read `PR_TITLE` from the
environment. Findings are advisory by default. With `--strict`, an invalid format exits with 1.
A missing or malformed type list exits with 2 in either mode.
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import sys

CONTRIBUTING = Path(__file__).resolve().parent.parent / "CONTRIBUTING.md"


def allowed_types(contributing: Path = CONTRIBUTING) -> list[str]:
    """Return the types in the `**Types:**` list of CONTRIBUTING.md, in order."""
    text = contributing.read_text(encoding="utf-8")
    start = text.index("**Types:**")
    end = text.index("**Subject:**", start)
    types = re.findall(r"^\* `([a-z]+)`:", text[start:end], flags=re.MULTILINE)
    if not types:
        raise ValueError(f"no types found in {contributing}")
    return types


def is_name(word: str) -> bool:
    """Return whether `word` is a name that keeps its capital, for example `FRI` or `Poseidon2`.

    An acronym, a word with a digit, and a word with an uppercase letter after its first letter
    count as names. An ordinary capitalized word, for example `Proof`, does not.
    """
    word = word.strip("`'\",.:;()")
    return any(c.isdigit() for c in word) or any(c.isupper() for c in word[1:])


def problems(title: str, types: list[str]) -> list[str]:
    """Return the format problems of `title`. An empty list means that the title is valid."""
    match = re.fullmatch(r"([a-z]+)(\([^()\s]+\))?(!)?: (.*)", title)
    if match is None:
        return ["The title must have the form `<type>(<optional-scope>): <subject>`."]
    found = []
    kind, subject = match.group(1), match.group(4)
    if kind not in types:
        found.append(f"The type `{kind}` is not one of: {', '.join(types)}.")
    if not subject.strip():
        found.append("The subject is empty.")
    elif subject != subject.strip():
        found.append("The subject starts or ends with a space.")
    if subject.endswith("."):
        found.append("The subject must not end with a period.")
    return found


def warnings(title: str) -> list[str]:
    """Return the advice for `title` that a script cannot decide, for example capitalization.

    A subject can start with a name, for example "Binary Basefold", so a capital letter is only a
    warning.
    """
    match = re.fullmatch(r"[a-z]+(\([^()]*\))?!?: (\S.*)", title)
    if match is None:
        return []
    first = match.group(2).split()[0]
    core = first.strip("`'\"([{")
    advice = []
    if core.casefold() in {"added", "adds", "fixed", "fixes", "removed", "removes"}:
        advice.append(f"The subject starts with `{first}`. Use an imperative phrase "
                      "or a noun phrase that names the result.")
    if core[:1].isupper() and not is_name(core):
        advice.append(f"The subject starts with `{first}`. Do not capitalize the first word unless "
                      "it is a name.")
    return advice


def escape(message: str) -> str:
    """Escape `message` for the data part of a GitHub workflow command."""
    return message.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")


class _SingleFlagAction(argparse.Action):
    """Store True, refusing a repeated flag.

    Plain ``store_true`` accepts a repeated flag silently, so a doubled
    spelling (often a mistyped second flag) runs as if it were spelled
    once. A flag names one switch, so a second spelling is ambiguous.
    """

    def __init__(self, option_strings, dest, default=False, required=False,
                 help=None):
        super().__init__(option_strings=option_strings, dest=dest, nargs=0,
                         const=True, default=default, required=required,
                         help=help)

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(namespace, "_seen_single_options", None)
        if seen is None:
            seen = set()
            namespace._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, True)


def main(argv: list[str]) -> int:
    # allow_abbrev=False: --str/--st must not be silently accepted as
    # --strict, or a typo'd flag changes the exit code unnoticed.
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("title", nargs="?", default=os.environ.get("PR_TITLE", ""))
    parser.add_argument("--strict", action=_SingleFlagAction, help="Exit with 1 for an invalid format.")
    options = parser.parse_args(argv[1:])
    title = options.title
    try:
        types = allowed_types(CONTRIBUTING)
    except (OSError, ValueError) as error:
        print(f"Pull request title check failed: cannot read the allowed types "
              f"from {CONTRIBUTING}: {error}", file=sys.stderr)
        return 2
    found = problems(title, types)
    github = os.environ.get("GITHUB_ACTIONS") == "true"
    suggestions = warnings(title)
    for advice in suggestions:
        print(f"::warning title=Pull request title::{escape(advice)}" if github
              else f"Warning: {advice}")
    for problem in found:
        message = f"Invalid pull request title {title!r}: {problem}"
        level = "error" if options.strict else "warning"
        print(f"::{level} title=Pull request title::{escape(message)}" if github else message)
    if found:
        print("Refer to CONTRIBUTING.md, section \"Title Format\".")
        return 1 if options.strict else 0
    if suggestions:
        print("Title format checked. Review the suggestions above against CONTRIBUTING.md.")
    else:
        print(f"The pull request title {title!r} has the correct format.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
