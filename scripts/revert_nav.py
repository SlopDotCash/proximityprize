import os
import sys
from html.parser import HTMLParser
from pathlib import Path


def _attributes(attrs):
    """Attribute dict with HTML's duplicate rule: the first occurrence wins.

    A plain dict keeps the last, so a duplicated id/href/rel was read as the
    value the browser ignores -- a real nav went unrecognised and a
    shadowed one counted.
    """
    result = {}
    for key, value in attrs:
        result.setdefault(key, value)
    return result


class _NavSpans(HTMLParser):
    """Locate the real injected nav blocks and global_nav.css links.

    Regex or substring search cannot tell a tag from the same text
    inside an HTML comment or a script string: a page quoting a sample
    nav block made the old revert fail (or delete real markup up to a
    later ``</div>``), while a real nav or CSS link written with single
    quotes or reordered attributes was left behind on a success exit.
    The parser reports only actual tags, with attribute names already
    lower-cased -- the same approach inject_nav uses to detect them.
    """

    def __init__(self, content):
        super().__init__(convert_charrefs=False)
        self._content = content
        # HTMLParser.getpos() only counts '\n' as a line break, so
        # str.splitlines() (which also breaks on \f, \u2028, ...) would
        # shift every later span and delete content before the nav.
        self._line_starts = [0] + [
            i + 1 for i, char in enumerate(content) if char == "\n"]
        self.spans = []
        self._nav_start = None
        self._nav_depth = 0
        self.feed(content)
        self.close()
        if self._nav_start is not None:
            # An unclosed nav block is not a successful revert: leaving
            # it in place while reporting success ships the nav this
            # script exists to remove. Fail like an unreadable page.
            raise ValueError("unclosed arklib-global-nav block")

    def _offset(self):
        line, column = self.getpos()
        return self._line_starts[line - 1] + column

    def handle_starttag(self, tag, attrs):
        attributes = _attributes(attrs)
        if tag == "link" and self._nav_start is None:
            href = attributes.get("href") or ""
            # The injected link's file name is exactly global_nav.css; a
            # suffix match also deletes a page's own stylesheet whose name
            # merely ends with it (foo-global_nav.css).
            if (href.rsplit("/", 1)[-1] == "global_nav.css"
                    and "stylesheet" in
                    (attributes.get("rel") or "").lower().split()):
                start = self._offset()
                self.spans.append((start, start + len(self.get_starttag_text())))
        if tag == "div":
            if self._nav_start is None:
                if attributes.get("id") == "arklib-global-nav":
                    self._nav_start = self._offset()
                    self._nav_depth = 1
            else:
                self._nav_depth += 1

    def handle_startendtag(self, tag, attrs):
        # HTML ignores the self-closing flag on a div: <div/> opens a
        # div in the browser, so it starts (or nests inside) a nav
        # block exactly like <div>, and only a later </div> closes it.
        # Treating it as a complete empty block removed the nav only
        # up to the first </div> and left the rest behind on success.
        if tag == "div":
            self.handle_starttag(tag, attrs)
        elif tag == "link":
            self.handle_starttag(tag, attrs)

    def handle_endtag(self, tag):
        if tag == "div" and self._nav_start is not None:
            self._nav_depth -= 1
            if self._nav_depth == 0:
                start = self._offset()
                end = self._content.index(">", start) + 1
                self.spans.append((self._nav_start, end))
                self._nav_start = None


def _without_nav(content):
    spans = _NavSpans(content).spans
    for start, end in sorted(spans, reverse=True):
        content = content[:start] + content[end:]
    return content


def _is_symlinked_directory(directory):
    """Whether `directory` is a symlink or reaches one through `..`.

    A final-component check alone is bypassed by ``link/sub/..``: that
    spelling denotes the link target itself, yet its final component is
    ``..`` and ``Path(...).is_symlink()`` is False, so the walk wrote
    through the link the guard exists to refuse. A ``..`` after any
    symlinked component resolves in the target's parent, not the lexical
    parent, so refuse that spelling too.
    """
    parts = Path(directory).parts
    for index, part in enumerate(parts):
        if part == ".." and any(
                Path(*parts[:prefix + 1]).is_symlink()
                for prefix in range(index)):
            return True
    return Path(directory).is_symlink()


def revert_nav(directory):
    # os.walk follows a linked starting directory. Path removes a trailing
    # slash or /. without resolving the link to its target.
    if _is_symlinked_directory(directory):
        raise RuntimeError(f"Refusing symlinked directory: {directory}")
    print(f"Reverting nav in {directory}...")

    errors = []
    for root, dirs, files in os.walk(directory):
        for name in dirs:
            if os.path.islink(os.path.join(root, name)):
                # os.walk does not descend into a symlinked subdirectory,
                # so every page under it was silently skipped while the
                # run still reported success. Refuse it, as a symlinked
                # docs/blueprint root already is, instead of writing
                # through the link or pretending those pages were done.
                errors.append(
                    f"Refusing symlinked directory: {os.path.join(root, name)}")
        for file in files:
            # Match inject_nav: an uppercase .HTML page carries the nav
            # too, and skipping it left the nav behind on a success exit.
            if file.lower().endswith(".html"):
                file_path = os.path.join(root, file)
                if os.path.islink(file_path):
                    # Do not rewrite through a symlink; a warning with
                    # a success exit left this page carrying the nav
                    # while the run reported it reverted. Refuse it,
                    # as a symlinked directory already is.
                    errors.append(
                        f"Refusing symlinked page: {file_path}")
                    continue
                try:
                    if not os.path.isfile(file_path) or os.stat(file_path).st_nlink > 1:
                        raise ValueError(f"Refusing non-regular or hard-linked page: {file_path}")
                                        # newline="" keeps a CRLF page's endings: the default
                    # universal-newline read rewrote every CRLF to LF on
                    # write-back, even for a page with no nav to remove.
                    with open(file_path, "r", encoding="utf-8", newline="") as f:
                        content = f.read()

                    try:
                        content = _without_nav(content)
                    except ValueError:
                        raise ValueError(
                            "unclosed arklib-global-nav block "
                            f"in {file_path}") from None

                    with open(file_path, "w", encoding="utf-8", newline="") as f:
                        f.write(content)

                except Exception as e:
                    # Keep reverting the remaining pages, but do not let
                    # the run report success while this page still has nav.
                    errors.append(f"Error processing {file_path}: {e}")
    if errors:
        raise RuntimeError("\n".join(errors))

if __name__ == "__main__":
    if len(sys.argv) != 2:
        # Exactly one argument is defined; refuse extras instead of
        # silently dropping a mistyped flag (e.g. --dry-run) and
        # rewriting every page anyway, as inject_nav already does.
        print("Usage: uv run --no-project --python 3.12 python revert_nav.py <target_directory>")
        sys.exit(2)

    target_dir = sys.argv[1]
    if not os.path.isdir(target_dir):
        print(f"Error: {target_dir} is not a directory", file=sys.stderr)
        sys.exit(1)
    try:
        revert_nav(target_dir)
    except RuntimeError as error:
        sys.exit(str(error))
