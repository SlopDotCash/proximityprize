import os
import sys
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote

_URL_PADDING = "".join(map(chr, range(0x21)))
_URL_BREAKS = str.maketrans("", "", "\t\n\r")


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


def _stylesheet_applies_on_screen(attributes):
    """Whether a link is the plain screen stylesheet inject_nav adds.

    The injected link is a bare ``rel="stylesheet"`` with no alternate,
    disabled, print-only media, or non-CSS type. A page's own
    ``alternate stylesheet`` (or disabled / print-only / non-CSS-typed)
    link that happens to name global_nav.css is not that link:
    inject_nav does not count it as applied, and deleting it here
    removed markup the injection never added.
    """
    rel = (attributes.get("rel") or "").lower().split()
    if "stylesheet" not in rel or "alternate" in rel:
        return False
    if "disabled" in attributes:
        return False
    link_type = (attributes.get("type") or "").strip().lower()
    if link_type and link_type.split(";", 1)[0].strip() != "text/css":
        return False
    media = attributes.get("media")
    if media is None or not media.strip():
        return True
    for query in media.lower().split(","):
        query = query.strip()
        if query.startswith("("):
            return True
        tokens = query.split()
        if not tokens:
            continue
        negated = tokens[0] == "not"
        if tokens[0] in ("only", "not"):
            tokens = tokens[1:]
        if not tokens:
            continue
        if (tokens[0] in ("all", "screen")) != negated:
            return True
    return False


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

    # Elements whose contents are text (textarea/title are RCDATA) or
    # inert (template) in a browser: markup quoted inside them is not a
    # tag, exactly like the comment/script-string cases above. The
    # parser only treats script/style/textarea/title as CDATA, so
    # without this a sample nav block or stylesheet link inside a
    # template was deleted as if it were the injected one -- the same
    # inert content inject_nav already refuses to take for a real tag.
    _INERT_CONTENT = frozenset({"textarea", "title", "template"})

    def __init__(self, content):
        super().__init__(convert_charrefs=False)
        self._content = content
        self._inert_stack = []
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
        if self._inert_stack:
            if tag in self._INERT_CONTENT:
                self._inert_stack.append(tag)
            return
        if tag in self._INERT_CONTENT:
            self._inert_stack.append(tag)
            return
        attributes = _attributes(attrs)
        if tag == "link" and self._nav_start is None:
            # Strip URL padding before splitting off a query or decoding
            # escapes. An encoded space is part of the filename.
            raw_href = (attributes.get("href") or "").translate(_URL_BREAKS).strip(_URL_PADDING)
            href = unquote(raw_href.split("?", 1)[0].split("#", 1)[0]).replace("\\", "/")
            # The injected link's file name is exactly global_nav.css; a
            # suffix match also deletes a page's own stylesheet whose name
            # merely ends with it (foo-global_nav.css).
            if (href.rsplit("/", 1)[-1] == "global_nav.css"
                    and _stylesheet_applies_on_screen(attributes)):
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
        # The slash on <textarea/> or <template/> is likewise ignored
        # and the element stays open until its end tag.
        if tag in ("div", "link") or tag in self._INERT_CONTENT:
            self.handle_starttag(tag, attrs)

    def handle_endtag(self, tag):
        if self._inert_stack:
            if tag == self._inert_stack[-1]:
                self._inert_stack.pop()
            return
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


def revert_nav(directory):
    # os.walk follows a linked starting directory. Path removes a trailing
    # slash or /. without resolving the link to its target.
    if Path(directory).is_symlink():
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
                        reverted = _without_nav(content)
                    except ValueError:
                        raise ValueError(
                            "unclosed arklib-global-nav block "
                            f"in {file_path}") from None

                    # Only rewrite pages that actually carried the nav:
                    # rewriting every page bumps mtimes and retriggers
                    # file watchers/builds for pages nothing changed in.
                    if reverted != content:
                        with open(file_path, "w", encoding="utf-8", newline="") as f:
                            f.write(reverted)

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
