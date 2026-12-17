import os
import sys
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote

_URL_PADDING = "".join(map(chr, range(0x21)))
_URL_BREAKS = str.maketrans("", "", "\t\n\r")

def get_relative_path(current_file, target_path):
    return os.path.relpath(target_path, os.path.dirname(current_file))

GLOBAL_NAV_HTML = """
<div id="arklib-global-nav">
    <div class="container">
        <a href="{root}index.html" class="logo">ArkLib</a>
        <div class="nav-links">
            <a href="{root}docs/">Documentation</a>
            <a href="{root}blueprint/">Blueprint (Web)</a>
            <a href="{root}blueprint.pdf">Blueprint (PDF)</a>
            <a href="https://github.com/SlopDotCash/proximityprize" target="_blank">GitHub</a>
        </div>
    </div>
</div>
"""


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


def _normalised_href_path(href):
    """Resolve ``.``/``..``/empty segments in a relative href path.

    A browser resolves ``.././global_nav.css``, ``..//global_nav.css``
    and ``../docs/../global_nav.css`` to the same stylesheet as
    ``../global_nav.css``; comparing the raw spelling missed those, so
    a page already linking the nav stylesheet got a second link
    injected. A leading ``/`` (including the ``//`` of a
    protocol-relative URL) and a trailing ``/`` are preserved, so an
    absolute or directory href never compares equal to the relative
    stylesheet path.
    """
    prefix = ""
    if href.startswith("//"):
        prefix, href = "//", href[2:]
    elif href.startswith("/"):
        prefix, href = "/", href[1:]
    parts = []
    for part in href.split("/"):
        if part in ("", "."):
            continue
        if part == ".." and parts and parts[-1] != "..":
            parts.pop()
        else:
            parts.append(part)
    normalised = prefix + "/".join(parts)
    if href.endswith(("/", "/.", "/..")) and parts:
        normalised += "/"
    return normalised


def _stylesheet_applies_on_screen(attributes):
    rel = (attributes.get("rel") or "").lower().split()
    if "stylesheet" not in rel or "alternate" in rel:
        return False
    if "disabled" in attributes:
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


class _InsertionPoints(HTMLParser):
    """Locate the real </head> and <body ...> tags, and detect an
    already-injected nav / stylesheet link.

    Regex or substring search cannot tell a tag from the same text
    inside an HTML comment or a script string: a page whose comment
    quotes a sample `<body>` got the nav injected inside the comment
    (invisible), and a comment quoting the nav id and CSS link made
    the substring `has_nav`/`has_css` checks skip the page forever.
    Conversely, a real nav written with single quotes (or a CSS link
    with reordered attributes) missed the substring checks and got a
    duplicate injected. The parser reports only actual tags, with
    attribute names already lower-cased.
    """

    # Elements whose contents are text (textarea/title are RCDATA) or
    # inert (template) in a browser: markup quoted inside them is not a
    # tag, exactly like the comment/script-string cases above. The
    # parser only treats script/style as CDATA, so without this a
    # sample `<body>` or nav id inside a textarea/template was taken
    # for the real one and the nav landed where it never renders.
    _INERT_CONTENT = frozenset({"textarea", "title", "template"})

    def __init__(self, content, css_href):
        super().__init__(convert_charrefs=False)
        self._inert_stack = []
        # HTMLParser.getpos() only counts '\n' as a line break, so
        # str.splitlines() (which also breaks on \f, \u2028, ...) would
        # shift every later insertion offset into other markup -- the
        # same trap revert_nav documents.
        self._line_starts = [0] + [
            i + 1 for i, char in enumerate(content) if char == "\n"]
        self._css_href = css_href
        self.head_close = None
        self.body_open_end = None
        self.has_nav = False
        self.has_css = False
        self.feed(content)
        self.close()

    def _offset(self):
        line, column = self.getpos()
        return self._line_starts[line - 1] + column

    def handle_endtag(self, tag):
        if self._inert_stack:
            if tag == self._inert_stack[-1]:
                self._inert_stack.pop()
            return
        if tag == "head" and self.head_close is None:
            self.head_close = self._offset()

    def handle_startendtag(self, tag, attrs):
        # In HTML the slash on <textarea/> or <template/> is ignored
        # and the element stays open; the parser's default would
        # report a matching end tag and end the inert region early.
        if tag in self._INERT_CONTENT:
            self.handle_starttag(tag, attrs)
        else:
            super().handle_startendtag(tag, attrs)

    def handle_starttag(self, tag, attrs):
        if self._inert_stack:
            if tag in self._INERT_CONTENT:
                self._inert_stack.append(tag)
            return
        if tag in self._INERT_CONTENT:
            # The inert element itself is not the nav/body/head either.
            self._inert_stack.append(tag)
            return
        attributes = _attributes(attrs)
        if attributes.get("id") == "arklib-global-nav":
            self.has_nav = True
        if tag == "link":
            # Strip URL padding before splitting off a query or decoding
            # escapes. An encoded space is part of the filename.
            raw_href = (attributes.get("href") or "").translate(_URL_BREAKS).strip(_URL_PADDING)
            href = unquote(raw_href.split("?", 1)[0].split("#", 1)[0]).replace("\\", "/")
            if (_normalised_href_path(href)
                    == _normalised_href_path(self._css_href.replace("\\", "/"))
                    and _stylesheet_applies_on_screen(attributes)):
                self.has_css = True
        if tag == "body" and self.body_open_end is None:
            self.body_open_end = self._offset() + len(self.get_starttag_text())

def inject_nav(directory, root_dir):
    # os.walk follows a linked starting directory. Path removes a trailing
    # slash or /. without resolving the link to its target.
    for target in (root_dir, directory):
        if Path(target).is_symlink():
            raise RuntimeError(f"Refusing symlinked directory: {target}")
    errors = []
    pages = 0
    print(f"Injecting nav in {directory}...")
    css_path = os.path.join(root_dir, "global_nav.css")
    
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
            # Static hosts serve PAGE.HTML like any page; a lowercase-only
            # suffix check skipped it and still reported success.
            if file.lower().endswith(".html"):
                if file.lower() == "navbar.html":
                    continue
                file_path = os.path.join(root, file)
                if os.path.islink(file_path):
                    # Skipping it silently left this page without nav
                    # while the run still reported success. Refuse it,
                    # as a symlinked directory already is, instead of
                    # writing through the link.
                    errors.append(
                        f"Refusing symlinked page: {file_path}")
                    continue
                
                # Calculate relative paths
                rel_css = get_relative_path(file_path, css_path)
                rel_root = get_relative_path(file_path, root_dir)
                if not rel_root.endswith('/'):
                    rel_root += '/'
                if rel_root == './':
                    rel_root = ''

                try:
                    if not os.path.isfile(file_path) or os.stat(file_path).st_nlink > 1:
                        raise ValueError(f"Refusing non-regular or hard-linked page: {file_path}")
                                        # newline="" keeps a CRLF page's endings: the default
                    # universal-newline read rewrote every CRLF to LF on
                    # write-back, though only the nav block changed.
                    with open(file_path, "r", encoding="utf-8", newline="") as f:
                        content = f.read()

                    css_link = f'<link rel="stylesheet" href="{rel_css}">'
                    points = _InsertionPoints(content, rel_css)
                    has_nav = points.has_nav
                    has_css = points.has_css
                    if points.body_open_end is None:
                        continue # Body-less fragment; nothing to inject into
                    pages += 1
                    if has_nav and has_css:
                        continue # Already injected

                    # Inject the CSS link before the real </head> and the
                    # nav right after the real <body ...> tag; apply the
                    # later edit first so offsets stay valid.
                    edits = []
                    css_inserted = False
                    if not has_css and points.head_close is not None:
                        edits.append((points.head_close, css_link))
                        css_inserted = True
                    if not has_nav:
                        nav_html = GLOBAL_NAV_HTML.format(root=rel_root)
                        if not has_css and not css_inserted:
                            nav_html = css_link + nav_html
                        edits.append((points.body_open_end, nav_html))
                    elif not has_css and not css_inserted:
                        # Nav already present but no </head> to put the
                        # stylesheet before: insert it after <body ...>
                        # instead of reporting success with an unstyled nav.
                        edits.append((points.body_open_end, css_link))
                    for offset, text in sorted(edits, reverse=True):
                        content = content[:offset] + text + content[offset:]

                    with open(file_path, "w", encoding="utf-8", newline="") as f:
                        f.write(content)
                        
                except Exception as e:
                    errors.append(f"Error processing {file_path}: {e}")
    if errors:
        raise RuntimeError("\n".join(errors))
    return pages

if __name__ == "__main__":
    if len(sys.argv) != 2:
        # Exactly one argument is defined; refuse extras instead of silently
        # dropping a mistyped flag (e.g. --dry-run) and writing anyway.
        print("Usage: uv run --no-project --python 3.12 python inject_nav.py <target_directory_base>")
        sys.exit(2)
        
    base_dir = sys.argv[1] # e.g., build/site
    
    # Inject in docs
    docs_dir = os.path.join(base_dir, "docs")
    blueprint_dir = os.path.join(base_dir, "blueprint")
    # A docs/blueprint path left as a regular file counted as present
    # under exists(), os.walk yielded nothing, and the run exited 0
    # having injected into no page. Validate both before writing any.
    for directory in (base_dir, docs_dir, blueprint_dir):
        if Path(directory).is_symlink() or (os.path.lexists(directory) and not os.path.isdir(directory)):
            print(f"Error: expected a directory without a symlink at {directory}", file=sys.stderr)
            sys.exit(1)
    if not os.path.isdir(docs_dir) and not os.path.isdir(blueprint_dir):
        print(f"No docs or blueprint directory under {base_dir}")
        sys.exit(1)
    pages = 0
    for directory in (docs_dir, blueprint_dir):
        if os.path.isdir(directory):
            try:
                pages += inject_nav(directory, base_dir)
            except RuntimeError as error:
                sys.exit(str(error))
    if pages == 0:
        # Existing but page-less docs/blueprint directories (an emptied or
        # mis-assembled site tree) walked cleanly and exited 0 having
        # injected the nav into no page -- the same silent no-op the
        # regular-file check above refuses.
        print(f"No HTML pages with a <body> under {base_dir}", file=sys.stderr)
        sys.exit(1)
