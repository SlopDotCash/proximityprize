import os
import sys
from html.parser import HTMLParser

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


class _InsertionPoints(HTMLParser):
    """Locate the real </head> and <body ...> tags.

    Regex search cannot tell a tag from the same text inside an HTML
    comment or a script string: a page whose comment quotes a sample
    `<body>` got the nav injected inside the comment (invisible), and
    the `has_nav` check then skipped the page forever. The parser
    reports only actual tags.
    """

    def __init__(self, content):
        super().__init__(convert_charrefs=False)
        self._line_starts = [0]
        for line in content.splitlines(keepends=True):
            self._line_starts.append(self._line_starts[-1] + len(line))
        self.head_close = None
        self.body_open_end = None
        self.feed(content)
        self.close()

    def _offset(self):
        line, column = self.getpos()
        return self._line_starts[line - 1] + column

    def handle_endtag(self, tag):
        if tag == "head" and self.head_close is None:
            self.head_close = self._offset()

    def handle_starttag(self, tag, attrs):
        if tag == "body" and self.body_open_end is None:
            self.body_open_end = self._offset() + len(self.get_starttag_text())

def inject_nav(directory, root_dir):
    errors = []
    print(f"Injecting nav in {directory}...")
    css_path = os.path.join(root_dir, "global_nav.css")
    
    for root, dirs, files in os.walk(directory):
        for file in files:
            if file.endswith(".html"):
                if file == "navbar.html":
                    continue
                file_path = os.path.join(root, file)
                if os.path.islink(file_path):
                    continue
                
                # Calculate relative paths
                rel_css = get_relative_path(file_path, css_path)
                rel_root = get_relative_path(file_path, root_dir)
                if not rel_root.endswith('/'):
                    rel_root += '/'
                if rel_root == './':
                    rel_root = ''

                try:
                    with open(file_path, "r", encoding="utf-8") as f:
                        content = f.read()

                    css_link = f'<link rel="stylesheet" href="{rel_css}">'
                    has_nav = 'id="arklib-global-nav"' in content
                    has_css = css_link in content
                    if has_nav and has_css:
                        continue # Already injected
                    points = _InsertionPoints(content)
                    if points.body_open_end is None:
                        continue # Body-less fragment; nothing to inject into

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
                    for offset, text in sorted(edits, reverse=True):
                        content = content[:offset] + text + content[offset:]

                    with open(file_path, "w", encoding="utf-8") as f:
                        f.write(content)
                        
                except Exception as e:
                    errors.append(f"Error processing {file_path}: {e}")
    if errors:
        raise RuntimeError("\n".join(errors))

if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: uv run --no-project --python 3.12 python inject_nav.py <target_directory_base>")
        sys.exit(1)
        
    base_dir = sys.argv[1] # e.g., build/site
    
    # Inject in docs
    docs_dir = os.path.join(base_dir, "docs")
    blueprint_dir = os.path.join(base_dir, "blueprint")
    if not os.path.exists(docs_dir) and not os.path.exists(blueprint_dir):
        print(f"No docs or blueprint directory under {base_dir}")
        sys.exit(1)
    if os.path.exists(docs_dir):
        inject_nav(docs_dir, base_dir)
        
    # Inject in blueprint
    if os.path.exists(blueprint_dir):
        inject_nav(blueprint_dir, base_dir)
