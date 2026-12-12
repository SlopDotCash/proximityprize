import os
import re
import sys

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
                    if re.search(r"<body\b", content, flags=re.IGNORECASE) is None:
                        continue # Body-less fragment; nothing to inject into

                    # Inject CSS link before the first </head>; later
                    # occurrences may be script strings or samples, and HTML
                    # tag names are case-insensitive like <body>.
                    if not has_css:
                        content, css_inserted = re.subn(
                            r"</head\s*>", lambda match: f"{css_link}{match[0]}",
                            content, count=1, flags=re.IGNORECASE)
                        has_css = bool(css_inserted)

                    # Inject Nav HTML after <body>. A quoted attribute value
                    # may itself contain ">", so the tag match must skip
                    # quoted spans instead of stopping at the first ">",
                    # which would splice the nav inside the <body> tag.
                    if not has_nav:
                        nav_html = GLOBAL_NAV_HTML.format(root=rel_root)
                        if not has_css:
                            nav_html = css_link + nav_html
                        content = re.sub(
                            r"(<body\b(?:[^>\"']|\"[^\"]*\"|'[^']*')*>)",
                            lambda match: match[1] + nav_html,
                            content, count=1, flags=re.IGNORECASE)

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
