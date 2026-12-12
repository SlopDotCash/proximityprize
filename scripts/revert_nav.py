import os
import sys
import re

def revert_nav(directory):
    print(f"Reverting nav in {directory}...")
    
    # Regex to capture the injected div (approximate, should match what inject_nav.py did)
    # It starts with <div id="arklib-global-nav"> and ends with </div> but has nested divs.
    # Since we know the exact structure we injected, we can look for the specific block.
    # However, simple string replacement of the specific block is safer?
    # Or just Regex with dotall?
    
    # The block structure from inject_nav.py:
    # <div id="arklib-global-nav"> ... </div>
    # It accounts for about 12 lines.
    
    # Let's use a robust strategy:
    # Find <div id="arklib-global-nav"> and find the matching closing </div> (it's the first one that closes the outer div).
    # Actually, simpler: we know we injected it immediately after <body>.
    # So we can look for <body><div id="arklib-global-nav">...</div>
    
    # Or even simpler: Use the same HTML string template but with regex for the relative paths.
    
    link_regex = re.compile(r'<link rel="stylesheet" href="[^"]*global_nav.css">')
    
    # This regex attempts to match the div block. 
    # Non-greedy match until the closing </div> of the outer div is risky if nested divs are present.
    # But our injected HTML has nested divs. 
    # The structure is: <div id="arklib-global-nav">...<div class="container">...</div>...</div>
    # So there are 2 closing divs.
    
    # Let's just read the file lines and filter out the range.
    
    errors = []
    for root, dirs, files in os.walk(directory):
        for file in files:
            if file.endswith(".html"):
                file_path = os.path.join(root, file)
                if os.path.islink(file_path):
                    continue
                try:
                    with open(file_path, "r", encoding="utf-8") as f:
                        content = f.read()

                    # Remove CSS link
                    content = link_regex.sub('', content)
                    
                    # Remove every Nav Div, not just the first: the CSS
                    # link removal above is already global, so a page that
                    # somehow carries the block twice must not keep one
                    # unstyled copy. Count only real div tags -- "<divx>"
                    # is a different element, and a quoted attribute value
                    # may contain ">".
                    start_marker = '<div id="arklib-global-nav">'
                    div_tag = re.compile(
                        r"</?div\b(?:[^>\"']|\"[^\"]*\"|'[^']*')*>",
                        flags=re.IGNORECASE)
                    while start_marker in content:
                        start_idx = content.find(start_marker)
                        open_divs = 0
                        end_idx = None
                        for tag in div_tag.finditer(content, start_idx):
                            if tag[0].startswith("</"):
                                open_divs -= 1
                            elif not tag[0].endswith("/>"):
                                open_divs += 1
                            if open_divs == 0:
                                end_idx = tag.end()
                                break
                        if end_idx is None:
                            # An unclosed nav block is not a successful
                            # revert: leaving it in place while reporting
                            # success ships the nav this script exists to
                            # remove. Fail like an unreadable page.
                            raise ValueError(
                                f"unclosed arklib-global-nav block in {file_path}")
                        content = content[:start_idx] + content[end_idx:]

                    with open(file_path, "w", encoding="utf-8") as f:
                        f.write(content)
                        
                except Exception as e:
                    # Keep reverting the remaining pages, but do not let
                    # the run report success while this page still has nav.
                    errors.append(f"Error processing {file_path}: {e}")
    if errors:
        raise RuntimeError("\n".join(errors))

if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: uv run --no-project --python 3.12 python revert_nav.py <target_directory>")
        sys.exit(1)
        
    target_dir = sys.argv[1]
    if not os.path.isdir(target_dir):
        print(f"Error: {target_dir} is not a directory", file=sys.stderr)
        sys.exit(1)
    revert_nav(target_dir)
