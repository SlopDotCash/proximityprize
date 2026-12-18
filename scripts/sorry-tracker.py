import os
import sys
import subprocess
import re
import argparse
import codecs
import concurrent.futures
import json
import google.generativeai as genai
import urllib.error
import urllib.parse
import urllib.request

import shutil

# lean_lexer lives next to this script; it classifies comments, strings and
# interpolation holes so a `sorry` in non-code text is never mistaken for one.
script_dir = os.path.dirname(os.path.abspath(__file__))
if script_dir not in sys.path:
    sys.path.insert(0, script_dir)
import lean_lexer

# --- ⚙️ Configuration ---
ISSUE_LABEL = 'proof wanted'
MAX_IMPORT_FILE_SIZE = 25000  # Max size in bytes for an imported file to be included in the context.
FETCH_TIMEOUT_SEC = 30
MAX_REFERENCE_BYTES = 1_000_000  # Reference text goes into the model prompt.
USER_AGENT = "ArkLib-sorry-tracker/1.0"

# An `import` command: optional `public`/`meta` modifiers, the `import`
# keyword, an optional `all`, then the module names on that line (possibly
# none: the list may continue on the following lines). Same grammar as
# `parse_imports` in `scripts/audit-changed-modules.py`.
IMPORT = re.compile(
    r"^[ \t]*(?:(?:public|meta)[ \t]+)*import\b(?:[ \t]+all(?=\s|$))?[ \t]*(.*)$")
# A continuation line that starts with one of these is the next command, not
# another module name. Same list as `scripts/check-research-boundary.py`:
# `attribute`, `export`, `deriving`, `syntax` and `macro_rules` head commands
# whose arguments may name a local module (e.g. `attribute [simp]
# ArkLib.Foo`), a leading `@[...]` line is an attribute, and `seal`/`unseal`
# and `include`/`omit` take bare-name argument lists; without them the walk
# swallows those tokens as phantom imports and reads the named files into
# the prompt.
NEXT_COMMAND = re.compile(
    r"(?:@\[|(?:public|meta|import|open|namespace|end|section|theorem|lemma|def|axiom|"
    r"opaque|abbrev|noncomputable|private|protected|instance|example|inductive|"
    r"structure|class|coinductive|mutual|variable|variables|universe|universes|prelude|module|set_option|#|"
    r"attribute|export|deriving|syntax|macro_rules|scoped|local|notation|notation3|macro|elab|elab_rules|infixl|infixr|infix|prefix|postfix|initialize|builtin_initialize|"
    r"unsafe|partial|nonrec|alias|declare_syntax_cat|simproc|seal|unseal|include|omit|add_decl_doc)\b)")
# One module-name component: a plain identifier or a `«…»` quoted one.
_COMPONENT = r"(?:[A-Za-z_][A-Za-z0-9_'!?]*|«[^»]*»)"
MODULE_NAME = re.compile(_COMPONENT + r"(?:\." + _COMPONENT + r")*")
# The `sorry` tactic/term itself, not a longer identifier that merely starts
# with it: `'`/`!`/`?`/subscripts continue a Lean identifier (`sorry'` is an
# ordinary name), and a preceding `.` makes it a qualified name (`Foo.sorry`
# references a declaration). A plain `\bsorry\b` matches both, filing a bogus
# proof-obligation issue for a complete proof.
SORRY_RE = re.compile(r"(?<![\w'.«])sorry(?![\w'!?\u2080-\u209c\u1d62-\u1d6a\u2c7c])")


def _import_tokens(line: str) -> list[str]:
    """Module names on one import (continuation) line, skipping a leading `all`.

    A trailing `--` comment is stripped first, and only module-shaped tokens
    are kept, so comment prose never becomes a phantom module lookup.
    """
    text = line.split("--", 1)[0]
    tokens = text.split()
    if tokens and tokens[0] == "all":
        tokens = tokens[1:]
    return [token for token in tokens if MODULE_NAME.fullmatch(token)]


def _is_import_continuation(line: str) -> bool:
    """Whether `line` can still be part of an import list.

    Only a line whose every token is a module name can continue the list
    (the guard the sibling import walks in check-research-boundary.py and
    check_consolidation.py apply). A command whose head is an ordinary
    identifier -- `register_option foo : ArkLib.Data.Nat := true`,
    `proof_wanted theorem t : ArkLib.Data.Nat := by sorry` -- starts with
    no NEXT_COMMAND keyword, so without this guard the walk swallowed it
    and read the module it names as a further import, pulling that file
    into the issue context. Comments are trivia, and a quoted component
    may hold a space (`«a b».Foo` is one module name).
    """
    text = re.sub(r"/-.*?-/", " ", line.split("--", 1)[0])
    tokens = []
    pending = ""
    for token in text.split():
        if pending:
            token = f"{pending} {token}"
            pending = ""
        if "«" in token and "»" not in token.rsplit("«", 1)[1]:
            pending = token
            continue
        tokens.append(token)
    if pending:
        tokens.append(pending)
    if tokens and tokens[0] == "all":
        tokens = tokens[1:]
    return all(MODULE_NAME.fullmatch(token) for token in tokens)


# --- Helper Functions ---

def check_dependencies():
    """Checks if required command-line tools are installed."""
    if not shutil.which("gh"):
        print("❌ Error: The GitHub CLI ('gh') is not installed or not in your PATH.", file=sys.stderr)
        print("   Please install it from https://cli.github.com/", file=sys.stderr)
        sys.exit(1)
    if not shutil.which("gcloud"):
        print("⚠️  Warning: The Google Cloud SDK ('gcloud') is not found in your PATH.", file=sys.stderr)
        print("   If you experience authentication issues, installing it may help:", file=sys.stderr)
        print("   https://cloud.google.com/sdk/docs/install", file=sys.stderr)

def fetch_urls_content(urls: list[str]) -> str:
    """Fetches content from a list of URLs and returns the combined text."""
    if not urls:
        return ""

    print(f"📚 Fetching content from {len(urls)} reference URL(s)...")

    chunks: list[str] = []
    failures: list[str] = []
    for url in urls:
        # A reference is a webpage or PDF: urllib would also open file:// and
        # ftp:// URLs, reading local files into the model prompt.
        parsed = urllib.parse.urlparse(url)
        if parsed.scheme not in {"http", "https"} or not parsed.netloc:
            failures.append(f"{url}: only http(s) reference URLs are allowed")
            continue
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=FETCH_TIMEOUT_SEC) as resp:
                # Re-check the final URL before reading anything into the prompt.
                final = urllib.parse.urlparse(resp.geturl())
                if final.scheme not in {"http", "https"} or not final.netloc:
                    failures.append(
                        f"{url}: redirect to non-http(s) URL is not allowed"
                    )
                    continue
                raw = resp.read(MAX_REFERENCE_BYTES + 1)
            if len(raw) > MAX_REFERENCE_BYTES:
                failures.append(
                    f"{url}: reference exceeds {MAX_REFERENCE_BYTES} bytes"
                )
                continue
            text = raw.decode("utf-8", errors="replace")
            chunks.append(f"--- Content from {url} ---\n{text}")
        except (urllib.error.URLError, TimeoutError, ValueError) as e:
            failures.append(f"{url}: {e}")

    if failures:
        print("❌ Failed to fetch one or more reference URLs:", file=sys.stderr)
        for msg in failures:
            print(f"   {msg}", file=sys.stderr)
        sys.exit(1)

    return "\n\n".join(chunks)



def find_and_read_imports(file_content: str, repo_root: str, web_search: bool) -> str:
    """Finds all Lean imports, resolves them to files, and returns their concatenated content.

    Lean's import grammar is `public? meta? "import " all? ident`: the
    modifiers, the `all` keyword, several module names on one line, and module
    names on the lines after a bare `import` are all part of one command, so
    they are all collected here (continuation lines run until a line starting
    with a command keyword).
    """
    imported_content = []

    # A pre-computed map of the first part of an import to its package directory.
    # Lake package directories keep their require name (`CompPoly`, `mathlib`),
    # while the import root may differ in case (`CompPoly`, `Mathlib`), so look
    # the name up exactly first and fall back to a case-insensitive match:
    # `str.capitalize()` lowercases the tail and never matches `CompPoly`,
    # `VCVio`, `PolyFun` or `ProofWidgets`.
    package_map = {}
    package_map_folded = {}
    lake_packages_path = os.path.join(repo_root, '.lake', 'packages')
    if os.path.isdir(lake_packages_path):
        for package_name in os.listdir(lake_packages_path):
            path = os.path.join(lake_packages_path, package_name)
            package_map[package_name] = path
            package_map_folded.setdefault(package_name.casefold(), path)

    live, _exhausted = lean_lexer.live_text(file_content)
    modules = [name for _, name in lean_lexer.import_tokens(live)
               if MODULE_NAME.fullmatch(name)]
    for import_path_str in modules:
        # A quoted component is one component even if it holds a `.`
        # (`«a.b».Foo`), and its quotes are not part of the file name:
        # `«my-module».Foo` lives at `my-module/Foo.lean`, so split the
        # name into its components and unquote each before the lookup.
        import_parts = [
            part[1:-1] if part.startswith("«") and part.endswith("»") else part
            for part in re.findall(_COMPONENT, import_path_str)
        ]

        # A quoted component can spell `..`, contain `/`, or be absolute;
        # joined unchecked it would read a file outside the checkout into
        # the model prompt. Reject such components outright, and require
        # the resolved file to stay under the base it was found through
        # (a symlinked file must not escape either).
        if any(part in ('', '.', '..') or '/' in part or '\\' in part
               for part in import_parts):
            print(f"⚠️  Refusing import with path-escaping component: "
                  f"{import_path_str}", file=sys.stderr)
            continue

        relative_path = os.path.join(*import_parts) + '.lean'

        def contained(base: str) -> str | None:
            candidate = os.path.join(base, relative_path)
            if not os.path.isfile(candidate):
                return None
            resolved = os.path.realpath(candidate)
            if os.path.commonpath([resolved, os.path.realpath(base)]) \
                    != os.path.realpath(base):
                return None
            return candidate

        full_path = None

        # 1. Check dependencies
        if import_parts:
            package_root = package_map.get(import_parts[0])
            if package_root is None:
                package_root = package_map_folded.get(import_parts[0].casefold())
            if package_root is not None:
                full_path = contained(package_root)

        # 2. Check project root and src/
        if not full_path:
            full_path = contained(repo_root) or contained(
                os.path.join(repo_root, 'src'))

        if full_path:
            try:
                with open(full_path, 'r', encoding='utf-8') as f:
                    content = f.read()
                    if len(content) < MAX_IMPORT_FILE_SIZE:
                        imported_content.append(f"\n---\n-- Content from: {import_path_str}\n---\n{content}")
                    else:
                        print(f"⚠️  Skipping large import: {import_path_str}")
            except OSError as e:
                print(f"⚠️  Could not read import file {full_path}: {e}", file=sys.stderr)
        elif web_search:
            print(
                f"⚠️  Could not resolve import '{import_path_str}'; "
                "web-search fallback is not implemented.",
                file=sys.stderr,
            )
        else:
            print(f"⚠️  Could not find imported file for: {import_path_str}")

    return "".join(imported_content)


def _live_lines(full_file_content: str) -> list[str] | None:
    """Live-code lines of a Lean file, or None when lexing is ambiguous.

    `lean_lexer.live_text` blanks every character that is code in no reading
    (comments, docstrings, string/char/raw-string text, quoted names) while
    keeping interpolation-hole contents live, so a `sorry` in a comment or a
    string literal never counts and a `sorry` in a hole still does. When the
    lexer cannot decide (exhausted ambiguity budget) we return None and the
    caller fails open, reporting the candidate as before.
    """
    live, exhausted = lean_lexer.live_text(full_file_content)
    if exhausted:
        return None
    return live.splitlines()


def run_command(command):

    """Runs a command and returns its stdout, exiting on failure."""
    try:
        result = subprocess.run(
            command, check=True, capture_output=True, text=True, encoding='utf-8'
        )
        return result.stdout.strip()
    except subprocess.CalledProcessError as e:
        print(f"❌ Error running command: {' '.join(command)}\n{e.stderr}", file=sys.stderr)
        sys.exit(1)

def generate_ai_analysis(code_snippet: str, full_file_content: str, model_name: str, imports_context: str, reference_context: str) -> str:
    """Calls the Gemini API to generate a detailed analysis of a proof obligation."""
    print(f"🤖 Calling Gemini API ({model_name}) for detailed analysis...")
    try:
        model = genai.GenerativeModel(model_name)
        
        # Conditionally add the reference context to the prompt
        reference_section = ""
        if reference_context:
            reference_section = f"**External Reference Content:**\n```\n{reference_context}\n```\n\n"

        prompt = (
            "You are an expert in Lean 4 and formal mathematics. Your task is to help a user by providing a detailed "
            "comment for a proof obligation marked with `sorry`.\n\n"
            "Your response must be a markdown-formatted comment with exactly three sections. "
            "**Do not write the full proof.** Your goal is to guide the user.\n\n"
            "1.  `### Statement Explanation`: Explain what the theorem/definition states in clear, simple terms. Describe the goal and the hypotheses.\n"
            "2.  `### Context`: Explain how this statement relates to other definitions or theorems in the file, imported files, or any provided external references. For example, mention if it's a key lemma for a larger proof, if it generalizes another concept, or if it connects two different ideas.\n"
            "3.  `### Proof Suggestion`: Provide a high-level, step-by-step suggestion for how to approach the proof. Mention relevant tactics (like `simp`, `rw`, `cases`, `induction`) and specific lemmas from the provided file content that might be useful. Do not write the full proof code.\n\n"
            "---\n\n"
            "### Example\n\n"
            "**Full File Content:**\n"
            "```lean\n"
            "import Mathlib.Data.Nat.Prime\n\n"
            "def is_even (n : ℕ) : Prop :=\n"
            "  ∃ k, n = 2 * k\n\n"
            "theorem even_plus_even (a b : ℕ) (ha : is_even a) (hb : is_even b) : is_even (a + b) := by\n"
            "  sorry\n"
            "```\n\n"
            "**Declaration with `sorry`:**\n"
            "```lean\n"
            "theorem even_plus_even (a b : ℕ) (ha : is_even a) (hb : is_even b) : is_even (a + b) := by\n"
            "  sorry\n"
            "```\n\n"
            "**Your Ideal Response:**\n"
            "```markdown\n"
            "### Statement Explanation\n"
            "This theorem states that for any two natural numbers `a` and `b`, if both `a` and `b` are even, then their sum `a + b` is also even.\n\n"
            "### Context\n"
            "This is a fundamental property of even numbers and relies on the definition `is_even` provided in the same file. It's a basic building block for number theory proofs.\n\n"
            "### Proof Suggestion\n"
            "1.  Start by using the `unfold is_even` tactic to expand the definition of `is_even` in the hypotheses `ha` and `hb` and the goal.\n"
            "2.  This will give you two witnesses, let's say `k_a` and `k_b`, such that `a = 2 * k_a` and `b = 2 * k_b`.\n"
            "3.  Substitute these equations into the goal `is_even (a + b)`.\n"
            "4.  The goal will become `∃ k, 2 * k_a + 2 * k_b = 2 * k`.\n"
            "5.  Use the `ring` tactic or factor out the 2 to show that you can provide `k_a + k_b` as the witness for the existential quantifier.\n"
            "```\n\n"
            "---\n\n"
            "### User Request\n\n"
            f"**Full File Content:**\n```lean\n{full_file_content}\n```\n\n"
            f"**Imported Files Content:**\n```lean\n{imports_context}\n```\n\n"
            f"{reference_section}"
            f"**Declaration with `sorry`:**\n```lean\n{code_snippet}\n```"
        )
        
        response = model.generate_content(prompt)
        return response.text.strip()
    except Exception as e:
        print(
            f"⚠️ Warning: Gemini API call failed. Have you run 'gcloud auth application-default login'?",
            f"\n   Error: {e}",
            file=sys.stderr
        )
        return ""


def create_github_issue(title: str, body: str, repo_name: str, label: str, stable_id: str):
    """
    Uses the GitHub CLI to create an issue, checking for duplicates using a targeted search for a stable ID.
    """
    # 1. Check if an issue with our stable ID already exists.
    id_comment = f"<!-- sorry-tracker-id: {stable_id} -->"
    search_query = f'"{id_comment}" in:body repo:{repo_name} is:open'

    # Do NOT use run_command() here: it exits the whole process on failure,
    # so a transient `gh` error (network, auth, rate limit) during the
    # duplicate check would abort the tracker run instead of skipping this
    # one issue. `gh issue list` exits 0 with `[]` when nothing matches.
    try:
        result = subprocess.run(
            ["gh", "issue", "list",
             "--search", search_query,
             "--json", "number"],  # We only need to know if it exists.
            check=True, capture_output=True, text=True, encoding="utf-8",
        )
        existing_issues = result.stdout.strip()

        # If the command returned anything, it means an issue was found.
        if existing_issues and existing_issues != "[]":
            # We can even parse the JSON to get the issue number for a more informative message.
            issue_number = json.loads(existing_issues)[0]["number"]
            print(f"⚠️  Issue #{issue_number} already exists for '{stable_id}'. Skipping.")
            return

    except subprocess.CalledProcessError as e:
        print(f"❌ Error checking for existing issues: {e.stderr}", file=sys.stderr)
        return  # Do not proceed if the check failed.
    except (ValueError, KeyError, IndexError, TypeError) as e:
        # Unparseable `gh` output: fail closed rather than creating a
        # possible duplicate.
        print(f"❌ Error checking for existing issues: unexpected output: {e}",
              file=sys.stderr)
        return

    # 2. If no duplicates were found, create the new issue.
    full_body = f"{body}\n\n{id_comment}"
    command = [
        "gh", "issue", "create",
        "--title", title,
        "--body", full_body,
        "--label", label
    ]
    try:
        subprocess.run(command, check=True, capture_output=True, text=True, encoding='utf-8')
        print(f"✅ Successfully created issue: '{title}'")
    except subprocess.CalledProcessError as e:
        print(f"❌ Failed to create GitHub issue.\nTitle: {title}\nError: {e.stderr}", file=sys.stderr)




def _qualified_decl_name(lines: list[str], decl_line_num: int, decl_name: str,
                         raw_lines: list[str] | None = None) -> str:
    if not decl_name:
        return ""
    if decl_name.startswith("_root_."):
        return decl_name[len("_root_."):]
    scopes: list[tuple[str, str]] = []
    component = re.compile(r"«[^»]*»|[^.«»\s]+")
    name_at = re.compile(lean_lexer.NAME)
    for index, line in enumerate(lines[:max(decl_line_num - 1, 0)]):
        raw = raw_lines[index] if raw_lines and index < len(raw_lines) else line
        stripped = line.strip()
        raw_stripped = raw.strip()
        namespace = re.match(r"(?:(?:public|private|protected)\s+)?namespace\s+", stripped)
        section = re.match(r"section(?:\s+|$)", stripped)
        end = re.match(r"end(?:\s+|$)", stripped)
        if namespace:
            name = name_at.match(raw_stripped, namespace.end())
            if name:
                scopes.extend(("namespace", part)
                              for part in component.findall(name.group(0)))
        elif section:
            name = name_at.match(raw_stripped, section.end())
            if name:
                scopes.extend(("section", part)
                              for part in component.findall(name.group(0)))
            else:
                scopes.append(("section", ""))
        elif re.match(r"mutual(?:\s|$)", stripped):
            scopes.append(("mutual", ""))
        elif end and scopes:
            name = name_at.match(raw_stripped, end.end())
            if not name:
                scopes.pop()
            else:
                matching = [
                    scope_index
                    for scope_index, (scope, label) in enumerate(scopes)
                    if label == name.group(0) or ".".join(
                        part for kind, part in scopes[scope_index:] if kind == scope
                    ) == name.group(0)
                ]
                if matching:
                    del scopes[matching[-1]:]
    prefix = [label for scope, label in scopes if scope == "namespace"]
    return ".".join([*prefix, decl_name])


def find_sorries_in_diff(diff_file_path: str, repo_root: str, web_search: bool) -> list[dict]:
    """Parses a git diff, finds newly added 'sorry's, and extracts their context."""
    sorries_to_process = []
    
    decl_regex = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*"
        r"(?:(?:public|private|protected|noncomputable|partial|unsafe|scoped|local|meta)\s+)*"
        r"(theorem|lemma|def|instance|example|opaque|abbrev|inductive|structure)\b"
    )
    name_extract_regex = re.compile(r"\s+(" + lean_lexer.NAME + ")")

    hunk_regex = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,\d+)? @@")
    current_file = ""
    # Line number in the post-image file, from the current hunk header.
    # Searching the file for the added text instead would match the first
    # identical line (e.g. an earlier bare `sorry`) and misattribute it.
    new_line_num = None
    # Live-code lines per file, computed lazily; see the check below.
    live_lines_by_file: dict[str, list[str] | None] = {}
    with open(diff_file_path, 'r', encoding='utf-8') as f:
        lines = f.readlines()

    for i, line in enumerate(lines):
        if line.startswith("diff --git"):
            # The post-image path is taken from the `+++` header below:
            # git C-quotes non-ASCII paths here
            # (`diff --git "a/ArkLib/Caf\\303\\251.lean" ...`), and
            # splitting this line left a trailing quote on the name, so
            # it no longer ended in `.lean` and the file was skipped.
            current_file = ""
            new_line_num = None
            continue

        if new_line_num is None and line.startswith("+++ "):
            raw_path = line[4:].rstrip("\n")
            if len(raw_path) >= 2 and raw_path.startswith('"') and raw_path.endswith('"'):
                raw_path = codecs.escape_decode(
                    raw_path[1:-1].encode("utf-8"))[0].decode(
                        "utf-8", errors="surrogateescape")
            current_file = raw_path[2:] if raw_path.startswith("b/") else ""
            continue

        hunk = hunk_regex.match(line)
        if hunk:
            new_line_num = int(hunk.group(1))
            continue

        if new_line_num is None:
            continue  # diff headers before the first hunk

        added_line_num = new_line_num
        if line.startswith('-') or line.startswith('\\'):
            continue  # removed lines and "\ No newline" markers take no post-image line
        new_line_num += 1

        if not current_file.endswith(".lean"):
            continue

        if line.startswith('+') and SORRY_RE.search(line):
            # We found a new sorry. Now we need its context from the full file.
            sorry_line_num = added_line_num

            full_file_path = os.path.join(repo_root, current_file)
            repo_real = os.path.realpath(repo_root)
            if os.path.commonpath(
                    [os.path.realpath(full_file_path), repo_real]) != repo_real:
                print(f"⚠️ Diff path escapes the repository: {current_file}",
                      file=sys.stderr)
                continue
            if not os.path.exists(full_file_path):
                print(f"⚠️ Could not find file from diff: {full_file_path}", file=sys.stderr)
                continue

            with open(full_file_path, 'r', encoding='utf-8') as f_full:
                full_file_lines = f_full.readlines()

            # The hunk header gives the added line's number in the new file
            # directly; the file may have moved on since the diff was made.
            if sorry_line_num < 1 or sorry_line_num > len(full_file_lines):
                print(f"⚠️ Added sorry line {sorry_line_num} is outside the current "
                      f"file: {current_file}", file=sys.stderr)
                continue

            # Only a `sorry` in live code is a proof obligation. The old
            # check looked for `--` on the added line, which got this wrong
            # in both directions: a `sorry` in a string literal or a block
            # comment has no `--` before it (bogus issue), while a real
            # `sorry` after a string containing `--` was dropped (missing
            # issue). Lex the full file instead: comments, docstrings and
            # string text are blanked, interpolation holes stay live.
            if full_file_path not in live_lines_by_file:
                live_lines_by_file[full_file_path] = _live_lines("".join(full_file_lines))
            live_lines = live_lines_by_file[full_file_path]
            if (
                live_lines is not None
                and 1 <= sorry_line_num <= len(live_lines)
                and not SORRY_RE.search(live_lines[sorry_line_num - 1])
            ):
                continue

            # Now find the declaration header for this sorry in the full file
            decl_name_only = ""
            current_decl_linenum = 0
            # Start at the sorry's own line so a one-line public theorem
            # is attributed to itself. Match the keyword in live code to
            # skip declarations in comments. Read the name in the raw text:
            # the lexer blanks quoted components such as A.«foo bar».
            for k in range(sorry_line_num - 1, -1, -1):
                line = full_file_lines[k]
                header = decl_regex.match(live_lines[k] if live_lines and k < len(live_lines) else line)
                if header:
                    current_decl_linenum = k + 1
                    name = name_extract_regex.match(line, header.end())
                    if name:
                        decl_name_only = name.group(1)
                    break

            start_line = current_decl_linenum if current_decl_linenum > 0 else sorry_line_num
            # Ensure snippet end is not out of bounds
            end_line_num = min(sorry_line_num, len(full_file_lines))
            full_snippet = "".join(full_file_lines[start_line - 1 : end_line_num])
            full_file_content = "".join(full_file_lines)

            imports_context = find_and_read_imports(full_file_content, repo_root, web_search)
            qualified_name = _qualified_decl_name(
                live_lines if live_lines else full_file_lines,
                current_decl_linenum, decl_name_only, full_file_lines)
            sorries_to_process.append({
                "file_path": current_file,
                "line_num": sorry_line_num,
                "decl_name": decl_name_only,
                "stable_id": (f"{qualified_name}@{current_file}" if qualified_name
                              else f"@{current_file}:{sorry_line_num}"),
                "snippet": full_snippet,
                "full_content": full_file_content,
                "imports_context": imports_context
            })

    return sorries_to_process

def process_sorries(sorries: list[dict], repo_name: str, reference_context: str, args):
    """Processes a list of sorries, generating AI analysis and creating GitHub issues."""
    with concurrent.futures.ThreadPoolExecutor() as executor:
        future_to_sorry = {
            executor.submit(generate_ai_analysis, s['snippet'], s['full_content'], args.model, s['imports_context'], reference_context): s 
            for s in sorries
        }
        for future in concurrent.futures.as_completed(future_to_sorry):
            sorry_info = future_to_sorry[future]
            try:
                ai_analysis = future.result()
                
                title = f"Proof obligation for `{sorry_info['decl_name']}` in `{sorry_info['file_path']}`"
                if not sorry_info['decl_name']:
                    title = f"Proof obligation in `{sorry_info['file_path']}` near line {sorry_info['line_num']}"

                analysis_section = ""
                if ai_analysis:
                    analysis_section = f"\n\n**🤖 AI Analysis:**\n{ai_analysis}"

                body = (
                    f"A proof in `{sorry_info['file_path']}` contains a `sorry`.{analysis_section}\n\n"
                    f"**Goal:** Replace the `sorry` with a complete proof.\n\n"
                    f"[Link to the sorry on GitHub](https://github.com/{repo_name}/blob/master/{sorry_info['file_path']}#L{sorry_info['line_num']})\n\n"
                    f"**Code Snippet:**\n```lean\n{sorry_info['snippet']}\n```"
                )
                
                # Generate the stable ID
                stable_id = sorry_info.get("stable_id") or (
                    f"{sorry_info['decl_name']}@{sorry_info['file_path']}")
                
                create_github_issue(title, body, repo_name, args.label, stable_id)
            except Exception as exc:
                print(f"❌ Error processing {sorry_info['file_path']}: {exc}", file=sys.stderr)


class _SingleValueAction(argparse.Action):
    """Store one value, refusing a repeated scalar option.

    Plain ``store`` is last-wins, so a repeated scalar option silently
    re-aims the run at the second value and drops the first. Each such
    option names one value, so a second spelling is ambiguous, not an
    override. Seen options are tracked on the parser, not the namespace,
    so ``vars(args)`` stays exactly the declared options.
    """

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(parser, "_seen_single_options", None)
        if seen is None:
            seen = set()
            parser._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, values)


class _SingleFlagAction(argparse.Action):
    """Store ``True``, refusing a repeated flag.

    Plain ``store_true`` silently accepts a duplicated flag, so a
    duplicated flag in a scripted invocation is indistinguishable from
    a single deliberate one. The flag names one switch, so a second
    spelling is ambiguous, not an override.
    """

    def __init__(self, option_strings, dest, default=False, required=False,
                 help=None):
        super().__init__(
            option_strings=option_strings, dest=dest, nargs=0,
            const=True, default=default, required=required, help=help,
        )

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(parser, "_seen_single_options", None)
        if seen is None:
            seen = set()
            parser._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, True)

# --- Main Logic ---

def main():
    check_dependencies()
    parser = argparse.ArgumentParser(
        description="Find new 'sorry' statements in a git diff and create GitHub issues.",
        allow_abbrev=False,
    )
    parser.add_argument(
        "--diff-file",
        action=_SingleValueAction,
        required=True,
        help="The path to the diff file containing the changes to analyze."
    )
    parser.add_argument(
        "--dry-run",
        action=_SingleFlagAction,
        help="Simulate the script's execution without calling APIs or creating issues."
    )
    parser.add_argument(
        "--label",
        action=_SingleValueAction,
        default=ISSUE_LABEL,
        help=f"The GitHub issue label to use (default: '{ISSUE_LABEL}')."
    )
    parser.add_argument(
        "--model",
        action=_SingleValueAction,
        default='gemini-2.5-pro',
        help="The Gemini model to use for analysis (default: 'gemini-2.5-pro')."
    )
    parser.add_argument(
        '--reference-url',
        action='append',
        metavar='URL',
        help='A URL to a PDF or webpage to be used as context. Can be specified multiple times.'
    )
    parser.add_argument(
        '--web-search',
        action=_SingleFlagAction,
        help='Enable web search as a fallback for finding definitions.'
    )
    args = parser.parse_args()

    repo_root = os.getcwd()
    
    repo_name = run_command(["gh", "repo", "view", "--json", "nameWithOwner", "--jq", ".nameWithOwner"])
    
    print(f"✅ Detected repository: {repo_name}")
    
    reference_context = fetch_urls_content(args.reference_url if args.reference_url else [])
    
    print(f"🔎 Scanning for new 'sorry' statements in '{args.diff_file}'...")
    print("----------------------------------------------------")

    sorries_to_process = find_sorries_in_diff(args.diff_file, repo_root, args.web_search)

    if not sorries_to_process:
        print("✅ No new 'sorry' statements found in the diff.")
        return

    if args.dry_run:
        print("DRY RUN: Would process the following new sorries:")
        for sorry in sorries_to_process:
            print(f"  - {sorry['file_path']}:{sorry['line_num']} ({sorry['decl_name'] or 'task'})")
        return
    
    process_sorries(sorries_to_process, repo_name, reference_context, args)

    print("----------------------------------------------------")
    print("🎉 All done! Named issues have been created.")

if __name__ == "__main__":
    main()
