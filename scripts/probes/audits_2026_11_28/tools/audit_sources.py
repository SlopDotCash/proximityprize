"""File and module checks shared by the Lean source audit probes."""
from pathlib import Path
import sys

# Use the same module spelling and lexical rules as the integration checks.
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "integration"))
from check_consolidation import imports
from extract_downstream_extensions import NAME_RE, lexical_mask, name_components


def module_name(token: str) -> str:
    """Validate a Lean module name before using its components as paths."""
    if not NAME_RE.fullmatch(token) or any(
            part.strip("«»") in ("", ".", "..") or any(c in part for c in "/\\\0")
            for part in name_components(token)):
        sys.exit(f"invalid module name: {token!r}")
    # Preserve quotes when the bare text would change a component
    # boundary or cease to be an identifier on the next traversal.
    return ".".join(
        part[1:-1] if part.startswith("«") and "." not in part
        and NAME_RE.fullmatch(part[1:-1]) else part
        for part in name_components(token)
    )


def source_path(root: str, name: str) -> Path:
    parts = [part[1:-1] if part.startswith("«") else part
             for part in name_components(module_name(name))]
    parts[-1] += ".lean"
    path = Path(root, *parts)
    try:
        if not path.resolve().is_relative_to(Path(root).resolve()):
            sys.exit(f"module lies outside the source root: {name}")
    except (OSError, RuntimeError) as error:
        sys.exit(f"invalid source path for {name}: {error}")
    return path


def read_source(path: Path, parse):
    try:
        return parse(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        sys.exit(f"cannot read {path}: {error}")


def imported_modules(path: Path) -> list[str]:
    # External dependency sources need not be present in this checkout.
    if not path.exists():
        return []
    if not path.is_file():
        sys.exit(f"not a source file: {path}")
    return [module_name(token) for token in read_source(path, imports)]


def live_code(path: Path) -> str:
    return read_source(path, lexical_mask)[0]
