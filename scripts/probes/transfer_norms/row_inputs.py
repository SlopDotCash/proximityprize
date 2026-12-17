"""Validate transfer-norm census rows before reporting on any classes."""
import json
from pathlib import Path
import sys

from invariants import is_pencil_p


def read_rows(filename):
    path = Path(filename)
    if not path.is_file():
        sys.exit(f"not a file: {path}")
    try:
        rows = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError, RecursionError) as error:
        sys.exit(f"cannot read {path}: {error}")
    if not isinstance(rows, list) or not rows or not all(isinstance(row, dict) for row in rows):
        sys.exit(f"{path}: expected a non-empty JSON list of objects")
    return rows


def check_class(cls, n, d, p, g):
    if (not isinstance(cls, list) or len(cls) != 3
            or not all(isinstance(fibre, list) and len(fibre) == d for fibre in cls)):
        sys.exit(f"expected three fibres of size {d}")
    exponents = [i for fibre in cls for i in fibre]
    if (any(type(i) is not int or not 0 <= i < n for i in exponents)
            or len(set(exponents)) != 3 * d):
        sys.exit(f"expected disjoint fibres of exponents in [0, {n})")
    if not is_pencil_p(p, n, g, *cls):
        sys.exit(f"class is not a pencil for n={n}, p={p}, g={g}")
