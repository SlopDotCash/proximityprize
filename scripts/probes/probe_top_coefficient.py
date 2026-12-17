"""Exact comparison at 722,236,260 joint hits. See list-top-coefficient.md.

Run as a module from the repository root. A report is a record of
the external arithmetic. Neither replay mode closes the geometry in Lean.
"""

import argparse
import json
from multiprocessing import get_context
from pathlib import Path

from scripts.probes import probe_grade25_repair as repaired
from scripts.probes import probe_retained_boundary as base
from scripts.probes import top_coefficient_low

A = 722236260
require = base.require


def dispatch(name):
    base.j.memory_limit()
    if name == "primary":
        data = base.initial_primary(A, base.TOP_CUTS)
    elif name == "affine":
        data = base.initial_affine(A, base.TOP_CUTS)
    elif name == "boundary_moments":
        data = base.boundary_moments(A, top=repaired.top)
    elif name == "boundary":
        # The two missing grade-95 rows are handled by the coefficient test.
        data = base.boundary(
            A, ((25, 96, 3420000), (26, 93, 3450000), (27, 88, 3480000))
        )
    elif name == "hard":
        data = {
            "hits": A,
            "rows": [repaired.top(A, 12, q, 95, 10, maximal=True) for q in (1, 2)],
        }
    elif name == "degree25":
        data = repaired.degree25(A)
    elif name == "low":
        data = top_coefficient_low.low_part(A)
    else:
        return base.dispatch((name, A))
    return name, data


def assemble(reports):
    """Add the two exceptional rows exactly once before the shared census."""
    specials = reports["hard"]
    require(specials["hits"] == A, "grade-95 marking")
    require(
        [
            (r["q"], r["degree"], r["w"], r["grade"], r["top_degree"], r["maximal"])
            for r in specials["rows"]
        ]
        == [(q, 25, 12, 95, 15, True) for q in (1, 2)],
        "both grade-95 maximizers",
    )
    cases = reports["degree25"]
    require(
        len(cases["replaced"]) == 4
        and len(cases["top"]) == 8
        and cases["rows"][0]["prior_signed_comparisons"] == 400,
        "degree-25 replacements",
    )
    require(
        {(r["r"], r["grade"], r["q"]) for r in cases["top"]}
        == {
            (r, mu, q) for r, mu in ((8, 97), (9, 95), (9, 96), (9, 97)) for q in (1, 2)
        },
        "all full-degree partitions",
    )
    require(
        all(
            r["surplus"] > 0 and r["charge"] <= cases["rows"][0]["charge"]
            for r in cases["top"]
        ),
        "degree-25 coefficient charges",
    )
    moments = reports["boundary_moments"]["rows"]
    require(
        [len(m["new_signed"]) for m in moments] == [10, 4, 0, 0],
        "fifteen-root coefficient census",
    )
    require(
        [r["grade"] for r in reports["low"]["joint_reserved"]] == [50, 51],
        "only realizable reserved grades",
    )
    boundary = reports["boundary"]
    rows = boundary["rows"] + specials["rows"]
    combined = dict(
        boundary,
        rows=rows,
        endpoint=max(r["least_integer_marking"] for r in rows),
        maximum_charge=max(r["charge"] for r in rows),
    )
    result = base.assemble(A, dict(reports, boundary=combined), revised=True)
    # Preserve component files exactly as supplied for independent reassembly.
    result["checks"] = reports
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--component", choices=base.COMPONENTS)
    group.add_argument("--assemble-dir", type=Path)
    parser.add_argument("--jobs", type=int, choices=(1, 2, 3, 4), default=1)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    base.j.memory_limit()
    if args.component:
        output = dispatch(args.component)[1]
    elif args.assemble_dir:
        output = assemble(
            {
                name: json.loads((args.assemble_dir / (name + ".json")).read_text())
                for name in base.COMPONENTS
            }
        )
    else:
        with get_context("spawn").Pool(args.jobs, maxtasksperchild=1) as pool:
            results = dict(pool.imap_unordered(dispatch, base.COMPONENTS, chunksize=1))
        output = assemble(results)
    args.report.write_text(
        json.dumps(output, indent=2, default=base.json_default) + "\n"
    )


if __name__ == "__main__":
    main()
