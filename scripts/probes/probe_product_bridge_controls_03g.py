#!/usr/bin/env python3
"""Independent lattice, local-rank, residue and persistence controls."""

if __package__:
    from . import probe_sixteenth_combined_endgame as p
    from . import probe_multisection_prices_03f as retained
else:
    import probe_sixteenth_combined_endgame as p
    import probe_multisection_prices_03f as retained


def main():
    p.configure(213571000)
    c = p.c
    c.controls()
    p.linear.controls()
    retained.controls()
    # Additional main-chamber quartic check for the new index-six sparse complement.

    h, d, w, z = 12, 8, 6, 2
    a, b = 11, 7
    for residue in range(6):
        vals = []
        for m in range(8 + residue, 8 + residue + 36, 6):
            v = (m * a, m * b, m * (w - 2), m, m * (z - 1))
            shift = (v[0] - h, v[1] - d, v[2] - w, v[3] - 1, v[4] - z)
            vals.append(p.linear.lattice(*v) - p.linear.lattice(*shift))
        for _ in range(4):
            vals = [b - a for a, b in zip(vals, vals[1:])]
        c.require(
            all(v == p.linear.quartic(a, b, h, d, w, z) * 6**4 for v in vals),
            "index-six sparse quartic on every residue",
        )
    print("PASS six additional index-six sparse quartic lattice controls", flush=True)


if __name__ == "__main__":
    main()
