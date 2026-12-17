"""Low weights in the retained boundary comparison."""

from unittest.mock import patch

from scripts.probes import probe_retained_boundary as prior
from scripts.probes.fourth_order_lists import fibre_low_weight as low


def low_part(A):
    """Use the actual weight and degree ranges for the fifteen-root descent."""
    prior.require(__debug__ and A == 722236260, "marking and assertions")
    old = low.af.s.old
    signed, mass = old.signed, low.cd.mass
    masses, margins = {}, {}

    def actual_mass(sp, d, w, q, grade):
        if sp != prior.MOMENT_SOURCE or (d, w, q, grade) != (23, 9, 1, 85):
            return mass(sp, d, w, q, grade)
        # The inherited mass uses the retained degree. For weight nine the
        # actual degree is at least 24. Weight ten can retain degree 23.
        prior.require(low.af.s.LOW == {9: 24, 10: 22}, "low degree ranges")
        for degree, weight in ((24, 9), (23, 10)):
            masses[weight] = mass(sp, degree, weight, 1, grade)
        return max(masses.values())

    def larger_signed(d, w, q, r, part, mu, row):
        if (d, w, r, part) != (25, 10, 6, (1,) * 11 + (2,) * 4):
            return signed(d, w, q, r, part, mu, row)
        board = (200000, 168052, 271976, 33928)
        prior.require(row[0] == [50000, 42013, 67994, 8482], "old board")
        value = tuple(signed(d, w, q, r, part, mu, [board, *row[1:]]))
        prior.require(min(value) > 0, ("larger signed", q, mu))
        margins[q, mu] = min(value)
        return iter(value)

    with (
        patch.object(low.cd, "mass", actual_mass),
        patch.object(old, "signed", larger_signed),
    ):
        result = prior.low_part(A, exact_degree=True)
    prior.require(
        margins.keys() == {(q, g) for q in (1, 2) for g in range(87, 96)},
        "larger signed coverage",
    )
    prior.require(masses.keys() == {9, 10}, "two fifteen-root shifts")
    result["larger_signed_margins"] = [
        [q, g, v] for (q, g), v in sorted(margins.items())
    ]
    result["fifteen_root_mass"] = masses
    return result
