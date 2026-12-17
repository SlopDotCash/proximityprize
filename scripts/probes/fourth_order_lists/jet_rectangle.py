"""Recheck the order-four contact formula in jet-rectangle.md by elimination."""

import argparse
from unittest.mock import patch

if __package__:
    from . import higher_weights as prior
else:
    import higher_weights as prior


def loss(r, u, slots):
    """Minimum z-degree forced by the rectangle and the two Euler estimates."""
    return max(r // (u + 1), r - slots * u, (r - u + slots - 1) // slots)


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    changes = {}
    weaker = []
    combined = {}
    for r, old in prior.BANDS.items():
        new = tuple(loss(r, u, 4) for u in range(r))
        combined[r] = tuple(max(x, y) for x, y in zip(old, new, strict=True))
        for u, (x, y) in enumerate(zip(old, new, strict=True)):
            if x < y:
                changes[r, u] = (x, y)
            if x > y:
                weaker.append((r, u))
    assert changes == {
        (11, 1): (6, 7),
        (12, 1): (6, 8),
        (13, 1): (7, 9),
        (14, 1): (7, 10),
        (14, 2): (5, 6),
        (15, 1): (8, 11),
        (15, 2): (5, 7),
    }
    assert len(weaker) == 10 and (11, 2) in weaker
    print("improvements", changes)
    print("keep existing entries", sorted(weaker))
    # The old verifier proves the row inclusions without the analytic formula.
    with patch.object(prior, "BANDS", combined):
        counts = [prior.bands(w) for w in range(11, 16)]
    assert counts == [(63, 170), (75, 228), (85, 286), (99, 367), (114, 452)]


if __name__ == "__main__":
    main()
