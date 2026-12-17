"""Best mass on 99864 signed patterns for constant target seven, without a cost cap.

This only limits the uniform mask-count test that budgets two anchor
values per pattern. It does not bound the number of bad scalar labels.
"""

from collections import Counter

from probe_half_marked_child import bound, check, classes, most
from probe_mca_pole import WEIGHTS, rows, score


def upper(diff, u, v):
    """Relax each child by maximizing every polynomial coefficient separately."""
    total = 0
    for c in range(3):
        for b in range(3 - diff):
            a = b + diff
            left = bound(5, 7 - c - a, u)
            right = bound(5, 7 - c - b, v)
            total += (
                WEIGHTS[c]
                * WEIGHTS[a]
                * WEIGHTS[b]
                * sum(w * right.get(131 - c - a - b - i, 0) for i, w in left.items())
            )
    return total


def main():
    slots = 2**21 // 21
    counts = Counter()
    for cost in range(6):
        for weight, n, _ in rows(6, cost, 7, 7, 131):
            counts[weight] += n
    total, cutoff = most(sorted(counts.items(), reverse=True), slots)
    check(total == 84725112030084137860166271165155287784580, total)
    check(total < 256 * (2**128 + 256), total)

    # Child exchange preserves mask counts. Choose the larger occupancy
    # on the left, breaking ties by putting the lower-cost subtree first.
    # Each child has 15 variable differences of magnitude at most two.
    refined = []
    for diff in range(3):
        for u in range(31):
            for v in range(31):
                if diff + u + v <= 5 or (diff == 0 and u > v):
                    continue
                if upper(diff, u, v) <= cutoff:
                    continue
                # Every surviving case has total cost six.
                check(diff + u + v == 6, (diff, u, v))
                exact = max(
                    score(diff, left, right, 7, 7, 131)
                    for _, left in classes(5, u)
                    for _, right in classes(5, v)
                )
                check(exact <= cutoff, (diff, u, v, exact))
                refined.append((diff, u, v, exact))
    print("slots", slots, "mass", total, "cutoff", cutoff)
    print("refined", len(refined), "largest refined score", max(x[-1] for x in refined))


if __name__ == "__main__":
    main()
