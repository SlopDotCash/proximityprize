# Pricing a unit difference by its parent

The [half-rate pole construction](mca-pole.md) gives the following upper
bounds on the first failing MCA error count at length $2^{30}$, tolerance
$2^{-128}$, every smooth domain and every positive interleaving width.
Here $q$ is the field size and $P_{\rm BLS}$ is the BLS12-381 scalar prime.

| Field size | Additional patterns $k$ | Total patterns $N$ | Gain $g$ | First failure by |
|---|---:|---:|---:|---:|
| $q<2^{256}$ | 643 | 104,782 | 20 | 520,093,677 |
| $q\le 2^{255}$ | 9,680 | 38,539 | 54 | 520,093,643 |
| $q\le P_{\rm BLS}$ | 4,266 | 33,125 | 63 | 520,093,634 |

Use size 131 and target seven on every path. The lowest sibling
differences vanish. At the other five levels, from the root down,
charge a unit difference **18, 17, 17, 17, 19** respectively. When the
parent has a unit difference and this node is its less occupied child,
subtract **4, 3, 4, 4** respectively on the four non-root levels.
A zero difference is free and a double costs 70. Each subtree thus
needs just one bit from its parent. The signed pattern determines the
price even when several masks realize it.

## Counting and selecting

The [mask recurrence](../../../ArkLib/Research/ProximityGap/Frontier/McaPoleAdjacency.lean)
uses the same size and price variables as the [original count](mca-pole.md#a-count-with-two-bands).
When the two child occupancies differ by one, use the discounted
subtree table only on the smaller side. The
[pattern recurrence](../../../ArkLib/Research/ProximityGap/Frontier/McaPoleAdjacencyPatterns.lean)
starts at 1. If $U,V$ are the ordinary and discounted child polynomials
and $c$ is the current unit price, the new polynomial is
$(1+2X^{70})U^2+2X^c UV$. The two unit signs exchange the children.

| Price set | Patterns | Masks |
|---|---:|---:|
| 0–69 except 53, 55, 57 | 104139 | 86760049213658200505705942209282707739872 |
| 53 | 10080 | 5528352360945206907837522227323240366080 |
| 0–67 except 51, 53, 55, 56, 57, 66 | 28859 | 36212123455340369842722243670659468557536 |
| 66 | 19296 | 14640886041803200201353223894189267673088 |

Use the first two rows for the full range and the last two for both
smaller ranges. Write $(a,u),(b,v)$ for the corresponding counts.
Keep all masks in the first row and the $k$ most populous signatures
from the second. Averaging retains at least $u+kv/b$ masks, enough
for $256(B_*+256)$ with $B_*$ equal to $2^{128}$, $2^{127}$ or
$\lfloor P_{\rm BLS}/2^{128}\rfloor$ respectively. The $N=a+k$
patterns allow at most $2N$ values at minus one after fixing the two
locator values. Hence $g=\lfloor 2^{21}/N\rfloor$ fits on that fibre
and the [pole witness](mca-pole.md#one-pair-for-all-the-labels) fails
by $520093697-g$ errors.

Run [the independent signed-pattern check](../../../scripts/probes/probe_mca_pole.py)
with `python3 -B scripts/probes/probe_mca_pole.py`. The enumeration
through absolute difference five covers every price below 70. A
double already costs 70, and six units cost at least $17+5\cdot13$.
The method matches the sorted full-range result. Finer sorting with
unequal targets gives stronger written bounds in the smaller ranges.
These are failure witnesses only. The exact first failure remains open.
