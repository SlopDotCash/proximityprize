# More fields with the extra quarter-rate agreement

The [one-site construction](quarter-padded-anchor.md) works throughout
$$
 q < (M-17)2^{128},\qquad M=183949763710312581288511557076813258547 .
$$
This cutoff is approximately $1.08115954\cdot 2^{255}$. First MCA
failure is at most **792,723,456** at quarter rate and tolerance
$2^{-128}$ on any smooth domain of length $2^{30}$ in this range,
for every positive width.

It suffices to treat $q\ge2^{255}$. Put $B=\lfloor q/2^{128}\rfloor$.
Keep $K=B+18\le M$ locators from the common product class in the
construction. Two distinct fingerprints agree at most 64 times off
the grid, since their difference is a nonzero polynomial of degree
at most 64. The collision budget satisfies
$$
 64\binom K2 = 32(B+18)(B+17)
    \le 32M(B+17) < 18(2^{128}B-256)\le 18(q-256).
$$
The strict inequality uses $B\ge 2^{127}$ and the specified $M$.
Some evaluation therefore loses at most 17 of the retained labels,
leaving more than $B$. The rest of the proof is unchanged.

[Lean checks the choice of subset, collision argument and field-size
inequalities](../../../ArkLib/Research/ProximityGap/Frontier/QuarterLabelInterval.lean).
The underlying product-class count and coding construction are separate inputs.
