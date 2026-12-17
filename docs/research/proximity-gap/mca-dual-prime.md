# Using both anchors in the exceptional-prime bound

Combine the two-anchor construction in
[mca-pole-derivative.md](mca-pole-derivative.md) with the norm count
of its last section. The hypotheses are unchanged: $2^{254}\le p<2^{256}$
prime and $2^{30}\mid p-1$, arbitrary cosets and positive widths,
half rate. Each row has a separate exceptional set.

| Range | Shifts per pole | Extra sites | First MCA failure by | Exceptional primes fewer than |
|---|---:|---:|---:|---:|
| Full | 3775 | 1111 | 520092586 | $2^{126}$ |
| Full | 3777 | 1110 | 520092587 | $2^{120}$ |
| Full | 3779 | 1109 | 520092588 | $2^{119}$ |
| Upper limit $2^{255}$ | 1888 | 2221 | 520091476 | $2^{121}$ |
| Upper limit $2^{255}$ | 1889 | 2220 | 520091477 | $2^{120}$ |

Use exactly the masks with at most seven empty sibling blocks and
$z^{32}$ excluded, as in the two-anchor count. Before reduction,
for each pole separately there are at least $D_7$ pairs of original
phase and formal vector, by reindexing the $-1$ pole's phase under
the involution. Hence one phase has at least
$$
 M=\left\lceil2D_7/512\right\rceil
  =90141800925247843355251607523557376
$$
vectors across the two poles, counting each side separately. Retain
exactly this total number, with one mask per vector per pole. These
choices are independent of the primitive root and prime. No lattice
radius truncation is needed.

For two vectors at the **same** pole the norm proof applies verbatim:
both underlying orientation words have the same root and sibling
conditions (also after the involution), the squared norm of their
half-difference before expansion is at most 119, and each pair costs
at most two prime-root incidents by Hadamard and inversion. Count only
such pairs. For a given prime and generator, the lost cardinality of
the sum of the two evaluation-set sizes is at most the number of
colliding pairs counted this way. The affine change from evaluation
to label has nonzero slope separately at each pole.

If all 128 generators yield combined size at most
$\lfloor B_*/r\rfloor$ for $B_*=2^{128}$ (respectively $2^{127}$
in the last two rows), they consume at least
$128(M-\lfloor B_*/r\rfloor)$ incidents at this prime. There are
at most $2\binom M2$ incidents in total. Division gives the bounds
in the table, checked by [the integer replay](../../../scripts/probes/probe_mca_dual_prime.py).
[Lean checks the exceptional-coordinate bound](../../../ArkLib/Research/ProximityGap/Frontier/PoleCollisionBudget.lean)
and the first two numerical instances. Use the disjoint union of the
two sets of vectors for the domain, tagging each evaluation by its pole.
Use all 128 generators of every bad prime as the index set. One may
identify each residue field with its canonical representatives in the
natural numbers, since comparisons occur only within a coordinate.
The mask census and the norm argument are separate inputs.

For a surviving generator, apply the two-anchor received pair with
$r$ shifts for each pole and $g=\lfloor2^{22}/r\rfloor$ sites per
shift. The disjoint translates exist because $(2r-1)M^2<2^{254}$,
even if values at opposite poles coincide before shifting. Their
combined size exceeds $B_*$ and the error count is $520093697-g$.
This argument does not determine whether any named prime is exceptional.
