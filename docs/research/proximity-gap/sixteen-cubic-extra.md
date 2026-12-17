# An outside cubic gives 28 bad labels and settles budget 27

For every finite field of order `q` with `16 | q−1` and
`floor(q/2^128) = 27`, on every smooth sixteen-site coset, the
quarter-rate MCA predicate first fails at **eight errors**. This holds
at every positive interleaving width. Its safe real radii are exactly
`δ < 1/2`.

The new ingredient is **M₈ ≥ 28**, obtained by completing a decoder
outside three affine heads. It refutes the candidate answer `M₈ = 27`.
The unrestricted maximum remains open. The construction works in every
characteristic greater than 1471, and in every other odd characteristic
outside the explicit exceptional set below, provided the field has more
than 84 elements and contains the sixteen roots.

This is a written computer-assisted proof. The integral identities,
collision exclusions, and prime-power exclusions have an exact replay.
[Lean checks the prescribed-line hole selection](../../../ArkLib/Research/ProximityGap/Frontier/ThreeHeadExtraHole.lean).
The threshold is not an end-to-end Lean theorem.

There is also an exact restricted result: in characteristic greater than
`2^96`, this fixed fifteen-site template, allowing its last symbol and a
global invertible change of the two rows, has maximum **28** at eight
errors. The complete seven-hit decoder census proves this assertion.

## What was already available

The declaration
[`ExceptionalHeadLocatorMass.mass_of_count`](../../../ArkLib/Research/ProximityGap/Frontier/ExceptionalHeadLocatorMass.lean)
already gives 27 labels on any injective sixteen-site domain in a
sufficiently large field: take `n=16`, `k=4`, `d=2`, `r=4`, `L=27`.
Its retained count equals 27 at prize field sizes. Thus the earlier
[triangle](sixteen-cubic-triangle.md) supplies an alternative witness;
the first 27 labels were already known. The 28th label here comes
from a decoder outside those three heads.

## The fixed fifteen symbols

Normalize the coset by substitution to `x_j=z^j`, where `z` has order 16.
All calculations take place in `R=Z[z]/(z^8+1)`. Put

- `I={7,1}`, `J={15,6}`, `K={2,9}`;
- `A(X)=∏_{i∈I}(X−x_i)`, `B(X)=∏_{j∈J}(X−x_j)`;
- `c=x_2`, `d=x_9`, `D=(c−d)A(c)A(d)`;
- `s=B(c)A(d)`, `t=B(d)A(c)`;
- `N₀=s(X−d)−t(X−c)`, `N₁=cs(X−d)−dt(X−c)`.

Use cubic pairs
`H₀=(0,0)`, `H₁=(A N₀,A N₁)`, `H₂=(D B,D X B)`.
At positions 0 through 15 receive the indicated head:

```
0 0 1 1 2 1 0 0 * 1 2 1 2 0 0 0
```

The asterisk at position 8 is the unassigned symbol. The joint cores are

```
C₀ = {0,1,6,7,13,14,15}
C₁ = {1,2,3,5,7,9,11}
C₂ = {2,4,6,9,10,12,15}.
```

Each ordinary site outside a head's core supplies the projective label
annihilating the difference of its received pair and that head's value.
There are 24 such incidences and their directions are distinct. On the
seven core sites plus the fresh site, the folded head decodes. A joint
cubic pair would equal the head by uniqueness on four core sites and
then contradict the fresh discrepancy. Hence these are actual MCA-bad
labels already on the fifteen assigned sites.

## A decoder outside the heads

Let `S={2,3,11,12,13,14,15}` and `T={2,3,11,12}`. Interpolate the two
received rows on `T`, and call eight times their cubic interpolants
`a₈,b₈`. Their coefficients are integral in `R`: each inverse root
difference becomes integral after multiplication by two, and each
Lagrange denominator contains three differences.

At site 13 set

```
u₀ = 8u(x₁₃) − a₈(x₁₃),    v₀ = 8v(x₁₃) − b₈(x₁₃),
α = 8v₀,                    β = −8u₀,
f = v₀ a₈ − u₀ b₈.
```

The verifier checks the seven literal identities
`αu(x_j)+βv(x_j)=f(x_j)` for `j∈S`. The residual `(u₀,v₀)` is
nonzero, so this explanation is already nonjoint on `S`: the four
anchors determine both row interpolants, and site 13 contradicts them.
The direction `[α:β]` is different from all 24 ordinary directions.
At the hole it satisfies

```
f(x₈) ≠ α H_i,1(x₈) + β H_i,2(x₈)       (i=0,1,2).
```

These three inequalities establish that the extra decoder differs from
every head section and will not consume a new head label at the hole.

## Complete the hole and obtain four new labels

Choose its received pair `(x,y)` on the affine line
`αx+βy=f(x₈)`. The extra label now has eight agreements, with the same
nonjointness obstruction on `S`.

Choose this point to avoid, for each of the three heads, its 24 lines
at the old labels, and the three lines joining pairs of head values.
None of those forbidden lines coincides with the prescribed line:
old labels differ from the extra label, and a joining line could
coincide only if a head satisfied the excluded extra-fold equality.
There are at most 75 forbidden points on a line containing `q>84`
points. The three head-to-hole directions are therefore distinct and
avoid the old 24. They also avoid the extra label by the three displayed
inequalities. Each head gains its eighth agreement at the hole and
still has a nonjoint discrepancy there.

This gives **24+1+3=28** distinct projective bad labels. Since `q+1>28`,
an invertible constant change of the two received rows can put infinity
outside this set. All 28 are then finite challenge values. This change
preserves degree, simultaneous agreement, and nonjointness.

The Lean lemma uses an affine chart in which the extra label is `δ`
and the prescribed line is `x+δy=c`. Writing
`L_i=a_i+δb_i−c≠0`, the three new labels are
`g_i=δ+L_i/(y−b_i)`. It excludes at most 72 old-label values of `y`,
nine ordered-pair collision values, and three poles. Its field-size
hypothesis is therefore the slightly looser `q>84`.

## Exact specialization and the budget boundary

The [certificate](../../../scripts/probes/probe_sixteen_cubic_extra.py)
checks all 300 pair determinants of the 25 fixed directions, the
three hole inequalities, and the triangle determinant ensuring three
distinct head values at the hole. It computes each norm twice, using
recursive relative norms and an independent integer resultant. The 304 checks
have 96 distinct norms; the largest has 82 bits. Exact factorization,
trial-division primality, and multiplication back give precisely

```
2,3,7,17,31,47,79,97,113,127,191,193,223,239,241,
337,367,449,593,607,1009,1361,1471.
```

If a checked expression vanished at any primitive root in
characteristic `p`, its multiplication matrix would be singular there,
so `p` would divide its norm. Thus excluding this list works for all
primitive roots and all extension fields, without assuming the roots
lie in the prime field.

For each odd exceptional prime, the verifier finds its first power at
least `27·2^128`. None lies below `28·2^128` while admitting the
sixteenth roots. A subsequent power cannot return to this interval.
It also checks every prime below 2141 and finds no eligible budget-27
power, then verifies that `2141^12` is eligible. Thus the exact minimum
characteristic at budget 27 is **2141**, already above every exceptional
prime in the construction and above the seven-error guard 449. The existing [seven-error theorem](sixteen-mca-seven.md) gives
`M₇=16` there. Therefore seven errors are safe and eight fail:
`16≤27<28`. Monotonicity, the discrete Hamming boundary, and the existing
MCA interleaving-stability theorem give the asserted positive-width and
real-radius conclusions.

This settles budget **27**, beyond the earlier 18–26 interval, on every
eligible smooth domain. A [second outside decoder](sixteen-cubic-double-extra.md)
now covers budget 28 as well. The four-rate classification is separate.

## Exactness within the template

For completeness, enumerate all 1,365 four-subsets of the fifteen fixed
sites. Interpolate both rows on each and group the remaining
nonzero discrepancy vectors by direction. A group plus its joint core
of size at least seven supplies every possible seven-hit decoder.
Deduplicate by its projective label and all sixteen decoder values.
The calculation finds exactly:

- three joint seven-site heads, whose sections exist at every label;
- 24 fixed labels already supplying eight agreements;
- one additional decoder outside the heads, on exactly `S` above.

Every eight-hit witness after completing the hole has at least seven
old hits. Consequently it uses an old label, one of at most three new
head labels, or the single outside label. The total is at most 28 for
every hole value, and the construction attains it.

This census runs at the certified prime `P=2^128−159`. Its transfer is
the [graph-matrix argument](sixteen-rich-quartets.md#rank-transfer-with-inversion).
Fixing head zero leaves eight head coefficients; two extra decoded
cubics bring the largest matrix to sixteen columns. Every row has at
most eight unit entries. Nonzero minor norms are at most `2^192`.
Inversion preserves the solution space, so rank drop forces at least
`p²` into a nonzero norm. Thus the entire decoder and direction pattern
is preserved when `p>2^96`, or more generally when
`p^|⟨p,−1⟩ mod 16|>2^192`. The three joint families can also be checked
by adjoining four equality constraints to a candidate decoder. This
uses no additional columns. The census and transfer are external to
Lean; the inversion isomorphism is kernel checked.

## Reproduction

Run the following commands from the repository root.
```sh
python3 scripts/probes/probe_sixteen_cubic_extra.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThreeHeadExtraHole.lean
```

The Python replay takes about five seconds and less than 90 MiB. It
also chooses an actual hole over `P`, checks all 28 finite witnesses,
and performs the complete fifteen-site decoder census. This finite
control supports the integral certificate; it is not the basis for a
small-characteristic extrapolation. The Lean theorem's axiom audit is
limited to `propext`, `Classical.choice`, and `Quot.sound`.
