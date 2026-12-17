# Polynomial compatibility of three or more rotated hit patterns

The new constraint is a **three-message rotation determinant budget**, valid
for every receiver on a nonzero cyclic grid. It uses simultaneous polynomial
compatibility, beyond the pairwise intersection cap. It gives a sharp rank
certificate for three geometric root blocks, and a written extension to any
number of blocks. At the actual half-rate predecessors this excludes specific
three-message marked-hit configurations with millions of spare degrees.

It does **not** improve the unrestricted list bound or the combined-dimension
exclusion. Earlier work excludes combined affine dimension 133 by
[the common-annihilator argument](pp26-secantgain.md) and
[dual supports](pp26-dual-support.md); dimension at least 134 remains possible.
The result below is a new geometric compatibility restriction, not an exclusion
of dimension 134.

## 1. A universal constraint on three actual messages

Let `ζ` have order `n`, let the grid be a nonzero coset stable under
multiplication by `ζ`, and let three distinct degree-at-most-`D` messages
agree with one receiver on supports `H₀,H₁,H₂`, with `D<n`.
Let `C=H₀∩H₁∩H₂`, `c=|C|`, and let

$$
 B_0=(H_1\cap H_2)\setminus C,\quad
 B_1=(H_0\cap H_2)\setminus C,\quad
 B_2=(H_0\cap H_1)\setminus C.
$$

The three sets are disjoint. For a set `B`, write
`Iζ(B)=|{x∈B: ζx∈B}|` for its number of internal directed rotation edges.

**Theorem.** If the three messages are affinely noncollinear, then

$$
 \boxed{\ I_\zeta(B_0)+I_\zeta(B_1)+I_\zeta(B_2)
                \le 2(D-c)-2.\ }                                  \tag{1}
$$

For collinear distinct messages all three pair-only hit sets are empty:
whenever two members of an affine line hit a value, the third hits it too.
Thus the two cases are explicit. The same noncollinear bound holds for
any other common rotation whose order exceeds `D-c`. In particular it
holds independently for every primitive rotation of a dyadic domain.
No equality of norm states is assumed.

**Proof.** Divide the three cyclic differences by the common locator
`L_C`, producing nonzero polynomials `P,Q,R`, of degree at most `M=D-c`,
with `P+Q+R=0`. Noncollinearity means `P,Q` are not scalar multiples.
Their rotation determinant is

$$
 W(X)=P(X)Q(\zeta X)-Q(X)P(\zeta X).
$$

It is nonzero: a rational ratio of degree at most `M` invariant under a
rotation of order greater than `M` is constant. The formal proof uses
leading coefficients and degree descent, rather than a rational-function
axiom. The constant coefficient of `W` is zero. Its coefficient in degree
`2M` is also zero, so `deg W≤2M-1`.

Every internal edge of a pair-only set supplies a root of `W`: two
successive evaluations of one of `P,Q,R` vanish. For `R`, use `R=-P-Q`.
These roots are distinct across the three sets and nonzero, so they are
additional to the root at zero. Counting them proves (1).

The actual polynomial determinant/root theorem is kernel-checked as
`three_root_budget`. The passage from received-word supports to the common
locator and the stated edge count is the written argument above. It uses
ordinary factorization at distinct points. The rotation-rigidity lemma is
reproduced with attribution from the earlier
[twisted-norm module](twisted-norm-fibre-descent.md); it is not claimed as new.

Equivalently, setting `δ_i=|B_i|-Iζ(B_i)`, any such triple must have

$$
 \sum_i\delta_i\ge \sum_i|B_i|+2c-2D+2.                            \tag{2}
$$

This prices the rotational boundary of simultaneous pair agreements.
It is stronger than merely requiring `|H_i∩H_j|≤D`, but need not be strong
for scattered supports. Summing (1) over rotations does not by itself
provide a whole-list population bound.

## 2. A sharp three-block rank certificate

Take three disjoint blocks, each consisting of `b` consecutive points in
the primitive rotation, and let their monic locators be `P₀,P₁,P₂`.
The blocks may be separated by gaps. Let `P_ℓ` denote polynomials of
degree at most `ℓ`. Then

$$
 (A_0,A_1,A_2)\longmapsto A_0P_0+A_1P_1+A_2P_2,
 \qquad A_i\in P_\ell,                                          \tag{3}
$$

is injective **if and only if `b≥2ℓ+2`**, provided the blocks exist on
an order-`n` domain and `3b≤n`.

For sufficiency, suppose the sum is zero. If one coefficient is zero,
coprimality of the blocks and `ℓ<b` force the other coefficients to
vanish. Otherwise two summands cannot be proportional, again by
coprimality and the degree bound. Their determinant has the `3(b-1)`
internal block roots and zero, but has degree at most `2(b+ℓ)-1`.
These numbers contradict `b≥2ℓ+2`. The required rotation-order guard
holds since `b+ℓ<n`. This is formalized as `three_block_rank`, with a
finite paired-root certificate; the geometric blocks provide that
certificate by their `b-1` internal edges each.

Necessity is ordinary dimension: (3) has `3(ℓ+1)` columns and
`b+ℓ+1` coefficient rows. If `b≤2ℓ+1`, the kernel is nonzero.
At `b=2ℓ+2` the square determinant is therefore nonzero in **every**
field admitting the grid. No large-integer determinant or characteristic
transfer from small primes is needed.

The interval geometry matters. Three disjoint cosets of a smaller
subgroup have locators `X^b-a_i`, which span only two dimensions even
when `ℓ=0`. The probe checks these counterexamples over all three
actual prime fields. Order one also makes every rotation determinant
zero, so the order guard cannot be discarded.

## 3. An exact transition at the half-rate predecessors

Set `n=2^30`, `D=536870911`, `t=D+g`. For an integer `ℓ≥0`, choose
three disjoint consecutive blocks of size

$$
 b=g+\ell,
$$

and a disjoint common core of size `c=D-g-2ℓ`. Prescribe for each label
the core and the two blocks with the other labels: `H_i=C∪B_j∪B_k`.
Then every marked support has `t` sites, and every marked pair
intersection has `D-ℓ` sites. Each pair separately has a low-degree
polynomial realization by its intersection locator.

For a simultaneous triple, dividing cyclic message differences by the
core locator gives a relation (3), with cofactor degrees at most `ℓ`.
Consequently **no three distinct messages can hit these prescribed sets
when `ℓ≤g-2`**. Additional unmarked hits do not avoid this exclusion.
The conclusion forces all three messages equal, since a zero cofactor
also forces equality of the corresponding pair.

At the next value `ℓ=g-1`, one has `b=2ℓ+1`, and dimension forces a
relation. All three coefficients in a nonzero relation are nonzero:
a relation with one missing would contradict coprimality and `ℓ<b`.
Write `F_i=A_iP_i`, with `F₀+F₁+F₂=0`, and let `L` be the core locator.
The messages

$$
 f_0=0,\qquad f_1=LF_2,\qquad f_2=-LF_1
$$

are distinct, have degrees at most `D`, and agree pairwise on the
appropriate block and all three on the core. Define the receiver by
these common values there and arbitrarily elsewhere. All three messages
hit their `t` prescribed sites. Thus the marked-support compatibility
transition is sharp. Extra unmarked hits are allowed; no claim is made
that the complete actual hit sets equal the marked sets.

| Field | Required hits `t` | Last forbidden cofactor degree `g-2` | Forbidden pair intersection | Compatible next intersection | Square rank at last forbidden case |
|---|---:|---:|---:|---:|---:|
| P1 | 578816246 | 41945333 | 494925578 | 494925577 | 125836002 |
| P2 | 578814772 | 41943859 | 494927052 | 494927051 | 125831580 |
| BLS scalar prime | 549453955 | 12583042 | 524287869 | 524287868 | 37749129 |

In every row the forbidden pair intersection equals `n-t`. The core
and blocks fit in the actual domain: `3g≤D` and `D+3g<n`. These
inequalities and the three values of `g` are kernel-checked in
`production_parameters`; the full construction is written. The huge
square matrix is not explicitly generated. Its nonsingularity follows
from the uniform determinant theorem.

More generally the same marked-core setup works with arbitrary disjoint
blocks of size `g+ℓ`. Formula (2) requires

$$
                    \delta_0+\delta_1+\delta_2\ge g-\ell+2.       \tag{4}
$$

Thus the constraint is not confined to literal intervals. For example,
at the BLS predecessor with saturated pair intersections (`ℓ=0`), any
compatible triple of this form needs total rotational boundary at least
12,583,046. Three intervals have boundary only three.

The BLS numerical row is specific to the scalar prime's predecessor.
The general theorem applies to other fields with the appropriate
parameters, but this note supplies no uniform BLS-to-256-bit cutoff.

## 4. More than three blocks: a written full-column-rank theorem

For `m≥2` disjoint geometric blocks of common size `b`, the map

$$
             \bigoplus_{i=1}^{m} P_\ell\longrightarrow P_{b+\ell},
             \qquad (A_i)\longmapsto\sum_i A_iP_i
$$

has full column rank exactly when

$$
                   m(\ell+1)\le b+\ell+1.                         \tag{5}
$$

Assume `mb≤n`. Here is a proof, not an extrapolation from the probe.
In a relation with the fewest nonzero summands, let that number be `q`.
The first `r=q-1` summands `F_i` are linearly independent over the field.
They have degree at most `M=b+ℓ`. Their rotation Casoratian is

$$
 W=\det(F_i(\zeta^jX))_{0\le j<r,\ 1\le i\le r}.
$$

Replacing the `F_i` by a constant row-echelon basis makes their leading
degrees distinct. The leading coefficient of the determinant is a
nonzero Vandermonde determinant in the corresponding powers of `ζ`.
Those degrees are at most `M<n`, so `W≠0`. Expansion by coefficient
exponents also gives

$$
 \operatorname{ord}_0W\ge\binom r2,\qquad
 \deg W\le rM-\binom r2.
$$

Every block supplies `b-q+2` starting points whose first `q-1` rotations
stay in the block. At such points one determinant column is zero, or,
for the omitted last summand, the columns sum to zero. The root sets
are disjoint and nonzero. Hence

$$
 q(b-q+2)+2\binom{q-1}{2}\le(q-1)(b+\ell),
 \quad\text{or}\quad b\le(q-1)\ell+q-2.
$$

But (5) gives `b≥(m-1)(ℓ+1)≥(q-1)(ℓ+1)`, a contradiction.
It also ensures the stated positive interior lengths and `M<n`.
If (5) fails, dimensions force a kernel. This completes the proof.
The general Casoratian theorem is written, not formalized in this module;
Lean handles `q=3`, including both endpoint cancellations. The probe
checks matrix ranks for two through six blocks and independently expands
Casoratians of sizes two through five.

## 5. Validation and what remains

Run from the checkout root:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/GeometricBlockCompatibility.lean
python3 -B scripts/probes/probe_geometric_block_compatibility.py
```

Lean passes with only `propext`, `Classical.choice`, and `Quot.sound`.
The exact standard-library probe passes in about one second and 14 MiB:
1,224 full-column-rank matrices, 1,111 dimension-forced dependencies,
339 independently computed square determinants, nine genuine boundary
triples over the actual primes, and nine forbidden-side square matrices.
It checks all 26,244 received-label assignments for four noncollinear
triples and all 6,561 assignments for a collinear control over `F17`.
It also checks 350 two-by-two determinant polynomials and 40 higher
Casoratians against 160 independent evaluation determinants. The nine
boundary triples attain the determinant root budget exactly on their
marked block roots. Small instances are controls, not a proof of the
production statements.

Compared with the earlier [rotation-mask result](common-rotation-masks.md),
(1) is a simultaneous constraint on three polynomial messages that the
pairwise-cap model does not enforce. It rules out explicit collections
of marked supports that every pair can realize. The new rank theorem
also gives an exact, field-uniform compatibility boundary for that
geometry. Existing work on
[rotation distance of three split fibres](successor-fiber-rotation-distance.md)
already uses rotation determinants; the contribution here is the sharp
low-cofactor block rank, the arbitrary triple edge budget after removing
common hits, and their actual-predecessor specialization.

There is a precise remaining obstruction: **every triple of the prior
`2^407` quadratic graph supports satisfies (1) automatically, for every
placement of the sites and every rotation**. For three distinct binary
quadratic functions, put `a=|supp(v₁-v₀)∪supp(v₂-v₀)|`. The identity

$$
 2a=d(v_0,v_1)+d(v_0,v_2)+d(v_1,v_2)
$$

and the minimum distance `2^26` give `a≥100663296`. Their padded graphs
have common intersection `c=t-a` and total pair-only support size `a`.
In all three production rows, `a≥2g+2`, so

$$
       \sum_i I_\zeta(B_i)\le a\le2(a-g)-2=2(D-c)-2.
$$

Thus even imposing the new polynomial triple edge inequality for every
rotation leaves that abstract over-budget family. The binary union
identity, its integer implication and the production domination are
checked in Lean or the exact probe. The family remains abstract, not a
simultaneously realizable polynomial list. This shows exactly why the
new necessary constraint alone cannot close the global count.

There is still no bound on how many arbitrary realizable signatures a
receiver supports. Scattered pair-only hit sets can have large boundaries
and satisfy (1) easily. No implication from a large list to the low-boundary
block configurations is proved. No new list-safety instance, combined
rank-134 exclusion, MCA bound, or sponsor threshold is claimed.
