# Four rich collinear heads with varying direction give exactly sixteen labels

On a smooth sixteen-site coset, suppose a received pair has four distinct
cubic heads, each jointly agreeing on at least seven sites. Suppose these
four polynomial pairs are collinear over `F(X)`, and their reduced common
direction is **nonconstant**. In characteristic zero or characteristic
`p>2^120`, the number of all projective MCA-bad challenges at eight errors
is exactly **16**. This includes every decoder, not only sections of the
four heads. It holds over all extensions of the permitted characteristics
and on every nonzero multiplicative coset. The more precise sufficient
guard is `p^|⟨p,−1⟩ mod 16|>2^240`.

Independently of smoothness and characteristic, the same sector on **any
sixteen distinct field points** has between **16 and 19** projective bad
labels. These are written theorems. The exact smooth classification has
an exhaustive integer-arithmetic replay. [Lean verifies the four-anchor
packing argument](../../../ArkLib/Research/ProximityGap/Frontier/CollinearCubicPacking.lean),
including the polynomial identity that prevents zero residuals in the
proper rational branch. Extraction of the geometric configuration and
assembly of the profile bounds are not kernel-checked here.

This completes the nonconstant-direction part left out of the earlier
[four-head result](sixteen-rich-quartets.md). The constant-direction
collinear case remains outside both results. Families without four
seven-site heads remain outside as well. Thus neither result is an upper
bound for the unrestricted `M₈`; the [29-label witness](sixteen-cubic-double-extra.md)
is not contradicted. No production-length cutoff changes.

## Saturation forces quadratics and four private sites

Subtract one head and write the others uniquely up to a common nonzero
scalar as

```
H_i = A_i(S,T),   A₀=0,   gcd(S,T)=1,
m=max(deg S,deg T),   deg A_i≤3−m.
```

Collinearity over `F(X)` and coprimality give polynomial `A_i`: for example
`S V_i=T U_i` implies `S | U_i` and `T | V_i`. The nonconstant-direction
hypothesis means `m≥1`. Coprimality implies that `S,T` never vanish
together. Therefore any two heads, and any two joint cores, meet on at
most `3−m≤2` domain sites.

Let `d_x` be the number of the four cores containing site `x`. There are
at least 28 incidences. Since `(d−1)_+≤binom(d,2)`,

```
12 ≤ (sum_x d_x) − |union of cores|
   = sum_x (d_x−1)_+
   ≤ sum_x binom(d_x,2)
   ≤ 6(3−m) ≤ 12.
```

All inequalities are equalities. Thus `m=1`, every core has exactly
seven sites, their union is the whole domain, each pair meets in exactly
two sites, and no site belongs to three cores. There are twelve double
sites and four private sites; each head has six double sites and one
private site. In particular directions of degree at least two are
impossible here, in every characteristic.

Coprime affine polynomials `S,T` of maximum degree one are linearly
independent over `F`. An invertible constant change of the two rows
sends their pair to `(1,X)`. After this normalization, every head is
`(A_i,X A_i)` with `A_i` quadratic, and the received rows are `(h,xh)`
on the entire domain. Every pairwise difference `A_i−A_j` has precisely
the prescribed two distinct roots. This removes the apparently
continuous direction parameter without restricting the domain.

## A general bound of nineteen, counting every decoder

Each domain point `x` gives the projective label whose linear factor
`ℓ(X)=α+βX` vanishes at `x`. Choose a head whose core omits `x`.
Its section `ℓ A_i` matches on its seven-site core and at `x`. The
pair discrepancy at `x` is nonzero, so four core anchors preclude a
joint explanation. These sixteen labels are distinct.

Consider a label with a decoding cubic `f` that is not one of the four
sections `ℓ A_i`. Let `E` be its full agreement set. Each nonzero cubic
`f−ℓ A_i` has at most three roots, so

```
sum_(x in E) d_x ≤ 12.
```

If `|E|≥8`, the twelve double sites and four private sites give
`sum_(x in E) d_x ≥ 2|E|−4 ≥12`. Equality follows: `E` consists of
all four private sites and exactly four double sites. It has exactly
three incidences with each head. A head section can reach eight hits
only by the zero of `ℓ` off its core, so its label is already among
the sixteen counted above.

Let `a,b` be the cubic interpolants of `h,xh` on the four private
sites. Every remaining decoder is therefore `f=αa+βb`.

If `b=Xa`, then `a` is quadratic. Every non-head section is a product
`ℓa`. Away from a root of `ℓ`, its agreement with each quadratic head
has at most two incidences. For a label outside the sixteen pole labels,
`ℓ` has no domain root. The total is then at most eight, contradicting
the necessary twelve. So this polynomial branch contributes no new label.

Otherwise `b−Xa` is a nonzero polynomial of degree at most four,
already vanishing at the four private sites. At any further site the
residual pair

```
(h(x)−a(x), xh(x)−b(x))
```

is nonzero: a common zero would give a fifth root of `b−Xa`.
Distinct projective labels annihilate disjoint sets of these nonzero
residuals. Each outside label needs four double sites, and there are
only twelve. Thus there are at most three outside labels, proving
`16≤M≤19` in this sector. The argument includes the infinite label.
`fifth_joint_anchor`, `residual_exclusive`, and `four_anchor_packing`
are the three kernel-checked steps; the last theorem uses actual field
residual equations and arbitrary homogeneous challenge coordinates.

## Exact smooth classification

Normalize to `μ₁₆`, write its generator as `z`, and represent site sets
by bit masks of their exponents. In edge order `01,02,03,12,13,23`,
the six two-site sets are disjoint. Translation of all exponents and
multiplication by an odd exponent put edge `01` at `{0,b}` for
`b∈{1,2,4,8}`. Subtract head zero and scale to make `A₁` monic.

Let `Z_I` denote the monic quadratic with root mask `I`. Choose the
roots `J` of `A₂`. The equation `A₁(r)=A₂(r)` at a prescribed site
`r` outside `I∪J` forces `A₂=cZ_J` with `c=Z_I(r)/Z_J(r)`.
A second equality gives the other root of edge `12`. Choose the roots
`C` of `A₃`, and repeat against `A₁`, then test its two equalities
against `A₂`. All denominators are products of distinct root differences;
none can vanish in an odd characteristic containing the sixteen roots.

The [C++ exclusion screen](../../../scripts/probes/sixteen_collinear_quadratics.cpp)
uses the prime 65537. It checks 8,848 fourth-head trials, with 464
surviving records, in twelve orbits under the affine/Galois changes of
exponents and permutations of heads. Any characteristic-zero solution
specializes to this screen through the displayed nonvanishing denominators.
Consequently the screen excludes missing characteristic-zero orbits; it
does not by itself establish positive identities or finite-field transfer.

The [Python verifier](../../../scripts/probes/probe_sixteen_collinear_quadratics.py)
checks every positive orbit integrally in `Z[z]/(z^8+1)`, clearing only
the displayed denominators. Its twelve representatives are

```
3,24,8320,1028,4608,2304
3,24,16448,1028,6144,768
3,1152,2112,16392,32772,768
5,80,1280,2056,8224,32896
5,80,32896,2056,20480,1280
5,2176,4160,16400,32776,1280
17,68,32896,2056,17408,4352
257,514,1028,2056,4112,8224
257,514,1028,2056,8224,32896
257,514,1028,4112,8224,16448
257,514,1028,16448,8224,4112
257,514,1028,32896,8224,2056
```

For each there are 24 assignments of the four private sites to the four
heads. At the certified reference prime `P=2^128−159`, all **288**
assignments have exactly sixteen bad projective labels. The shortcut
counts residual groups of the two interpolants on the private sites,
using the proved necessity above. Zero residuals are retained: a fifth
joint anchor puts that assignment in the polynomial branch, not in the
proper rational branch. Exactly four assignments have such a fifth joint
anchor; the largest nonzero residual group has size two. The verifier independently scans all 12,870
eight-subsets for one assignment of each of the twelve orbits and again
finds precisely the sixteen pole labels. This second test uses only
four-site interpolation and the rank of the residual two-column matrix;
it does not assume that the support contains the private sites.

## Why the reference computation transfers

The quadratic head graph has nine coefficients after fixing head zero;
its rows have at most six unit entries. A nonzero minor has norm at most
`6^36<2^94`. Reversing three coefficients sends the kernel to the inverse
root configuration. Frobenius and inversion imply that a rank drop in
characteristic `p` forces `p^b` into that norm, where
`b=|⟨p,−1⟩ mod 16|`. Thus the stated guard transfers the existence of
quadratic heads for **every** edge assignment, including ones excluded
by the screen. The twelve retained quadratic graphs have rank eight,
so their normalized solution is unique.

At the reference prime the cubic graph of each quartet has rank ten
in twelve coefficients. Its two-dimensional kernel is spanned by the
quadratic tuple `(A_i)` and its product `(X A_i)`. Adjoining a decoded
cubic tests existence of a projected bad label; adjoining two tests
whether two labels coincide. These graph matrices have at most twenty
columns and at most eight unit entries per row. At every complex
embedding, Hadamard bounds a minor of order `r` by `sqrt(8)^r`, hence
its absolute norm by `2^(12r)≤2^240`. Cubic reversal and Frobenius again
force `p^b` into any nonzero minor whose rank drops. Under the strict
guard all these ranks and projections are unchanged. This is the
[graph-matrix transfer](sixteen-rich-quartets.md#rank-transfer-with-inversion),
not extrapolation from the screen field. Rank cannot increase after
reduction because identically zero minors remain zero.

The ranks 8 and 10, the integral edge identities, the complete orbit
list, and every reference count are checked by the replay. As `b≥2`,
`p>2^120` suffices. This covers positive-budget prime fields at the prize
tolerance but does not cover arbitrary small-characteristic extension
fields, in particular the budget-28 characteristic 719. The unrelated
29-label certificate handles that characteristic directly.

## Reproduction and limits

```sh
python3 -B scripts/probes/probe_sixteen_collinear_quadratics.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CollinearCubicPacking.lean
```

The driver compiles the screen with assertions and undefined-behavior
sanitization, and leaves all binaries under `/tmp`. All arithmetic is
exact. All three Lean axiom audits use only `propext`, `Classical.choice`,
and `Quot.sound`.

The general 19-bound and the smooth 16-count rule out this entire
nonconstant collinear rich-head sector as a source of 30 labels. They do
not prove that a large bad family supplies four seven-site heads. The
constant-direction collinear sector, three-head and smaller-core
configurations, budget 29, and the unrestricted maximum remain open.

One concrete next case is small: in the constant-direction sector, the
union `U` of the four rich cores has at least thirteen sites. Indeed
`binom(d,2)≥2d−3` for every positive core multiplicity, while the six
pairs of distinct cubics have at most eighteen coincidences in total.
Thus `56≤2 sum_i |C_i|≤3|U|+18`, giving `|U|≥13`. After subtracting
a head and changing the two rows by a constant invertible matrix, the
second received row vanishes on `U`; at most three sites remain free.
This structural restriction is unconditional, but the resulting
three-hole decoder census has not been completed here.
