# A universal bound of 84 for eight-error cubic MCA on sixteen sites

The [coupled Gram argument](sixteen-cubic-coupled-gram.md) strengthens the
unrestricted eight-error bound to **71**. It uses the three-head
estimates proved below.

Over **every field**, on **every injective sixteen-site domain**, the number
of projective bad MCA challenges at eight errors for degree-below-four
polynomials is at most **84**. This counts all decoders and includes the
infinite challenge. It improves the written bound 92. With the
[29-label construction](sixteen-cubic-double-extra.md), **29 ≤ M₈ ≤ 84** on smooth sixteen-site cosets
in characteristic zero or above 113; the lower construction's additional
permitted small characteristics are unchanged.

The new ingredient is an anchor price conditioned on one, two or three
rich heads. The respective total label bounds are **79, 77 and 71**, with
the third bound applying when the triple is noncollinear or has nonconstant
reduced direction. Constant-direction families of three or more rich heads
have at most 72 labels. Combined with the
[weak-head overlap bound](sixteen-cubic-overlap.md), these cover every case.

These are written theorems with exact finite arithmetic certificates, not
end-to-end Lean MCA theorems. The new Lean module proves weighted invoice
summation, the full one-core stencil, and numerical bounds. The other
seventeen stencils have two exact Python checks. Geometric extraction,
Gram realization, the finite stencil tables and the global MCA assembly
remain outside Lean.

## Conditioning the four-anchor invoice

Use the heads, full cores and selected full agreement supports of
[sixteen-cubic-all-directions.md](sixteen-cubic-all-directions.md).
Call a head rich if its full core has **at least seven** sites. There
are finitely many such heads, because each is determined by four sites.
For the moment suppose there are exactly `h=1,2,3` rich heads. Mark seven
sites in each core; actual larger cores are allowed. Each rich head has
at most nine selected bad sections, since its fresh-site capacity is
`16-c≤9` for actual core size `c≥7`.

Separate the selected sections belonging to at least one rich head from
the outsiders. There are at most `9h` of the former. A decoder outside a
rich head's section has at most three hits in that head's marked core:
the difference is a nonzero cubic. Thus every outsider support meets each
marked core in at most three sites. Every head determined by four of its
hits has full core size at most six. Otherwise the outsider would be a
section of one of the enumerated rich heads.

Assign each four-subset `A` a nonnegative integer weight `w(A)`. Its head
has a selected-section capacity `r(c)`, equal to 3, 3, 5 for core sizes
4, 5, 6. Charge an outsider using this anchor `w(A)/r(c)`. Summing over all
outsiders charges at most `w(A)` to this anchor. Write `W(E)` for the sum
of anchor weights inside a support `E`.

For a full support of eight sites, at most one six-core occurs. If there
is none, its invoice is at least `W(E)/3`. If its six-core is `C`, its
invoice is at least

```
W(E)/3 - 2 W(C)/15.
```

Every other local core has size at most five, and this explains exactly
the discount. For a full support of nine or more sites the uniform
capacity bound five gives invoice at least `W(E)/5`. We do **not** shorten
these longer supports; doing so could hide part of a full six-core.

The certificates below enforce, for every admissible support,

```
W(E) ≥ 30000                              if |E|=8,
5 W(E) - 2 W(C) ≥ 150000                  for every C⊂E, |C|=6,
W(E) ≥ 50000                             if |E|≥9.
```

Thus every outsider pays at least 10000. If the total anchor weight is
`T`, there are at most `floor(T/10000)` outsiders. The constraints cover
all possible six-cores, even those that are not realizable by cubics.

## Site populations and the complete certificate table

A cell is indexed by the binary mask of the marked rich cores containing
its sites. The population vector lists cells in mask order. For example,
with two cores it is `(outside, first-only, second-only, both)`. Each
stencil assigns the same weight to all four-subsets having a specified
cell-population vector. Its total on a support of population `e` is

```
W(e) = Σ_a w_a ∏_j binom(e_j,a_j).
```

All unspecified anchor types have weight zero. The complete positive
integer stencils are literal constants in
[the verifier](../../../scripts/probes/probe_sixteen_cubic_anchored_prices.py).
Their origin was linear optimization, used only for discovery; replay uses
integer addition, multiplication and binomial coefficients, with no solver
or floating-point operation.

For one core the cells are `(9,7)`. The stencil has only two nonzero
weights: 1100 on type `(3,1)` and 469 on type `(4,0)`. Its total is 705894,
so there are at most 70 outsiders and 79 labels in all. Lean verifies all
short, discounted and long support cases of this stencil.

For two cores the intersection has size `t≤3`. The cells are
`(2+t,7-t,7-t,t)`. The exact totals are:

| Intersection t | Total weight | Outsiders |
|---:|---:|---:|
| 0 | 198695 | 19 |
| 1 | 437940 | 43 |
| 2 | 531600 | 53 |
| 3 | 591992 | 59 |

Adding at most eighteen rich sections gives the uniform bound 77.

For three noncollinear heads, their nonzero triangle determinant has
degree at most six. Each site belonging to exactly two marked cores
contributes a root, and each site belonging to three contributes at
least a double root, since both difference rows vanish there. If the
three double-cell populations are `a,b,c` and the triple population is
`t`, this gives `a+b+c+2t≤6`. Pairwise intersection at most three gives
`a+t,b+t,c+t≤3`. Relabel the heads so `a≤b≤c`.

The cell vector is
`(d₀,7-a-b-t,7-a-c-t,a,7-b-c-t,b,c,t)` with total sixteen. There are
exactly thirteen nonnegative possibilities:

| Cell populations | Total weight | Outsiders |
|---|---:|---:|
| (1,4,4,0,4,0,0,3) | 437536 | 43 |
| (0,5,4,0,4,0,1,2) | 403400 | 40 |
| (1,4,4,0,3,1,1,2) | 440356 | 44 |
| (0,5,4,0,3,1,2,1) | 400158 | 40 |
| (1,4,4,0,2,2,2,1) | 401088 | 40 |
| (0,5,4,0,2,2,3,0) | 136380 | 13 |
| (1,4,4,0,1,3,3,0) | 186832 | 18 |
| (0,4,4,1,4,1,1,1) | 406656 | 40 |
| (1,4,3,1,3,1,2,1) | 429369 | 42 |
| (0,5,3,1,3,1,3,0) | 281340 | 28 |
| (0,4,4,1,3,2,2,0) | 300096 | 30 |
| (1,4,3,1,2,2,3,0) | 345181 | 34 |
| (1,3,3,2,3,2,2,0) | 371277 | 37 |

Hence at most 44 outsiders and 27 rich sections give 71 total labels.
If the three heads are collinear over `F(X)` with nonconstant reduced
polynomial direction `(S,T)`, their scalar differences have degree at
most `3-max(deg S,deg T)≤2`. Coprimality means the direction never vanishes
in both coordinates at a field point. Pairwise core intersections are
therefore at most two, giving `a+b+c+3t≤6`. This is a subset of the same
thirteen patterns, so 71 still applies.

The population replay enumerates every eligible support of each size
8 through 16 and all its six-subsets by cell counts: 261 support types.
An independent replay expands sixteen labeled sites, assigns weights to
each of the 1,820 literal four-subsets, computes all subset sums, and
checks 35,547 literal eligible supports and all required six-subsets.
It also regenerates the thirteen patterns from the integer inequalities.
Both checks must pass; a sample of supports would not suffice.

## Any number of constant-direction rich heads

The earlier 72 bound for exactly three constant-direction seven-cores
extends to **every family of rich heads all on the same constant-direction
line**. This removes the earlier 89 bound for the four-rich constant sector.
Normalize their heads to `(A_i,0)`, and let `V` be the full zero set of the
second received row, of size `v`. Let `h≥3` count all rich heads. Mark seven
sites in each core. Incidence Cauchy and pairwise cubic coincidence at
most three give `(49-3v)h≤4v`. Consequently `v≥12`, and at zero-set sizes
12,13,14,15,16 the integer caps on `h` are 3,5,8,15,64.

Every other scalar cubic has at most six hits in `V`, since otherwise it
would be a further rich head `(f,0)`. Each old scalar cubic supplies at most
`16-v` finite labels. Different scalar cubics cannot share four hits in
`V`. Reserving the four-subsets of the rich cores therefore leaves at most
`binom(v,4)-35h` four-subsets for the new scalar cubics.

* At `v=12`, necessarily `h=3` and all three cores have size exactly seven.
  The previous twelve-site weighted stencil applies verbatim, giving 72.
* At `v=13`, new six-hit cubics each spend fifteen anchors and support at
  most one label. New five-hit cubics give at most thirteen labels by the
  affine-line argument below. Thus the total is at most
  `floor((715-35h)/15)+3h+13+1≤65`.
* At `v=14`, each new cubic must have six zero-row hits and use both
  exterior sites. The total is at most
  `floor((1001-35h)/15)+2h+1≤66` for `h≥3`.
* At `v=15`, only old cubics can give finite bad labels, so at most
  `h+1≤16` labels occur. At `v=16` only infinity can be bad.

For clarity, the thirteen-label argument does not assume there are only
three rich heads. Interpolate the two rows on the three sites outside `V`
by degree-at-most-two polynomials `C,D`, with cubic vanisher `Z`. A finite
section using these three sites is `C+γD+tZ`. Each zero-row site determines
an affine line in `(γ,t)`. A geometric line cannot occur at four sites:
then `(C+bZ,D+aZ)` would be a rich head with nonzero second polynomial,
since it agrees with the nonzero second row on the three exterior sites.
This contradicts the assumption that **all** rich heads are on the
normalized constant-direction line. A point with at least five incidences
has at least six pairs of distinct geometric lines, as each line has
multiplicity at most three. The thirteen site lines supply at most
`binom(13,2)=78` such pairs, so there are at most thirteen points and
therefore at most thirteen selected labels. Infinity is counted separately.

## Exhausting the global cases

Let `H` be the number of heads with full core size at least seven.

| Sector | Bound |
|---|---:|
| H=0 | 84, by the positive overlap price |
| H=1 | 79 |
| H=2 | 77 |
| H=3, noncollinear or nonconstant direction | 71 |
| H=3, constant direction | 72 |
| H≥4, noncollinear quartet | 72 |
| H≥4, all collinear, nonconstant direction | 19 |
| H≥4, all collinear, constant direction | 66 |

The noncollinear-quartet and nonconstant-collinear-quartet rows are the
characteristic-free geometric results in the 92 note. If a family
of at least four heads is not all collinear, some quartet is noncollinear.
Thus no additional configuration is omitted. This proves **M₈≤84**.
In particular, any example with at least 80 labels would have no rich
head at all. It would have to come entirely from the weak-head sector;
the known 29-label construction has three rich heads.

## Threshold meaning, validation, and limits

For `B=floor(q/2^128)` with `16 | q-1`, budgets **84 through 91** are now
unconditionally safe at eight errors, on every smooth coset and every
positive interleaving width. The 504-label ten-error construction
then puts their first failure in **{9,10}**. This is a new safety interval,
**not an exact first-failure classification**. The previous guarded
M₉≤266 and exact first failure ten for budgets 266–279 are unchanged.
No 30-label witness was found, and budget 29 remains unresolved.

Generic scalarization over a rational function field transfers the
upper theorem to every positive width, preserving joint interpolation
and bad labels. It introduces no characteristic restriction. The results
concern length sixteen at quarter rate; no named-prime production-length,
BLS-to-256-bit production cutoff, or list-decoding endpoint changes.

Run the following commands from the repository root.
```sh
ulimit -v 8388608
python3 -B scripts/probes/probe_sixteen_cubic_overlap.py
python3 -B scripts/probes/probe_sixteen_cubic_anchored_prices.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SixteenCubicOverlap.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SixteenCubicAnchoredPrices.lean
```

The complete global proof reuses the four-rich
geometry and twelve-site stencil; those are not new claims of formalization.
The two new modules audit every theorem with `#print axioms`. No admission,
new axiom or `native_decide` is used. Exact integer replay supplies written
finite certificates, not kernel-verified computation.
