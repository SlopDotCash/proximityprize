# Positive overlap prices for weak cubic heads on sixteen sites

The [coupled Gram argument](sixteen-cubic-coupled-gram.md) strengthens the
unrestricted eight-error bound to **71**. This proof supplies the kernel
construction and weak-head estimates used there.

On any sixteen distinct sites over any field, consider cubics and count all
projective bad MCA labels at eight errors. If every joint cubic head has at
most six, five, or four agreement sites, the number of labels is at most
**84, 67, or 30**, respectively. No smoothness or characteristic assumption
is needed. These are sector bounds, not an unrestricted value of `M₈`.
The six-core bound improves the earlier 85 in that sector.

The argument below is written mathematics. `SixteenCubicOverlap.lean`
checks the Gram sum identity, the price expansions and numerical implications;
it does not formalize the support extraction or the combinatorial kernel
realization. The exact Python replay verifies the polynomial identities,
integer prices and finite controls. Neither computation substitutes for the
field-uniform argument.

## Full supports and local overlap multiplicities

Choose one decoder and its full agreement set for each bad projective label.
A full set is nonjoint and has at least eight sites. Interpolation on four
sites determines a unique pair of cubic polynomials, called a head. Its full
joint agreement set is its core. Distinct heads have core intersection at
most three. If two selected labels have at least four common agreements,
solving their two independent homogeneous equations gives a head whose
**full core is exactly their intersection**. Both inclusions follow by
solving the same equations at each site. In particular distinct selected
supports cannot contain one another.

A head with `c` sites has at most
`floor((16-c)/max(1,8-c))` selected bad sections: outside its core the
nonzero residual pair is killed by at most one projective label, and each
section needs the stated number of fresh hits. The capacities for cores
of sizes four, five and six are 3, 3 and 5.

First restrict to selected supports of exactly eight sites. Fix one such
support `S`, and let `n_j` count other selected eight-sets meeting it in
exactly `j` sites. If all cores have size at most six, then

```
n₆ ≤ 4,                 n₅ + 2 n₆ ≤ 16.                 (1)
```

There is at most one six-core inside `S`, since two would meet in at least
four sites. It contributes at most four other labels. Five-cores inside
`S` have complementary triples meeting pairwise in at most one point.
There are at most eight such triples: through any of eight points the
other two points of these triples are disjoint, so its degree is at most
three, and the total number of incidences is at most 24. Each five-core
contributes at most two other labels.

If a six-core occurs, every complementary triple of a five-core must lie
inside that six-core: the two complementary sets are disjoint by the
intersection bound three. A triple packing on six sites has at most four
members, since every point has degree at most two. Thus in this case
`n₅≤8` and `n₆≤4`. In the other case `n₆=0` and `n₅≤16`. This proves (1).

## Three positive kernels

For two eight-subsets of sixteen sites with intersection size `t`, put

```
g₁(t) = (t-4)/4,
g₂(t) = (15t²-120t+224)/224,
g₃(t) = (t-4)(13t²-104t+168)/672.
```

Each is a positive semidefinite kernel. Here is a direct construction,
without invoking an external association-scheme bound. For `j=1,2,3`,
index coordinates by ordered lists of `j` ordered pairs of mutually
distinct sites. Give an eight-set `S` the coordinate
`∏(1_S(a_i)-1_S(b_i))`. The Gram product of two such vectors depends
only on their four cell populations `(t,8-t,8-t,t)`. Dividing by the
positive squared norm `2^j (8·7·…·(9-j))²` gives `g_j` above.
To compute the product recursively, the first ordered pair must link
cell 00 to 11, contributing `2ad`, or 01 to 10, contributing `-2bc`;
delete those two sites and continue. This gives the displayed polynomials
exactly. A sum over any finite family is a sum of coordinate squares,
so is nonnegative over the rationals, irrespective of the field in which
the original received words live.

Use the price

```
F(t) = 3(t-4)(t-2)(t-1)/16
     = 1 + (177/26)g₁(t) + 14g₂(t) + (126/13)g₃(t).
```

All three coefficients are positive. `F(8)=63/2`, `F(5)=9/4`,
`F(6)=15/2`, and `F(t)≤0` for integral `0≤t≤4`. For a family of `s`
eight-sets with the preceding local bounds, Gram positivity and (1) give

```
s² ≤ Σ_{S,T} F(|S∩T|)
   ≤ s (63/2 + (9/4)·16 + 3·4) = (159/2)s.
```

Hence **s≤79**. With no six-core the same proof gives `s≤67`.
With no core larger than four use instead

```
G(t) = 15t(t-4)/16 = 1+15g₁(t)+14g₂(t).
```

It has diagonal 30 and nonpositive off-diagonal values, giving `s≤30`.

## Longer agreements are retained

When all cores have size at most five, mark any eight sites of every
selected full support. Distinct markings cannot intersect in more than
five sites. An intersection of size five is a full five-core, so all
labels yielding that core still obey capacity three. The complementary
triple argument still gives `n₅≤16`, establishing the **67 bound for all
labels**, including decoders with more than eight hits. The same marking
argument, using only overlap at most four, establishes the full 30 bound.

For a six-core the marking argument would lose information: a six-core
can extend outside a marked eight-set. Instead retain full supports and
use the four-anchor invoice from `sixteen-cubic-all-directions.md`.
Every eight-hit full support costs at least `64/3`; every longer full
support costs at least `binom(9,4)/5=126/5`, because every head capacity
is at most five. All four-anchors together pay at most `binom(16,4)=1820`.
If `s` supports have eight hits and `l` have more, then

```
320s + 378l ≤ 27300,       s≤79,
```

which implies `s+l≤84`. This is the claimed unrestricted weak-head-sector
bound. It does not assume all bad labels possess an exactly eight-hit
decoder.

## An exact obstruction to overlap-only improvement

The thirty affine hyperplanes in the binary affine space `F₂⁴`, viewed
only as eight-subsets of sixteen sites, have pairwise intersection zero
or four. They attain equality in the quadratic price: the Gram total is
`30²`. They also satisfy the triple-flower rule: if three supports share
four sites then their three pairwise intersections are that same four-set.
No four-set belongs to more than three supports. The replay checks all
triples and all 1,820 four-sets.

This is **not** a Reed–Solomon witness: it supplies neither a field domain,
received pair, decoding cubics nor distinct challenge values. It shows why
the overlap and anchor conditions just used cannot by themselves replace
30 by 29 in the four-core sector. The actual 29-label lower witness has
seven-cores and is outside all three hypotheses here.

## Reproduction and scope

Run the following commands from the repository root.
```sh
ulimit -v 8388608
python3 -B scripts/probes/probe_sixteen_cubic_overlap.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SixteenCubicOverlap.lean
```

The ten Lean axiom audits allow only `propext`, `Classical.choice` and
`Quot.sound`. Finite controls enumerate every four-anchor head and every
selected label on random domains in characteristics 17, 19 and 97,
prescribed weak-head examples, and the 29-label control. They
also check the full-core intersection identity. These controls are not
an extrapolation to other fields.

For positive interleaving width, generic scalarization into a rational
function field preserves joint interpolation, badness and the head-cap
hypothesis, so the sector bounds persist. No length-`2³⁰` named-prime or
BLS-to-256-bit cutoff changes. Exact `M₈` and budget 29 remain open.
