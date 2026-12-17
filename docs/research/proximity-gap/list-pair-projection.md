# One pair per support and at most two messages per cubic family

At half rate on $n=2^{30}$ sites, any fixed set of at most $3n/8$ sites
contains **all the common hits of at most one unordered pair** of distinct
listed words, as soon as each word has at least $43n/64=721420288$ hits.
This improves the [earlier bound of ten](list-support-caps.md) and
requires fewer agreements. It handles all interleaved coordinates jointly
on an arbitrary injective grid, in any field.

A common hit means that both words match the received word at a site.
The statement also applies when the set contains all agreement sites of
the two words, since these include their common hits.

## A four-term count

Write $n$ for the length, $K$ for the maximum number of agreements
between distinct words and $a$ for the minimum score against the same
received word. For each listed word $f$ let $E_f$ be its set of misses.
Then
$$
 |E_f|\le n-a,\qquad |E_f\cap E_g|\le n+K-2a\quad(f\ne g).
$$
The second inequality follows by counting the union of the two hit sets.
For Reed–Solomon messages of degree below $k$, take $K=k-1$ by the root
bound in a differing coordinate.

Suppose $Z$ covers all the common hits of two pairs. Every site outside
$Z$ is a miss for at least one endpoint of each pair.

* If the pairs share one word, the complement is covered by its misses
  and the double misses of the other two. Thus $|Z|\ge 3a-n-K$.
* For disjoint pairs the complement is covered by four double-miss
  sets, one for each choice of endpoints across the pairs. Thus
  $|Z|\ge 8a-3n-4K$.

At $a=722281590$ the two lower bounds are **556,232,035** and
**409,543,604** sites respectively, both greater than $402,653,184$.
The [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/ListPairSupport.lean)
also gives the threshold above, using $K=n/2-1$. A collection of
$d$ small sets therefore covers at most $d$ unordered pairs in total.
If every pair among $X$ words is covered, $X(X-1)\le2d$.

## Eight fibres, all residues at once

Put $m=n/8$. Suppose all grid points have a common nonzero $n$th power.
The labels $y=x^m$ have at most eight values, each with at most $m$
preimages. The length forces equality throughout. In particular the
argument applies to any multiplicative coset of this size.

Join two listed words if their common hits occupy at most three labels.
Pad their label set to size three, then apply the preceding result.
There are at most $\binom83=56$ edges, equivalently **112 ordered
pairs**. The [Lean count](../../../ArkLib/Research/ProximityGap/Frontier/ListPairProjection.lean)
uses the whole list, with no restriction to a fixed residue class.

A sufficient condition is that in **one** interleaving coordinate the
difference is $X^r Q(X^m)$ for some nonzero $Q$ of degree at most three.
All common hits then map to roots of $Q$. The witness coordinate and
exponent may vary with the pair. This applies in particular when the
two scalar polynomials differ only on one exponent residue modulo $m$,
since $k=4m$.

## Why three members are impossible

The graph has no triangles for $3a>2n$. In any hypothetical triangle,
some site has three hits, since the sum of the three scores exceeds
$2n$. Call its label $y$. On that fibre pay at most two extra hits
per site beyond the first. Outside the fibre, any additional hits at
a site are bounded by the number of simultaneously hitting pairs.
Each pair has at most two other labels. Thus the total score is at most
$n+2m+3\cdot 2m=2n$, a contradiction.

Consequently, any family in which each pair has a witness coordinate of
the stated form contains at most two words. See the [triangle and family
theorems](../../../ArkLib/Research/ProximityGap/Frontier/ListPairTriangle.lean).
They use the fibre size bound alone, so the common-power hypothesis can
even be dropped for these conclusions.

## Sharpness

**Using just the distance bound.** At $43n/64-1$ hits it is possible
for two pairs of abstract words to be covered by the same $3n/8$ sites.
Use zero as the received symbol throughout and give each missed word
its own private nonzero symbol. Inside the set put four hits on
$11n/32-2$ sites and only the first or only the second pair on
$n/64+1$ sites each. Outside put one hit from each pair, distributing
the four combinations equally. Cross pairs agree on $n/2-2$ sites each.
This example concerns the distance argument and need not be polynomial.

**For the two-member conclusion on a coset.** Normalize to the subgroup
and choose $i$ of order four. With $Y=X^m$, take
$$
 0,\qquad (Y-1)(Y^2-i),\qquad
 \frac{-1-i}{-1+i}(Y-1)(Y^2+i).
$$
All three agree at $Y=1$. For each of $Y^2=i,-i,-1$, one pair
agrees on both labels. Choose the repeated value at these sites.
The three values over $Y=-1$ are distinct. Split its $m$ sites as
evenly as possible among them. Each word gets at least
$5m+\lfloor m/3\rfloor=\lfloor2n/3\rfloor$ hits. This shows sharpness
of the triangle threshold on the actual polynomial family.

The [finite checks](../../../scripts/probes/probe_list_pair_projection.py)
verify the counts and the order-eight arithmetic over eight small fields.
The examples are written arguments. The main counting statements are in Lean.

## What is missing

A large list can still have most of its common-hit sets on four or more
labels. The [half-grid argument](list-root-cover.md) bounds how many
differences can concentrate near any one such set. A global bound
requires an upper bound on the number of widely separated supports
that polynomial differences on the same word can realize.
