# A quarter unit per outside site

At dimension two on every smooth 32-site coset, the first MCA failure
is **29 errors** and first list failure is **31 errors** whenever
$1371\le\lfloor q/2^{128}\rfloor\le4959$. This adds budgets 1371 and
1372 to the [odd-plane result](odd-plane-pencils.md). The statement
holds for every positive finite width, with real safe radii $[0,29/32)$
and $[0,31/32)$ respectively.

The new geometric bound is **at most 1371 spanned planes of size at
least four** under the previous exclusions. Counting sites gives
a stronger restriction than counting lines alone. We reserve all the
five-site plane payments for parity and still obtain a quarter unit
for every site outside the large and exceptional planes.

## Four units of surplus

Use the [line-pencil account](affine-line-pencils.md) and
[local exclusions](tight-plane-exclusion.md) on the order-32 coset in
the [field-size sieve](hesse-budget-sieve.md). These inputs also apply
in characteristic zero or above $192^8$. Take 32 received sites with
distinct abscissas. The collinear case is immediate. Assume the number
$M$ of spanned planes with at least four sites is at least 1372. With
the same nonnegative plane and full three-site line charges as before,

$$
\sum_\pi b_\pi+\sum_K\ell_K+\frac{17}4(32-U)=1376-M\le4.
$$

Thus all sites are covered by three-site lines. Call those lines
triples. For $D\ge4$ globally longest, each plane in the pencil of a
longest line costs at least $(32/5)(x-D)/(32-D)$ by the profile
calculation. Summing over the pencil costs at least $32/5$. Hence the
longest line has size three.

Repeat the [odd-plane classification](odd-plane-pencils.md) allowing
four units. In addition to the old planes, these are all possible
exceptional profiles. Here $x$ is the size and $a$ counts triples.

| $x$ | $a$ | $b_\pi$ at least |
|---:|---:|---:|
| 6 | 0 | 4 |
| 6 | 2 | 7/2 |
| 6 | 3 | 11/5 |
| 7 | 5 | 5/2 |
| 8 | 7 | 13/6 |
| 9 | 9 | 11/3 |
| 11 | 16 | 43/20 |
| 13 | 26 | 9/4 |

There is at most one exceptional plane $X$ since each costs at least
$43/20$. A **large** plane is still one of $(x,a)=(7,6),(9,10)$.
Write $u,v$ for their respective counts. Call a site **outside** if
it belongs to neither a large plane nor $X$, and let $z$ count these sites.

## Two uses of the same account

A triple $K$ in a plane $\pi$ meets $c_{\pi K}$ other triples there at
sites. Its active planes have $c_{\pi K}>0$. The local and global
degrees in triples are $r_i$ and $d_i$. In particular
$\sum_\pi c_{\pi K}=\sum_{i\in K}(d_i-1)$ and

$$
\ell_K=\sum_{\pi\supset K}p(c_{\pi K})-7+\sum_{i\in K}\frac{17}{4d_i}.
$$

We use two allocations of the plane charges. In both, reserve $b_X$
in full. Never use both allocations on the same triple.

**Outside sites.** For a triple in neither a large plane nor $X$, the
only possible active planes have $(x,a)=(5,2)$ or $(6,4)$. Credit it
only $1/20$ per $(6,4)$ plane, a quarter of that plane's charge.
Since $p(1)=3/4\ge1/2$ and $p(3)+1/20=3/2$, its resulting charge is at
least $\sum_{i\in K}h(d_i)$ where

$$
h(d)=\frac{17}{4d}+\frac{d-1}{2}-\frac73 .
$$

For $1\le d\le15$, $h(d)\ge1/12$ and $d h(d)\ge1/4$, with equality
in the latter only at $d=3$. Every triple through an outside site
qualifies. This yields at least **$z/4$** in total. Equality requires
every outside site to have degree three and every triple touching an
outside site to stay entirely outside, since even a single inside
incidence on such a triple costs at least $1/12$ extra.

**Overlaps.** On a chosen triple in a large plane, credit the full
[fixed shares](odd-plane-pencils.md) of $1/4,1/20,0,3/40$ from its
active planes of types $(5,2),(6,4),(7,6),(9,10)$ respectively.
Each $p(c)$ plus share is at least $3/4+c/4$, with an additional
$1/24$ on a large plane. If $X$ also contributes, use its unaugmented
$p(c)$, which falls short by at most $1/4$ for every possible positive
count $1\le c\le15$. A triple in a large plane with at least three
active planes will be called costly. Using
$17/(4d)+(d-1)/4\ge29/16$, each such triple now costs at least

$$
3\cdot\frac34+\frac1{24}+3\cdot\frac{29}{16}-7
=\frac{35}{48}
$$

in the absence of $X$, or $35/48-1/4$ when $X$ exists. There can be
at most five costly triples without $X$, and at most three with $X$.
In this argument we use no parity payments. The fixed shares of a
six-site plane used by the two allocations go to distinct triples,
so the outside charge is still available.

## Large planes are disjoint

If two large planes share a triple, at least two of the three sites
on it have local degree at least three in each plane. The other
degrees are at least two. At a site of degree at least three in one
plane, each nonshared triple through it in the opposite plane is
costly. Indeed, joining that triple with each incident triple of the
first plane gives distinct active planes. Coincidence would put two
intersecting triples of the first plane and a triple outside it into
a single plane. A site of degree at least three on both sides therefore
forces at least four costly triples. A site with this degree on just
one side forces at least one. There are at least six in total, since
the two sets of high sites each have size at least two. Nonshared
triples counted at different sites cannot coincide. This is impossible.

Now two large planes meeting at a site $i$ have no common triple.
Every incident triple in either plane is costly. It has its own
plane and at least two distinct joins with incident triples of the
other plane. This forces at least four costly triples through $i$,
ruling out $X$. A second site of overlap anywhere would force at
least seven costly triples since at most one can pass through both
sites. Three large planes through $i$ would force at least six.

We are left with a single pair of large planes meeting at one site.
Let $j$ count the nine-site planes in this pair. There are at least
$4+j$ costly triples through that site. We use the overlap allocation
only on these triples. The other $v-j$ nine-site planes retain their
entire charge because they are disjoint from the pair. Thus

$$
7u+9v+z=33,\qquad
\frac{35}{48}(4+j)+\frac z4+\frac34(v-j)\le4 .
$$

But $u+v\le4$ by the first identity. The left side of the second inequality
is $(536-84u-72v-j)/48$. Since $j\le v$, it is at least
$(536-84\cdot4)/48=25/6>4$. Thus all large planes are disjoint.

## Spend the unused five-site charges on parity

We now use only the outside allocation. Each large plane has three
or six full two-site lines respectively. For every such line choose
another odd plane in its pencil, as in the
[parity argument](odd-plane-pencils.md). None is large. A three-site
partner serves at most one demand and costs $1/4$. A five-site
partner can serve at most two since the large planes are disjoint
and two distinct planes share at most one full pair. It costs at
least $1/2$, **including** the case of two triples. All these payments
are still available.

If $X$ exists and serves $t$ demands, then $t\le u+v$. It intersects
the large planes in at least $2t$ sites. The nine-site charges are
fully available. We get

$$
7u+9v\le32,\qquad 32+2t\le z+7u+9v+13,\qquad
\frac{43}{20}+\frac{z+3u+9v-t}{4}\le4.
$$

The integer inequalities have no solution. The checker allows every
$t$ in the indicated interval, even if $X$ is even.

Without $X$ we have

$$
7u+9v+z=32,\qquad z+3u+9v\le16.
$$

Hence $u=4,v=0,z=4$, with equality throughout. Each outside site
would need three triples entirely on the four outside sites. Through
one site they use six distinct neighbors among only three available.
This proves **$M\le1371$**.

## Scope and checks

The [projection and endpoint arguments](affine-line-pencils.md) give
the asserted operational statements, using the
[odd-characteristic bound](affine-four-hit-rigidity.md) above the
sieve band. This does not determine the exact four-agreement maximum.

    python3 -B scripts/probes/probe_plane_site_debits.py
    python3 -BO scripts/probes/probe_plane_site_debits.py
    scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.OddPlanePencils
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PlaneSiteDebits.lean

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/PlaneSiteDebits.lean)
checks the local price inequalities, the costly-triple bound, the star
counts from their incidence hypotheses and the final integer alternatives.
The profile calculation is an exact finite replay. The geometric
classification, incidence interpretations and assembly are written.
