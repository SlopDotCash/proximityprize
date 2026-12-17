# Shortening through a common set of hits

[The Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/McaAnchorShortening.lean)
answers the shortening and incidence parts of
[#4785](https://github.com/SlopDotCash/proximityprize/issues/4785).
The field is arbitrary and the site map is injective. A width index
selects a column. All columns use the same anchor, and a site counts
only if every column agrees there. Use homogeneous coefficients $(a,b)$,
including $(0,1)$ at infinity. Distinct projective labels have nonzero
pairwise determinants.

## Keep the chosen decoder

Fix a set $A$ of $b_0<k$ sites. Write $I_A$ for the interpolant of
degree below $b_0$ and $Z_A$ for the monic vanisher of those sites.
For each column of each received row $u$ use the same operation
$$
                u_A=(u-I_A u)/Z_A
$$
off $A$. The entries at the deleted sites never enter the shortened
support. Linearity gives the same transformation for every combination
$au+bv$. For a decoder $f$ hitting $A$, division by $Z_A$ has remainder
$I_A(au+bv)$. The quotient has degree below $k-b_0$. Its entire agreement
set off $A$ is precisely the old set minus $A$.

A joint explanation consists of two polynomial rows fitting the two
received rows across the chosen support and combining to the chosen
decoder. Quotients preserve such an explanation. Conversely restore
each row by $p\mapsto I_A u+Z_A p$. This fits the deleted sites, preserves
the remaining fits, and restores the same decoder by linearity. Thus
nonjointness holds in both directions. For disjoint anchors $A,T$, the
identity
$$
 I_{A\cup T}u = I_A u+Z_A I_T(u_A)
$$
follows from interpolation uniqueness. Hence successive shortening gives
the identical remaining word and decoder. The proof includes empty
anchors and all $k$, in particular $k=2,3,4$.

## Count labels, retaining every hit

Let $S_z$ be the full support of the decoder chosen for each label $z$.
For $x_A$ counting labels through $A$, count incidences with one extra
site in two orders to obtain
$$
 \sum_{i\notin A}x_{A\cup\{i\}} =
 \sum_{z:A\subseteq S_z}(|S_z|-|A|).
$$
The right side includes all hits beyond the threshold $t$. If every child
has at most $h$ labels, then $x_A(t-|A|)\le(n-|A|)h$.

For degree below four on sixteen sites and at least eight hits, call a
family weak here if any two distinct selected supports share at most
six sites. Through four common sites, each decoder is the corresponding
section of the two degree-below-four interpolants. Thus every common hit
of two distinct labels is a hit of all labels through those four sites.
Lean proves this directly, using the determinant to identify the two
received values in each column.

Fix a two-site anchor and remove it from all supports through it. The
four-site property gives the [pair rectangle property](affine-pair-deletion.md)
on the remaining fourteen sites. Each support has at least six hits.
If four or more labels contain a given residual pair, their common part
has size $d$ between two and four. The other hits are disjoint by the
rectangle property. Thus $r(6-d)\le14-d$ for $r$ such labels, forcing
$d=4$ and $r\le5$.

* If all residual pair counts are at most three, each site belongs to
  at most $\lfloor13\cdot3/5\rfloor=7$ labels. The total is at most
  $\lfloor14\cdot7/6\rfloor=16$.
* Otherwise remove the four common sites and the at most five labels
  through them. Every other label loses at most one hit. On the ten
  remaining sites those labels retain at least five hits and inherit
  the **original** pair cap of five. The Lean deletion recurrence rejects
  twelve such labels, so there are at most $5+11=16$ altogether.

Returning to sixteen sites gives at most $\lfloor15\cdot16/7\rfloor=34$
labels per site and at most **68** weak labels. For a seven-site core
with at most nine sections, suppose the other labels form a weak family
and each meets that core in at most three sites. Each outsider has five
or more hits on the nine exterior sites, with pair counts still at most
sixteen. The two counts give at most 32 per site and 57 outsiders,
hence at most **66** labels including the sections.

## Scope and replay

The upper bounds apply to selected decoders satisfying the stated
intersection conditions. Multiple rich heads and the global assembly
remain in the [joint matching proof](sixteen-cubic-joint-matchings.md).
Its smooth-domain result of 67 has a separate characteristic hypothesis.
The unrestricted sixteen-site bound of 71 and the long-code thresholds
are unchanged. These local restrictions give no direct long-code safety
bound.

With the [pair deletion module](../../../ArkLib/Research/ProximityGap/Frontier/PairDeletion.lean)
available, run

~~~sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaAnchorShortening.lean
~~~
