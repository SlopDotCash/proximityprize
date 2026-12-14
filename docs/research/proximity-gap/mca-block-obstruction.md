# Why two block enlargements stall on a production third-order profile

This is a local obstruction, with no new safety or failure bound.
It concerns the transfer of the two-representative device in
[the block argument](mca-block-intersection.md#3-two-lifts-of-one-local-class)
to the signed local quotient of
[small surfaces](mca-small-surfaces.md#2-obtaining-a-second-equation).
Dropping the homogeneous degree in one lift, the direct analogue,
gives **zero** extra dimensions throughout \(2q\ge3W\).
Dropping the index cap instead can enlarge both spaces, but at the
actual limiting comparison the sign is wrong by over \(3.5\cdot10^{12}\)
dimensions. Even selecting **arbitrary scalar powers** cannot help if
one pays for the whole extra output space at each scalar power
reached by multiplication. At contact 14 an analogous obstruction
holds for selecting pairs of scalar and total jet degree except
possibly at one received line. A more precise calculation of actual
leakage or a change of support could avoid these obstructions.
In particular the result does not show that the actual local
multiplication map has full rank on the new directions.

## The homogeneous block

Keep the notation and band theorem of [capped rank](mca-capped-rank.md#1-local-rank-with-four-caps).
Fix total jet degree \(t\), scalar exponent \(c\), last exponent cap
\(L\) and shift \(y=I-b\) with \(b\) the nonnegative site exponent.
Write \(I=i+2j+3l,\ x=i+j+l,\ z=I-x,\ s=t-x,\ e=W-I,\ f=L-l\).
In the rescaled homogeneous inputs \(H_0,\ldots,H_3\) take the span
of monomials with
\[
              x\le t,\quad l\le L,\quad y\le I\le W .
\]
The block map is the change to partial alternating sums \(V_a\),
followed by projection \(\pi\) to output indices strictly below
\(M=q+y-t\), where \(q\) is the local truncation order.
The change preserves all three upper bounds in both directions.
One may dehomogenize at \(V_0=H_0=1\), still tagging outputs by their
original \(t,c,y\). This lets one compare different caps on \(x\)
in the same filtered coefficient ring.

Let \(D(t,W)\) be the space with the three upper bounds only.
Write \(A_y\) for low-input projection to \(I<y\) and
\(U(t,W)=D(t,W)\cap\ker A_y\). The exact ordinary block rank is
\[
 \dim\pi U(t,W)=\dim\pi D(t,W)-\dim A_y D(t,W)+B(t,W),
\]
where \(B(t,W)\) counts the indices in \(D(t,W)\) with \(I<y\)
and \(z+G\ge M\), using
\[
 g=\min(3e,2e+f,e+i+j,e+i+f,\lfloor(6e+3i)/4\rfloor,
                  \lfloor(4e+2i+f)/3\rfloor),\qquad
 G=\min(3s,2s+f,g).
\]
The block comparison uses this identity only for \(y\le t\) when
dropping \(t\), and \(y\le W\) when dropping \(W\). In these ranges
every low input in the enlarged space still belongs to the smaller
space. In either case the original upper-bound space and the enlarged
high-input space sum to the full enlarged space. Therefore the gain
in dimension from intersecting their two images in place of
\(\pi U(t,W)\) equals the increase in \(B\) alone.

## Dropping the homogeneous degree

Intersect \(\pi D(t,W)\) and \(\pi U(\infty,W)\), where \(x\le W\)
still holds, so using homogeneous cap \(\max(t,W)\) suffices.
At \(M>W\) the projection is injective on the whole larger space.
There is no increase for any \(y\) then. At \(M\le W\) and
\(2q\ge3W\), we have \(t-y\ge q-W\ge W/2\). Thus \(y\le t\).
In \(B(t,W)\) the indices satisfy \(x\le I<y\), so \(s>W/2\).
Both degree-dependent bounds \(3s,2s+f\) exceed \(W\), whereas
\(g\le e+i+j\le W\). Consequently \(B\) is unchanged on removing
the degree cap. This argument includes \(M\le0\) or \(y\le0\),
when one of the low projections is zero.

The conclusion still holds if the first lift is allowed to drop its
upper index and last-jet caps. Indeed, in the output basis each upper
bound on \(x,I,l\) separately cuts out a coordinate subspace, since
the alternating basis change preserves the bounds in both directions.
Intersecting the full output with \(x\le t\) and the full output with
\(I\le W,l\le L\) therefore gives precisely \(\pi D(t,W)\).
The second lift already lies in the latter subspace. In the
first-order block argument the last-jet cap coincides with the index
cap.

## Dropping the index

For \(y\le W\) instead intersect \(\pi D(t,W)\) and
\(\pi U(t,\infty)\). Use \(3t\) in place of infinity.
The enlarged band endpoint is \(z+\min(3s,2s+f)\), directly from
the displayed formula, or by taking the redundant cap arbitrarily large.
The increment counts \(I<y\le W\) such that
\[
             g<q+y-t-z\le\min(3s,2s+f).
\]
With \(k=y-I\) this is
\[
 1\le k\le e,\qquad
 \max\{\lceil(q+k)/4\rceil,\lceil(q+k-f)/3\rceil\}
                 \le s < q+k-g .
\]
The gain \(\Delta(H,W,L,q)\) in the full enlarged local ambient
space is thus the sum of \(H+1-x-s\) over these tuples
with \(l\le L,I\le W,x+s\le H\). There is no local jet cap \(V\)
in that ambient space. The two representatives are compatible with
multiplication from reduced to full caps. In fact the shifts of
every multiplier block satisfy \(y_g\le w\) by its index cap \(w\),
so \(y\le W-w\) goes to \(y+y_g\le W\).
Each block of a factor of chart order \(a\) has output order at
least \(a\) including its Laurent prefactor, by disjointness of
block outputs. Thus the products agree at full precision if the
lifts agreed at precision \(q-a\). The first lift respects the full
upper caps and the second respects the lower index bound.
The ordinary block remains available outside the chosen shifts.

At the limiting shape \((h,d,w,l)=(781,19,5,1)\) in the signed
profile \((H,V,W,L)=(28000,436,158,36)\), use \(q_0=409\) and
site order \(a=14\). The population and reduced population are
\(1145677641286,967931166993\), yielding the two adjacent integer
orders 332 and 333. The input and output both have \(2q\ge3W\)
with their respective parameters, ruling out the degree enlargement.
For the index enlargement the full-output loss certificate gives

| Output order | Full gain | Reduced gain at order \(q-14\) | Net discount |
|---:|---:|---:|---:|
| 332 | 19,226,380,996,739 | 15,705,957,669,759 | −3,520,423,326,980 |
| 333 | 19,311,403,450,070 | 15,778,854,864,156 | −3,532,548,585,914 |

The net discount subtracts the whole extra output dimension, exactly
as in the peer estimate. A negative number here means this estimate
cannot improve the ordinary comparison. It is not a lower bound on
actual leakage. See the [integer probe](../../../scripts/probes/probe_mca_block_obstruction.py).

## Sharp threshold at every derivative order

There is an exact version, including the last exponent cap.
Let the derivative order be \(r\ge2\), let \(W\ge1\) be the
total index cap, and let \(L\ge0\) cap the exponent of the last jet.
Put
\[
 b=\max\left(\left\lceil W/r\right\rceil,
             \left\lceil(W-L)/(r-1)\right\rceil\right).
\]
Then the homogeneous-degree relaxation above gives no extra
dimensions in any block at
\[
                        q\ge W+b-1 .
\]
For \(b\ge2\) there is a strict gain at \(q=W+b-2\) provided the
scalar-plus-jet cap permits \(t=b-1\). This threshold refers to
the local enlargement itself. A positive gain on an output block
does not certify any net discount after multiplying.

Use the [all-order band recursion](all-order-taylor.md#2-computing-the-compressed-set)
with \(c=L\) in that recursion. The alternating change of basis and
the comparison of images above remain valid in every order. It
suffices to treat \(1\le M=q+y-t\le W\), since \(M\le0\) gives zero
output and \(M>W\) gives an injection on the upper-capped space.
Then \(t-y\ge b-1\ge0\). For a compressed point \(e\) of index
\(I=\sum j e_j<y\), put \(D_i=\sum_{j\ge i}e_j\),
\(A_1=I-D_1\) and \(C=L-e_r\). Suppose it is accepted in the
absence of a homogeneous cap. It suffices to show \(a_1\le b+A_1\)
for the integers \(a_i\) in that recursion, since
\[
                 t\ge I+b=D_1+A_1+b .
\]

The final replacement by \(f_1^{-1}(M-A_1)\) respects this bound:
the two positive candidates have denominators \(r,r-1\), and
\(A_1\ge e_r\). Before that replacement write \(a=a_1\).
If \(a>0\), choose the last \(i\) such that
\(a_1=\cdots=a_i=a>a_{i+1}\). Then
\[
 a=f_{i+1}^{-1}(u),\qquad
 u=D_i+\sum_{j>i}a_j-(W-M)\le W-i a ,
\]
by the global test \(I+\sum_j a_j\le W\).
For \(i=r-1\), \(a=u\le D_i\le I\), so \(ra\le W\).
Otherwise one of the two ceilings
\(\lceil u/(r-i)\rceil,\lceil(u-C)/(r-i-1)\rceil\)
equals \(a\). In the first case \(a>\lceil W/r\rceil\)
would imply \(u\le W-i a\le (r-i)(a-1)\), impossible.
The second gives \(a\le\lceil(W-C)/(r-1)\rceil\)
by the same argument, hence \(a\le b+A_1\) as required.

For sharpness take \(y=1,\ t=b-1,\ q=W+b-2\), so \(M=W\).
Here \(b\ge2\) ensures \(t\ge y\), so the Laurent prefactor has
nonnegative order. By the block comparison, the only index \(I<y\) is\nzero. It appears in the
compressed band precisely when the band is nonempty. A monomial of
index \(W\) needs at least \(b\) positive-index factors because
their maximal index sum at degree \(t\) is
\((r-1)t+\min(t,L)\). The bound is attained at \(t=b\)
by distributing \(W\) among \(b\) slots of capacities \(r\)
on at most \(L\) slots and \(r-1\) elsewhere. Thus the compressed
count grows by one on dropping \(t\).

In particular the full third-order profile \(W=158,L=36\)
has threshold \(218\), and its reduced profile \(W=153,L=35\)
has threshold \(211\). Both are far below the tested orders.

In fact at this shape the obstruction covers **every attainable
site order**, not only the order 14 realizing the maximum in the
signed comparison. Any primitive factor of jet degree \(d\) and index
\(w\) has order at most \(d+w\) at each site. After recentering there
is a nonzero term with site exponent zero by primitivity. Its block
has shift \(y=I\ge0\), homogeneous degree \(t\le d\), and a nonzero
polynomial after the alternating change of basis. The latter still
has index at most \(w\), hence contributes at some order
\(\le t-y+w\le d+w\). Distinct blocks cannot cancel this term.
With \(d+w=24\) the signed test uses local integer orders at least
\[
 \left\lfloor409-24\frac{967931166993}{1145677641286-967931166993}
 \right\rfloor=278 .
\]
The reduced orders are at least 254. Thus changing the site order
within its actual range does not open a block on either side.

## Arbitrary scalar selections

We now consider the **index** enlargement, at the limiting shape above.
Let \(a\) denote the factor's site order, and write \(q\) from now
on for the **reduced** order. The full order is \(q+a\).
The two profiles for \((H,W,L)\) are
\((27219,153,35)\) and \((28000,158,36)\).
The extra dimensions have labels
\[
 p=(i,j,l,k,s,c),\qquad
 1\le k\le e,\quad l\le L,\quad c+t\le H,\qquad
 q+k\le4s,\quad q+k\le3s+f,\quad s+g<q+k,                    \tag{1}
\]
with nonnegative indices, \(t=i+j+l+s\), and with \(q+a\)
in place of \(q\) on the full side. Here \(k\) is the displacement
\(y-I\) in a block. These labels count dimensions and need not be
monomial representatives of the additional classes.

Let \(\mathcal S\) be any selection of input scalar powers.
Allow any subspace of the extra input classes supported on them.
For output powers in \(\mathcal T\) suppose we debit all extra
dimensions in their slices. It suffices that
\(\mathcal S+\tau\subseteq\mathcal T\) for one
\(0\le\tau\le781-19\). In particular this holds for the rule
charging all scalar powers touched by multiplying by terms of the
translated factor. The factor has jet degree 19, which is preserved
by the translation of the zeroth jet by an affine line and the
translation of the site variable. Any term of that degree has
scalar degree at most \(781-19\).
This rule pays for the entire slice at each formal sum of powers,
without dropping individual outputs that might vanish or already
belong to the ordinary image. The ordinary image and the enlargement
split by scalar power, so the number of new input dimensions is at
most the number of labels on the selected powers.

For \(2\le a\le24\), put \(u=\lceil a/3\rceil\) and send
\[
             (i,j,l,k,s,c)\longmapsto
             (i,j+1,l+1,k,s+u,c+\tau).                        \tag{2}
\]
This preserves \(e,f\), because the index increases by five.
The only entry of the minimum \(g\) to increase is \(e+i+j\),
by one. Hence \(u<a\) guarantees the last strict inequality in (1),
and \(a\le3u\) guarantees both lower inequalities.
The height increases by \(\tau+u+2\le781\).
The map is injective into the paid output labels. Thus even when
the selected powers are sparse, the dimension of the additional
input space cannot exceed the debit.

### Orders zero and one

For \(a=0,1\) we have \(q\ge300\) directly from the signed orders
\[
              q+a\ge409-a\frac{967931166993}{177746474293}-1 .
\]
Take \(u=a\) in (2). The only way the last strict inequality can fail
is if
\[
                   s+154=q+k+j+3l ,
\]
which says \(s+e+i+j+1=q+k\) in the reduced profile. For every
entry satisfying this equality use instead
\[
        (i,j,0,k,s',c+\tau),\qquad
                   s'=\lceil(q+a+k)/3\rceil+l .
\]
The output's last exponent zero distinguishes this branch from (2).
It increases the available slack for \(k\), and the lower inequalities
hold by construction. Writing \(v=q+a+k\ge301\), we have
\(s'\le(v+2)/3+35\), hence \(s'+158<v\).
The full value of \(e+i+j\) at this image is \(158-j\le158\).
This proves the strict upper inequality. Also
\(s\ge v-155>s'\), which checks the total height bound.
The image recovers \(l\) by subtraction and then \(s\) by the
exceptional equality. This completes the injection over all
attainable orders, including both choices of rounding.

## Selecting both scalar and jet degree

At \(a=14\), (2) works for **every** \(5\le u\le13\) and
\(\tau+u+2\le781\). Suppose a translated factor term has scalar
degree \(\tau\) and total jet degree \(t_0\) with \(7\le t_0\le15\).
Choose \(u=t_0-2\). Then (2) shifts the pair \((c,t)\) by exactly
\((\tau,t_0)\). For arbitrary selected pairs the same obstruction
holds if one charges the full extra space on the output pairs
in this translate. Again it concerns the rule based on formal sums
of degrees, irrespective of cancellations.

This strip of degrees can be absent for **at most one distinct
received affine line**. Work over the coefficient field \(K(X,Z)\)
of the factor, retaining \(X\) as indeterminate. Fix a positive-jet
monomial \(U_1^iU_2^jU_3^l\) of degree \(x=i+j+l\) occurring
in a term of jet degree 19. Its coefficient as a polynomial
\(F(Y)\) in the zeroth jet has degree \(19-x\), with \(x\le5\)
by the index cap. If the strip is absent at a site, all coefficients
of \(F(Y+L_\xi(Z))\) at degrees \(7-x,\ldots,15-x\) vanish,
since translation \(X\mapsto \xi+T\) at the site \(\xi\) is invertible.
Equivalently the polynomial \(F^{(7-x)}\) of degree 12 has a root of
multiplicity at least nine at this received line. Characteristic
above 19 suffices. Two distinct lines would give coprime ninth powers
dividing a nonzero degree-12 polynomial. Multiple sites may carry
the same exceptional line.

## Verification boundary

The [scalar injection](../../../ArkLib/Research/ProximityGap/Frontier/McaSparseLift.lean),
[low-order extension](../../../ArkLib/Research/ProximityGap/Frontier/McaSparseLowLift.lean)
and [joint-slice injection and exceptional root bound](../../../ArkLib/Research/ProximityGap/Frontier/McaSparseJetLift.lean)
are Lean statements for the displayed finite conditions. The
compression formulas, identification of the two lifts with these
dimension counts, polynomial translation and passage to the
production shape use the written arguments above. Neither injection
gives a lower bound on the actual rank of leakage under multiplication.
A method that accounts only for selected output blocks or their
actual images could be stronger.
