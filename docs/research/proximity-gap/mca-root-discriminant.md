# The local discriminant from root heights

For one squarefree layer in [the shared degree bound](mca-shared-price.md#3-a-coefficient-that-controls-the-remaining-contact),
work in the local monic chart over a splitting field with additive
valuation $v$, normalized by $v(T)=1$. The roots $x_i$ are distinct,
and all have nonnegative order since the polynomial is monic integral.
Put $h_i=\min(v(x_i),1)$, assigning height one to a zero root.

For $a\ge b>0$ put $\nu_{ab}=\min_j(av(p_j)+bj)$ over the nonzero
coefficients of $P(U)=\sum_j p_jU^j=\prod_i(U-x_i)$. Then
$$
 \nu_{ab}=\sum_i\min(a h_i,b).
$$
Indeed set $r=b/a$ and keep the **last** index $k$ attaining
$\min_j(v(p_j)+rj)$. On multiplying by $U-x$, the minimum increases
by $\min(v(x),r)$. For $v(x)<r$ the last index stays $k$.
For $v(x)\ge r$, including a zero root, the new last index is $k+1$.
Even at equality the term from the old coefficient $k+1$ has strictly
larger order there. This gives the formula by induction.

Write $e=\sum_i h_i$ and let $d$ be the discriminant order. The
ordered product of differences, up to sign, gives
$$
 d+e\ge\sum_{i,j}\min(h_i,h_j).
$$
Choose $m=2$ or $3$ and split $mh_i$ into successive parts
$x_{i,a}=\min(mh_i,a)-\min(mh_i,a-1)$, $1\le a\le m$.
Each is in $[0,1]$, so $\sum_a x_{i,a}x_{j,a}\le m\min(h_i,h_j)$.
Summing first on the pair gives
$$
 \sum_{a=1}^m\left(\sum_i x_{i,a}\right)^2\le m(d+e).
$$
For two parts their sums are $\nu_{21},2e-\nu_{21}$.
For three they are $\nu_{31},\nu_{32}-\nu_{31},3e-\nu_{32}$.
Expanding yields
$$
 d-e(e-1)\ge (\nu_{21}-e)^2,\qquad
 6(d-e(e-1))\ge (\nu_{31}+\nu_{32}-3e)^2+3(\nu_{31}-\nu_{32}+e)^2.
$$
The last square retains a possible imbalance omitted from the earlier
estimate. This calculation alone does not improve the numerical floor.

[The root calculation](../../../ArkLib/Research/ProximityGap/Frontier/McaRootDiscriminant.lean)
checks the two inequalities for explicit root sums and the order of
the ordered product, given distinct roots and valuation conditions.
[The weighted-order proof](../../../ArkLib/Research/ProximityGap/Frontier/McaWeightedRoots.lean)
uses the coefficient minimum with variable weight $r$.
The local change of coordinates, extension of the valuation, and
the transition to the global degree bound are separate steps.

## Why the extra order cannot be one

This exclusion does not need a splitting field. For nonzero coefficients
write $v_i=v(p_i)\ge0$ and $\delta_i=v_i+i-e\ge0$. Then
$$
 A=\nu_{31}-e=\min_i(\delta_i+2v_i),\qquad
 B=\nu_{32}-2e=\min_i(2\delta_i+v_i).
$$
Each of the expressions inside the minima is at most twice the other.
Thus $A\le 2B$ and $B\le 2A$. If $A+B=1$ this would force
$1/3\le A\le 2/3$, impossible for integral orders.

## A primitive layer need not be monic

The same estimate holds without the local fractional linear change
of coordinates. Write $P=L\prod_i(U-x_i)$ with $r$ distinct roots
and let the minimum valuation of its coefficients be zero. Retain the
possibly negative heights $h_i=\min(v(x_i),1)$. Put
$t_i=\min(h_i,0)$ and $z_i=h_i-t_i$. Weight zero on the variable
in the product formula gives $v(L)+\sum_i t_i=0$. Consequently for
$0\le b\le a$,
$$
 \nu_{ab}=av(L)+\sum_i \min(ah_i,b)=\sum_i\min(az_i,b).
$$
For $i\ne j$,
$\min(z_i,z_j)+t_i+t_j\le\min(h_i,h_j)\le v(x_i-x_j)$.
Summing gives
$$
 \sum_{i\ne j}\min(z_i,z_j)
 \le \sum_{i\ne j}v(x_i-x_j)+(2r-2)v(L).
$$
The right side is precisely the order of the discriminant. Apply the
same calculation with $z_i\in[0,1]$ in place of $h_i$. This argument
uses the valuation on a splitting field and the root-product formula
for the discriminant. It requires no choice of a projective coordinate
and accommodates a drop of degree at the site.

[The monic module](../../../ArkLib/Research/ProximityGap/Frontier/McaMonicLayer.lean)
relates explicit coefficient minima to the root sums and proves
the exclusion of one. The [primitive module](../../../ArkLib/Research/ProximityGap/Frontier/McaPrimitiveLayer.lean)
allows the leading coefficient to vanish on reduction. Its conclusion
uses the order of the ordered product plus $(2r-2)v(L)$. Providing a
splitting field with the extended valuation and identifying this expression
with the order of the polynomial discriminant remain external.
