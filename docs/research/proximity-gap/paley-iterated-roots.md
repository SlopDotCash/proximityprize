# Paley signs on iterated square roots

Let $0<\beta\le1/2$ be fixed. Let $A,B$ be **arbitrary disjoint** sets in an odd prime field of sizes $m,n\ge p^\beta$. Write $\chi$ for the quadratic character. The following is a written reduction of the original signed discrepancy to an interaction of logarithmic order. All the signs in this interaction come from the actual character.

Set $k=\lfloor (\beta/32)\log_2 p\rfloor$. Start with $A_0=A,B_0=B$ and at each step put
$$
 A_i=\{x:x^2+r_i\in A_{i-1}\},\qquad B_i=\{y:y^2+r_i\in B_{i-1}\}.
$$
For $x=x_k\in A_k$ write $x_{i-1}=x_i^2+r_i$ and analogously for $y\in B_k$. Form the $k+1$ binary signs
$$
 S_i(x,y)=\chi(x_i+y_i)\quad (1\le i\le k),\qquad
 S_{k+1}(x,y)=\chi(x_k-y_k).
$$
The sets remain disjoint and no tested difference or sum is zero. With probability $1-o(1)$ for independent uniform $r_i$, all of the following hold simultaneously.

* Every $|A_i|/m,|B_i|/n$ is $1+O(p^{-\beta/4})$.
* The full product is identically $\chi(x_0-y_0)$. Its mean on $A_k\times B_k$ is the original rectangle mean up to $O(p^{-\beta/4})$. The same comparison holds for any one prescribed pair of bounded vertex weights, carried from the original sites.
* Every nonempty proper subproduct has operator norm at most $p^{-\beta/8}\sqrt{|A_k||B_k|}$. In particular arbitrary bounded weights on the two final sets, even chosen after all shifts, give a mean of magnitude at most $p^{-\beta/8}$ for every such product.

One consequence is that the distribution of the $k+1$ signs differs in total variation by $O(p^{-3\beta/32})$ from
$$
             2^{-k-1}\left(1+\delta\prod_i s_i\right),\qquad
 \delta=\mathbb E_{a\in A,b\in B}\chi(a-b).
$$
Indeed use the Fourier expansion on the sign cube and the triangle inequality. Thus an obstruction at the original scale survives even when every proper subproduct has small correlations against **all** vertex weights. The result gives no estimate for $\delta$ itself.

## A square-root split with an arbitrary mask

Take any disjoint $X,Y$ of sizes $M,N$ and any fixed complex matrix $H$ of modulus at most one. Write $X',Y'$ for the inverse images under $z\mapsto z^2+r$. On these sets form
$$
             D_r(z,w)=H(z^2+r,w^2+r)\chi(z-w).
$$
The same estimate holds with $z+w$ by permuting the columns. We claim
$$
  \mathbb E_r\frac{\operatorname{tr}((D_rD_r^*)^2)}{M^2N^2}
       \ll M^{-1}+N^{-1}+p^{-1/2}.                                   \tag{1}
$$
Expand the trace on four underlying labels $a,b\in X$ and $c,d\in Y$. Coincidences cost $O(M^{-1}+N^{-1})$ since a label has at most two lifts. The four mask factors for distinct labels do not depend on $r$. It remains to bound by $O(\sqrt p)$ the sum over all field points of
$$
   z_j^2=j-r \ (j=a,b,c,d),\qquad
   \chi(F),\qquad F=(z_a-z_c)(z_a-z_d)(z_b-z_c)(z_b-z_d).
$$

Over the algebraic closure the four linear classes $j-r$ are independent modulo squares by their distinct zeros. The smooth projective curve $C$ with these four radicals has degree sixteen over the $r$-line, with independent sign flips $\sigma_j$. It is tame with inertia order two at the four finite branch values and infinity and unramified elsewhere. At infinity every ratio of two radicands is a local square. Thus $g(C)=5$ by Riemann–Hurwitz. Its affine equations are smooth since at most one $z_j$ is zero.

**Nonsquareness.** If $F=u^2$ in this geometric function field, then
$$
 \frac{\sigma_a u}{u}=\frac{c_a}{(z_a-z_c)(z_a-z_d)},\qquad
 \frac{\sigma_c u}{u}=\frac{c_c}{(z_a-z_c)(z_b-z_c)}
$$
for nonzero geometric constants $c_a,c_c$. Indeed squaring these identities gives the known ratios because $z_j^2-z_h^2=j-h$. On applying $\sigma_c$ to the first ratio and dividing by that ratio one obtains $(z_a-z_c)/(z_a+z_c)$. Interchanging $a,c$ gives its negative. The two answers must coincide by commutativity of the flips. This is impossible in odd characteristic.

[PaleyRootCommutator](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRootCommutator.lean)
proves this nonsquareness implication in Lean for any field with the indicated
commuting sign changes and fixed square roots of the two constant products.
The construction of the field, the point count, and the probabilistic estimates
are written arguments.

The double cover adjoining $\sqrt F$ is therefore geometrically connected. All factors are affine units, and above infinity each factor has order $1$ or $-1$ because its product with the corresponding sum is a nonzero constant and each radical has a simple pole. Consequently the cover is unramified and has genus nine. Hasse–Weil on these two curves bounds the difference of their affine point counts by $O(\sqrt p)$, since only a bounded number of points are removed at infinity. This difference is precisely the desired character sum, proving (1).

## Preserving the signed average

The multiplicity of a lift of $a$ is $1+\chi(a-r)$. For any fixed matrix $W$ of modulus at most one on $X\times Y$,
$$
 L_r=\mathbb E_{a,b} W(a,b)
           ((1+\chi(a-r))(1+\chi(b-r))-1)
$$
satisfies $\mathbb E_r|L_r|^2\ll M^{-1}+N^{-1}+p^{-1/2}$. For either linear term use the complete pair identity. For the quadratic term expand the square. Coincident rows or columns cost $O(M^{-1}+N^{-1})$, and all other quartics have four distinct roots so Hasse–Weil gives $O(p^{-1/2})$ after normalization. The same variance bound for either relative size change follows from the linear calculation alone.

Condition on previous shifts and continue while both sizes are at least half their original sizes. With failure probability $O(p^{-\beta/3})$ at a step, the size changes and $L_r$ for the original sign and its prescribed weighting pulled to the current sets are all at most $p^{-\beta/3}$ in absolute value. After division by the new sizes the signed means thus change by $O(p^{-\beta/3})$. Iterating and using $k=O(\log p)$ proves the first two claims, with the identity following from $x_{i-1}-y_{i-1}=(x_i-y_i)(x_i+y_i)$.

## The operator bounds

At step $i$ the last difference is split into the new sum and the new difference. A product selecting exactly one new factor is of the type in (1), with mask the product of any of the previous sum signs. Conditional on the past, each of these $2^i$ choices has
$$
          \|D_{r_i}\|_{\rm op}\le p^{-3\beta/16}\sqrt{MN}
$$
except with probability $O(p^{-\beta/4})$ by (1) and Markov. Union over all steps and choices still gives $o(1)$ failure probability.

Selecting both new factors or neither simply pulls back a previous product. Any nonempty proper final product has a last step at which exactly one new factor was selected, working backwards and contracting both factors to the previous difference whenever both occur. Otherwise the product was empty or full to begin with. A pullback duplicates any row and any column at most twice, increasing the unnormalized operator norm by at most two. Thus every proper nonempty product has normalized norm at most
$$
            (1+o(1))2^k p^{-3\beta/16}\le p^{-\beta/8},
$$
as claimed.

## Boundary

A discrepancy bound for the full product on the inverse images just described would imply the original one. Conversely the original conjecture controls that product on these images, since no original label has multiplicity above $2^k$ and large supports remain polynomial after splitting the integer multiplicities into level sets. In detail, pairs of levels with at least one side smaller than $p^{\beta/2}$ account for at most $O(2^k p^{-\beta/2})$ of the normalized mass by summing over that side first. Apply ordinary discrepancy to all other levels. Arbitrary overlapping original rectangles reduce to the disjoint case by a random bipartition, retaining each off-diagonal ordered pair with probability $1/4$ and discarding negligible small parts.

This reduction isolates a specific obstacle to arguments that discard one of the signs or test only lower-order correlations. On the cube alone even $\delta=1$ is compatible with perfect uniformity on every proper subset. A proof by this route would have to use further relations among the quadratic preimages.
