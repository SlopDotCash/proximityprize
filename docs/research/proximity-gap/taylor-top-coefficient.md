# A uniform contact bound for a coefficient of highest weight

The initial experiments on coefficients of $Y_4$-linear equations
checked small matrices for weights five through twelve. The
[compression theorem](taylor-compression.md) gives a uniform replacement.
It also identifies the role of the cap on the last variable.

Let $G\ne0$ have derivative weight $W\ge1$, last degree $c$, and
coefficients in a field of characteristic zero or greater than the
relevant degrees. Let $t$ be the largest total jet degree among its
monomials of weight $W$. Choose any such monomial with nonzero scalar
coefficient $C(X)$. Put
$$
             \lambda=\max(\lceil W/4\rceil,\lceil(W-c)/3\rceil).
$$
Every weight-$W$ monomial uses at least $\lambda$ positive-index
jet variables counted with multiplicity, so $\lambda\le t$.
At every site $a$ and ordinate $y_a$, let $g_a$ be the forward
[Taylor contact](coupled-incidence.md#3-quotient-cancellation-with-the-improved-rank).
Then
$$
 \operatorname{ord}_a C\ge
 \max\left(0,g_a-t,\left\lceil\frac{g_a+\lambda-t}{2}\right\rceil\right).
                                                                    \tag{1}
$$
This holds at missed sites too.

## Height of a compressed pivot

Use the compression notation $x=L+i$, $d=j+a'+r$,
$z=j+2a'+3r$, $\ell=L-d$ and $g=(a'+r+M-W)_+$.
Here $a'$ denotes an exponent. The compressed weight is
$h=x+z-\ell$. For $U=W-2r-a'-g$ the two right endpoint inequalities
$x\le U-d$ and $2x\le 3U-M-r-2a'-3j$ give
$$
 h+\ell+g\le W,\qquad 2h+d+2\ell+3g\le3W-M.
$$
The left endpoint gives $3\ell+z-r\ge M-c$ and $4\ell+z\ge M$.
Use $a'+r\le W-M+g$ and $r\le W-M$ to deduce
$$
 d+3\ell+g\ge2M-W-c,\qquad d+4\ell+g\ge3M-2W .
$$
Substituting in the preceding inequalities gives the two bounds
$$
             3(h+g)\le5W-3M+c,\qquad 4(h+g)\le7W-4M.
$$
In particular $h\le2W-M-\lambda$ by integrality.

## Why a high coefficient forces a pivot

Translate $a,y_a$ to zero and put $e=\operatorname{ord}_a C$.
The selected coefficient is unchanged by translating the ordinate,
since higher total degrees at weight $W$ are absent. Its leading term
lies in the nonempty block of degree $t$ and index $y=W-e$.
Different blocks have disjoint output monomials. If contact exceeded
$t+e$, the cutoff $m=t+e+1$ would give $M=m+y-t=W+1$.
Projection onto all the coefficients in the second Taylor basis is
injective on this block, a contradiction.

If $e\ge\lambda$ this proves (1). Otherwise set
$m=t-\lambda+2e+1$, so $M=W+e-\lambda+1$. Now $1\le M,y\le W$.
Every compressed pivot has weight at most $W-e-1=y-1$. Hence the
evaluation rank is the whole band population
$C_c(t,W+1)-C_c(t,M)$. Adding the signed term
$C_c(t,M)-C_c(t,y)$ gives the full column count of the block.
It cannot vanish to order $m$. This proves
$g_a\le t-\lambda+2e$ and finishes (1).

## A consequence for half rate

Let $D=k-1$ and $\Delta=\Delta_*(G)$, so
$\deg C\le\Delta-tD+W$. At any $A$ sites with $A\le2D$, (1) gives
$$
 s=\sum g_a\le(t-\lambda)A+2(\Delta-tD+W)
       \le2\Delta-2\lambda D+2W.
$$
Thus either $s\le\Delta$ for every such set, or
$\Delta>2(\lambda D-W)$. For the first case use the quotient chain
with zero contact allowance and hence zero width loss. In the
second case the strict degree bound applies to the same product
throughout the chain.

For example at $W=8,c=1$ we have $\lambda=3$. This gives a degree
bound even for degree-three products without having to count
exceptional trajectories or interpolate any new polynomials.
It does not by itself handle the degree-eleven case at weight seven.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/TaylorTopCoefficient.lean)
checks the two height inequalities, inclusion of every compressed pivot
in the strict prefix for this $M$, and the last degree alternative from
the sum and degree bounds. The compression, block decomposition and
root count are used in the written argument.
