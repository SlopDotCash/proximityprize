# A single factor linear in the fourth derivative

This intermediate reduction motivated the
[quotient chain and pole argument](telescoping-quotient.md), which
bounds the remaining solutions at the four counts here and beyond.

Keep the grids, fields, positive widths, budgets and four error counts
of the [contact calculation](contact-relations.md). At these counts an
over-budget list forces **one** irreducible fourth-order factor carrying
more than $10^{36}$ regular solutions in the list. Over the coefficient
field $K=F(X)$ after packing, it has the form
$$
           G=S(Y_0,Y_1,Y_2,Y_3)Y_4-P(Y_0,Y_1,Y_2,Y_3).
$$
Moreover $S$ depends on $Y_0$, and the same factor satisfies both site
bounds of the contact calculation. This is a necessary condition. The
remaining rational equation may still have many polynomial solutions.

The idea is to seek an auxiliary interpolant with just **two** allowed
powers of $Y_4$. A third-order equation would exclude every exceptional
factor by coprimality. Two powers allow a common factor, but only one,
and force its last degree to be one. Directly adding the two third-order
rank estimates misses the interaction between the two powers. We keep
the joint Taylor truncation and separate only the low coefficients of
the projected kernel.

## Support and origin matrix

Use $m,W,v,c,B$ from the third-order profile of the
[two-order proof](cross-order-lists.md). Put $a=A-1$, where $A$ is its
agreement requirement, and $D=k-1$. Use all monomials
$$
 X^xY_0^{t-i-j-r-h}Y_1^iY_2^jY_3^rY_4^h
$$
with nonnegative exponents satisfying
$$
\begin{aligned}
 t&\le v,\qquad h\le p_0,\qquad x+Dt<ma,\\
 w=i+2j+3r+4h&\le W,\quad r+h\le c,\quad 2i+5j+8r+11h\le B .
\end{aligned}
$$
We use $p_0=1$. The argument works for $0\le p_0<m$ with
$W\ge4p_0,c\ge p_0,B\ge11p_0$. The characteristic exceeds $2W+v+1$.
Translation in $X,Y_0$ preserves the support.

At the origin take $X=T$, $Y_0=TZ_0$ and $Y_i=Z_{i-1}+TZ_i$ for
$1\le i\le4$. Put $U_i=T^iY_i$ and
$V_j=\sum_{i=0}^j(-1)^i U_i$. Then $V_j=(-1)^j T^{j+1}Z_j$.
Both triangular basis changes preserve all the jet bounds, since
each variable is replaced by variables of the same or smaller index.
Group by $(t,y)$ with $y=w-x$, and enlarge each block by dropping
the upper bound on $x$. In formal degree $t$ let $f$ select the
$U$ coefficients of weight below $y$, and $g$ the $V$ coefficients
of weight below $M=m+y-t$. The enlarged block corresponds to $\ker f$
with a common Laurent factor $T^{-y}$. The surviving coefficients
modulo $T^m$ are exactly those selected by $g$ because distinct $V$
monomials have distinct $Z$ monomials. These inputs have no negative
powers. As in the [Taylor rank identity](taylor-hilbert-lists.md#converting-the-matrix),
the rank is
$$
                  \operatorname{rank}g-\operatorname{rank}f+
                             \dim f(\ker g).                     \tag{1}
$$

## Separating only the projected kernel

For $0\le h\le\min(t,p_0)$ put
$$
 t_h=t-h,\quad W_h=W-4h,\quad c_h=c-h,\quad B_h=B-11h,\quad
 y_h=y-4h,\quad M_h=M-4h.
$$
Use the [tilted counts](hilbert-slices.md#an-additional-inequality-on-the-derivative-exponents)
on these order-three parameters. Define
$$
 b=\min(W+1,\lfloor(B+t)/3\rfloor+1),\qquad b_h=b-4h.
$$
Indeed $b_h=\min(W_h+1,\lfloor(B_h+t_h)/3\rfloor+1)$.
For $j\le b_h$, let $C_h(j)$ be the count below weight $j$ at
$t_h,c_h$ without tilt, and $C'_h(j)=C_h(j)-D_h(j)$ the tilted count.
All three functions are zero for $j\le0$. Write $A_h=C'_h(b_h)$.

In the $U_4^h$ coordinate of $\ker g$, a term with $V_4^d$ contributes
only when $d\ge h$. Since $V_4=V_3+U_4$, its remaining factor contains
$V_3^{d-h}$ in place of those $V_4$ copies. Its lower-variable support
obeys $t_h,W_h,c_h,B_h$. Its weight in those variables is at least
$$
 M-4h-(d-h)\ \ge\ M_h-(p_0-h)
          =(m-p_0)+y_h-t_h=:\widetilde M_h .
$$
Thus, after the projection, every slice of $f(\ker g)$ lies inside the
corresponding low projection of a third-order high-weight space at
threshold $\widetilde M_h$. Bounding these dimensions separately gives
an upper bound even if the coordinates are dependent.

Only $t-m<y<b$ matter. For $y$ below a common split
$t-m+1\le s\le\min(b,b-m+t)$ we have $M_h<b_h$. In (1) the first two
terms contribute $C'_h(M_h)-C'_h(y_h)$ in slice $h$.

* If $M_h\le0$, the projection contributes at most $C'_h(y_h)$, for
  a combined upper bound of zero.
* Otherwise, enlarge the projected space by dropping the tilt, retaining
  $c_h,b_h-1$. For $y_h,\widetilde M_h\ge1$, the
  [three disjoint savings](hilbert-slices.md#three-disjoint-savings)
  on parameters $(t_h,m-p_0,b_h-1,c_h,y_h)$ bound the projected rank
  by $C_h(y_h)-e_h(y_h)$, where $e_h$ is their sum. Take $e_h=0$ when
  either argument is nonpositive. The combined bound in this case is
  $C'_h(M_h)+D_h(y_h)-e_h(y_h)$.

From $s$ onward simply use the column bound
$\sum_h(A_h-C'_h(y_h))$. A layer with $t\ge m+b-1$ has zero rank.
The verifier chooses $s$ by the old third-order comparison in slice
zero. No optimality or monotonicity of the comparison is needed.

For clarity on the endpoints in the prefix sums, put $s_h=s-4h$.
In a row interval the $C'_h(M_h)$ sum runs over $1\le M_h<m+s_h-t$.
The savings start at $y_h=\max(1,t_h-(m-p_0)+1)$ and end before $s_h$.
The $D_h(y_h)$ terms in both intervals together run from
$\max(0,\min(s_h,\max(1,t-m+1)))$ through $b_h-1$.
These formulas include empty intervals and negative shifts.

## Consequences for the list

The [integer verifier](../../../scripts/probes/fourth_order_lists/replacement_powers.py)
computes the source dimension $\sum_{t,h}(ma-Dt)A_h$ and subtracts
$n$ times the upper rank bound summed over $t$. It also checks the
source counts and compares each layer bound with direct elimination
of 775 small origin blocks over $\mathbf F_{65537}$.

| Rate | Errors | Two-slice surplus |
|---|---:|---:|
| 1/2 | 348,314,200 | 356078516370962082805578896 |
| 1/4 | 595,175,584 | 9611293756325597778512924195 |
| 1/8 | 757,723,818 | 15357790467924917140510983036 |
| 1/16 | 863,968,927 | 17027166919378371261161893771 |

The positive surplus supplies a nonzero equation $Q$ on every listed
word by contact order $m$ and the strict degree cutoff $ma$.
Its weighted jet degree at weights $10+ib_4$ is at most $10v+b_4W$,
the same allowance as for the third-order equation.

For each exceptional factor not dividing every such $Q$, take an
auxiliary equation it does not divide. For each factor violating either
site bound of the contact calculation use its third-order auxiliary
equation. Charge all these factors together by the
[last proper intersection](cross-order-lists.md#the-last-proper-intersection)
at agreement $a$. Its proof uses only coprimality, the weighted degree
allowance and vanishing on the assigned solutions. The verifier checks
the remaining budget exceeds $10^{36}$. Thus some factor survives.
Every surviving irreducible factor involves $Y_4$ and divides any
fixed nonzero $Q$ over $K$. The latter has last degree at most one.
Consequently there is just one such factor up to associates and its
last degree is one.

If its total jet degree were one, the
[affine solution bound](polynomial-flow-lists.md#counting-trajectories-with-a-polynomial-chart)
would give at most $\prod_{i=1}^4(n-k+i)/(a-k+i)<10^{36}$ solutions.
Otherwise the [factor replacement](polynomial-flow-lists.md#replacing-a-factor)
applies with last degree one whenever $S$ is independent of $Y_0$.
Its proof uses the unchanged full fourth-order kernel. This establishes
the asserted dependence and finishes the reduction. The rank proof and
its application here are written arguments, with separate arithmetic
checks rather than a Lean verification of the reduction.
