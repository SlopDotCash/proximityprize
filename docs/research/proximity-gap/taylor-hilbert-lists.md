# The exact local Taylor rank as a weighted evaluation problem

For order three, the homogeneous interpolation blocks have a second,
smaller description. Their rank is a difference of two elementary counts
plus the dimension of a space of polynomial functions on a band of integer
points. This gives additional dependencies beyond the two
[triangular estimates](adapted-taylor-lists.md). The proof uses no generic-rank
assumption. It works uniformly for all the relevant prime fields.

At length $n=2^{30}$ the following numbers are safe error counts for lists,
on any injective grid and at every positive width. Use the budget
$\lfloor p/2^{128}\rfloor$ at prime $p$. Gains are over the
[earlier capped profiles](fourth-order-list-bounds.md).

| Rate | $p\ge P_{\rm BLS}$ | Gain | $p\ge2^{255}$ | Gain |
|---|---:|---:|---:|---:|
| 1/2 | 344,944,763 | 620,127 | 344,990,834 | 607,593 |
| 1/4 | 591,337,036 | 810,179 | 591,359,461 | 751,933 |
| 1/8 | 754,174,648 | 825,531 | 754,244,354 | 830,340 |
| 1/16 | 860,934,259 | 978,890 | 861,099,832 | 1,089,105 |

The [integer verifier](../../../scripts/probes/fourth_order_lists/taylor_hilbert.py)
reproduces the ranks and tests the formula by direct elimination at small
parameters. The resulting safety bounds are written proofs.

## Converting the matrix

Keep $t,y,w,m,W,c,U,V$ from the [Taylor block calculation](adapted-taylor-lists.md).
Set $C=\min(c,t,\lfloor W/3\rfloor)$ and
$M=m+y-t$. We use the improvement only when $1\le M,y\le W$.
Work in characteristic zero or characteristic greater than
$2W+t+1$. Define
$$
 \mathcal S=\{(a,b,d,e)\in\mathbf N^4:
        a+b+d+e=t,\ b+2d+3e\le W,\ e\le C\}.
$$
Let $L(j)$ count these quadruples with $b+2d+3e<j$.
As before we enlarge each block to include every source in $\mathcal S$
with $w\ge y$. The formula below is exact for this enlarged matrix.

The change from $U$ to $V$ is an isomorphism of the spans indexed
by $\mathcal S$. Both directions only lower weight and never increase
the exponent of the last variable. In the formal space let $f$ select
the $U$ coefficients of weight $<y$ and $g$ the $V$ coefficients of
weight $<M$. The enlarged matrix has rank $\dim g(\ker f)$.
Indeed $T^{-y}V^\alpha$ begins at power $t+\mathrm{wt}(\alpha)-y$
of $T$. At that power its leading coefficient, up to sign, is
$Y_1^{\alpha_0}Y_2^{\alpha_1}Y_3^{\alpha_2}E^{\alpha_3}$.
These are independent for equal weights, so the first surviving
weight cannot cancel. Laurent powers are used before truncation.
On $\ker f$ the original column expansion has no negative powers.

Now $\ker f\cap\ker g$ is the kernel of either restricted map, giving
$$
 \dim g(\ker f)=L(M)-L(y)+\dim f(\ker g).                       \tag{1}
$$
The remaining rank concerns just the high $V$ monomials, with weight
between $M$ and $W$ inclusive. Label each by the successive tail sums
$$
 x=\alpha_1+\alpha_2+\alpha_3,\qquad q=\alpha_2+\alpha_3,\qquad z=\alpha_3.
$$
The label set is exactly
$$
 \mathcal P=\{(x,q,z)\in\mathbf N^3: t\ge x\ge q\ge z,\quad
                       z\le C,\quad M\le x+q+z\le W\}.
$$

Dehomogenize at $U_0=1$ and take new formal variables of weights
$1,2,3$, respectively, by
$$
 X=U_1,\qquad Y=U_2/(1-U_1),\qquad Z=U_3/(1-U_1+U_2).
$$
Every denominator has constant term one. This change and its inverse
preserve the filtration by minimum weight. Thus taking all coefficients
of weight below $y$ gives the same rank. Before substitution the extra
coefficients outside $\mathcal S$ are zero, so using all weights below
$y$ is valid. The dehomogenized $V$ monomial is now
$$
                (1-X)^x(1+Y)^q(1-Z)^z.
$$
Consequently $f(\ker g)$ has dimension the rank of the evaluation matrix
on $\mathcal P$ of
$\binom{x}{i}\binom{q}{j}\binom{z}{r}$, for $i+2j+3r<y$.
These are related by an invertible triangular change to the ordinary
monomials $x^i q^j z^r$ of the same weight range. This proves the
claimed exact weighted evaluation formula. It also works at other orders
by using the successive tails and ratios of consecutive remainders.

## Cutting down the monomials

We give a spanning set for this last evaluation problem. It suffices
to keep nonnegative $(i,j,r)$ satisfying all the following inequalities.
$$
\begin{aligned}
 i+2j+3r&<y,& i+j+r&\le t,& r&\le C,\\
 3i+2j+r&\le 3t-M,&2i+j+r&\le 2t+C-M,\\
 r&\le W-M,&j+2r&\le W-M+C.                                  \tag{2}
\end{aligned}
$$
Every omission below is justified by a relation with unique highest
weighted term a nonzero multiple of the omitted monomial. Hence repeated
reduction terminates.

Write $(v)_i$ for the falling factorial. Take
$A=t-x,\ B=x-q,\ D=q-z$. These are nonnegative integers with
$$
 A+B+D\le t,\qquad 3A+2B+D=3t-x-q-z\le3t-M.
$$
Thus $(A)_i(B)_j(D)_r$ vanishes whenever either corresponding
inequality in (2) fails. Its leading term is $\pm x^iq^jz^r$.
Replacing $D$ by $C-z$ gives the inequality $2i+j+r\le2t+C-M$,
using $2A+B+C-z=2t+C-x-q-z$. The bounds on $r$ follow from the
possible values of $z$ and of $S=x+q+z$, both with leading term $z$.

The last mixed inequality requires care. Put $h=W-M$ and $B'=S-z=x+q$.
The functions of $(S,z)$ on $\mathcal P$ restrict from the rectangle
$M\le S\le W,\ 0\le z\le C$. On this rectangle the functions of
ordinary total degree at most $d$ are spanned by
$$
 (B')^{a-b} z^b,\qquad 0\le a\le d,\qquad
        0\le b\le \min(a,h,C,h+C-a).                            \tag{3}
$$
To see this, divide by the monic vanishing polynomials of the two
coordinate intervals. The leading homogeneous quotient is
$F[S,z]/(S^{h+1},z^{C+1})$, since the rectangular monomials are
independent by univariate interpolation in each coordinate.
At degree $a\le h+C$ its dimension is
$u=1+\min(a,h,C,h+C-a)$. The $u$ candidates in (3) all contain
$(S-z)^{a-u+1}$ and are independent before quotienting. A linear
combination vanishing in the homogeneous quotient would have at most
$a+1-u$ allowed nonzero coefficients, all outside the rectangle.
After setting $z=1$ it has a root of multiplicity at least $a+1-u$
at $S=1$. A nonzero polynomial with $s$ terms of degree less than the
characteristic cannot have multiplicity $s$ there. Its derivatives of
orders $0,\ldots,s-1$ give a Vandermonde in the distinct exponents
in the falling factorial basis. Thus these candidates also span in
the quotient. Induction on degree proves (3).

Take $d=j+r$. If $j+2r>h+C$, expand $(B')^j z^r$ using (3).
Every new term has weight $2a+b\le a+h+C<2d+r$, whereas the unique
leading term on the left is $q^jz^r$. This proves the remaining
reduction after multiplying by $x^i$. In particular the lower total
degree corrections in the rectangular quotient cannot spoil the
weighted elimination.

## Using the populations on parallel planes

Let $b_i$ be the number of retained triples in (2) with first coordinate
$i$. Order the $x$ planes in $\mathcal P$ by decreasing population $p_i$,
padding by empty planes as needed, and call their distinct labels $x_i$.
Replace $x^i$ by $\prod_{j<i}(x-x_j)$. This preserves the span because
(2) is closed under decreasing $i$. For any index $s$, the columns with
$i<s$ contribute at most $\sum_{i<s}b_i$ to the rank. Those with $i\ge s$
vanish on the first $s$ planes. Hence
$$
              \dim f(\ker g)\le
                \min_s\left(\sum_{i<s}b_i+\sum_{i\ge s}p_i\right).
$$
One may also just count all columns. The program takes the smaller of
(1) with these bounds and the two earlier triangular bounds in each
block. All large matrix operations in the program concern small integer
point counts. Surplus and list charge use unbounded integers and exact
fractions.

## Certificates

Use the same supports and the same list proof as in
[the previous calculation](adapted-taylor-lists.md#numerical-certificates-and-the-list-bound),
with the following reduced total rank bounds and agreements. In every
case the support surplus is strictly positive and the separant charge
is within the required budget.

| Budget | Rate | $A$ | $m$ | $W$ | $v$ | $c$ | Rank bound | Surplus |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| BLS | 1/2 | 728797061 | 111 | 62 | 149 | 14 | 28575509 | 15580306 |
| BLS | 1/4 | 482404788 | 104 | 82 | 186 | 19 | 47614816 | 253799321 |
| BLS | 1/8 | 319567176 | 101 | 99 | 238 | 23 | 69881927 | 437924831 |
| BLS | 1/16 | 212807565 | 99 | 117 | 309 | 25 | 98733800 | 162325509852502 |
| 255 | 1/2 | 728750990 | 113 | 63 | 152 | 14 | 30902117 | 93624055 |
| 255 | 1/4 | 482382363 | 107 | 84 | 191 | 19 | 53833548 | 16677024122088 |
| 255 | 1/8 | 319497470 | 103 | 101 | 244 | 23 | 76643914 | 82280811 |
| 255 | 1/16 | 212641992 | 99 | 118 | 311 | 27 | 102477328 | 946241336 |

The two largest surpluses occur where the list charge limits the
agreement. Further rank savings alone at those same supports will not
increase the certified radius.

## Verification scope

[TaylorHilbert.lean](../../../ArkLib/Research/ProximityGap/Frontier/TaylorHilbert.lean)
proves the rank identity for the two restricted maps and the eight
numerical tests for the source counts, surpluses and tiered charges using
the fast slice formula. The rank inputs, conversion to the evaluation
problem and bounds on its dimension are verified here by written arguments
and computation. The [weighted solution count](weighted-separant-lists.md)
subsequently improved all eight safety bounds independently.
