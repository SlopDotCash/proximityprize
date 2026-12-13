# When the derivatives stop growing

There is a useful difference between a relation that holds at one
physical coordinate and a relation that holds independently of that
coordinate. Suppose a linear combination of the error locators
cancels, both with and without challenge weights. The same combination
weighted by the messages cancels too if the degrees are small enough.
All three identities use the **same** indeterminate. What happens if
the last one persists when we evaluate the messages somewhere else?

That extra freedom would make every message an eigenvalue. To see why
this matters, replace its value by a linear combination of all its
values, with an independent variable at each site. The characteristic
polynomial would still vanish. But now differentiating it in one of
the variables tests agreement at that very site. The number of
challenges would have to be small. The argument works even for a
family of matrices with no simple eigenvalues. With the eigenvectors
themselves in hand, multiplying discrepancies gives a shorter and
stronger proof. The determinant argument also handles a general monic
equation where there need be no matrices.

This observation gives a shared upper bound on the deficiencies of
all the derivative checks. It does not require the geometry of
[surfaces](mca-surface-sections.md). It uses the freedom to test
independent linear combinations, which is unavailable when all one
has is a polynomial equation for $f_i(X)$.

## 1. A count for simultaneous eigenvalues

Let the characteristic be zero or greater than $r$. Take a grid $G$
of $n$ distinct elements, messages $f_i$ of degree at most $d$ for
distinct challenges $t_i$, and a common received pair $(u,v)$.
Assume genuine badness on masks $S_i$ of size at least $A>d$.
That is, $f_i(x)=u(x)+t_i v(x)$ on the mask, but the two received
rows do not both interpolate there in degree at most $d$.

Suppose there are nonzero vectors $l_i$ of length $r$ and matrices
$A_x,B_x$ of size $r$ with
$$
                   (A_x+t_iB_x)l_i=f_i(x)l_i
                          \qquad(x\in G,\ \text{every }i).       \tag{1}
$$
The matrices at different sites need not commute. Then the number
$M$ of labels satisfies
$$
               \boxed{M\le nr+\left(1+\frac n{A-d}\right)r^2.}    \tag{2}
$$

Introduce independent indeterminates $V_x$ and work in the field
$K(V)$ of rational functions in them over the original field $K$.
The determinant
$$
        \det\!\left(ZI-\sum_x V_x(A_x+TB_x)\right)
$$
is monic of degree $r$ in $Z$ and has total degree $r$ in $(T,Z)$.
It vanishes at each distinct point
$(t_i,\lambda_i)$ with $\lambda_i=\sum_x V_x f_i(x)$.
Assign each point to one irreducible factor $P$ over $K(V)$,
ignoring multiplicities. The sum of the total degrees $b$ of
these factors is at most $r$. Each has positive $Z$-degree since
the determinant is monic.

The derivative $P_Z$ is nonzero of lower degree. At most $b(b-1)$
assigned points have $P_Z=0$, by the plane Bézout bound. Discard
these points. For any remaining point, formal differentiation gives
$$
    (\partial_{V_x}P)(t_i,\lambda_i)
                 + f_i(x)P_Z(t_i,\lambda_i)=0.
$$
Consequently a hit at $x$ is equivalent to vanishing there of
$$
                  D_xP=\partial_{V_x}P+(u(x)+Tv(x))P_Z .
$$
The total degree is at most $b$. If $P$ divides $D_xP$, every
remaining point on this factor hits $x$. Call these identity sites.
At any other site there are at most $b^2$ such points by Bézout.
For both uses of Bézout, coprimality over the rational function
field suffices, since it persists under field extension by the
univariate Euclidean algorithm after passing to a rational function
field in the other coordinate and checking contents.

For at most $d$ identity sites every assigned, undiscarded label uses
at least $A-d$ nonidentity incidences, giving at most $nb^2/(A-d)$
labels. For more than $d$ identity sites the messages on this factor
have the form $F+t_i H$ with $\deg F,\deg H\le d$. Interpolate
$u,v$ on any $d+1$ identity sites. Every genuine label must use a
site where $(u,v)\ne(F,H)$, and each such site can serve only one
label. This gives at most $n$ labels per factor. Summing proves (2).
In fact the same argument applies to any equation in $(T,\lambda)$
of total degree $r$ over $K(V)$ monic in $\lambda$.

### Separation by the missing sites

Under (1) itself, in **any** characteristic, let $S_i$ now include
every hit. Enlarging a mask preserves genuine badness. Then
$$
                         M\le r(n-A+1).                        \tag{2a}
$$
In fact $n-A$ can be replaced by any $e_0$ such that for each $i$
there is a set of at most $e_0$ misses of $i$ meeting every other
mask. All the misses suffice. If $S_j\subseteq S_i$, subtraction
of two distinct folds on $S_j$ would give joint interpolation there.

Put $R_x(i)=f_i(x)-u(x)-t_iv(x)$. Whenever
$\sum a_i l_i=\sum t_i a_i l_i=0$, equation (1) gives
$\sum R_x(i)a_i l_i=0$. Consequently, starting with
$\sum t_i^j a_i l_i=0$ for $0\le j\le e_0$, we can multiply
the coefficients by one $R_x$ at a time, losing just the highest
power at each step. Use the separating set for $i$. At the end
only the $i$-term survives, with a nonzero multiplier. This proves
independence of the $l_i\otimes(1,t_i,\ldots,t_i^{e_0})$ and (2a).
The [product proof in Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaMissProducts.lean)
starts at the one-step implication and proves separation.

## 2. A filtration of locator relations

Now take the BLS scalar field, $n=2^{30}=2k$, $d=k-1$,
$A=553650580$, $J=A-k=16779668$, $e=n-A=520091244$,
$M=\lfloor p/2^{128}\rfloor+1$. Assume a family exists and take
a [maximum of total hits](mca-moving-labels.md). Retain the notation
$Y,y,a_i,L_i$ from the [two shifts](mca-shift-rank.md).
In particular $a_i=|S_i|$, $L_i=Z_{G\setminus S_i}$, $\dim Y=n+y$
and $Y$ consists of all compatible pairs. Let $h$ be the dimension
over $K(X)$ of the span of all their polynomial message tuples modulo
the two affine tuples $\mathbf1,t$. We have $h\ge1$, since otherwise
the original messages would lie on one affine line and $M\le n$.

For $1\le s\le J$ consider all relations
$$
             \sum_i P_i L_i=\sum_i t_i P_i L_i=0,\qquad
                      \deg P_i<a_i-A+s .                       \tag{3}
$$
Write $H_s$ for the space of tuples $q$ over $K(X)$ satisfying
$\sum_i P_iL_i q_i=0$ for all those relations, modulo $\mathbf1,t$.
These form a decreasing sequence. All compatible messages lie in
$H_J$. Indeed the weighted sum for such a tuple vanishes at all $n$
grid sites by (3), while its degree is at most $n-2$.

There is an exact dimension budget even for unequal mask sizes.
Write $r_s$ for the rank over $K$ of the map from the tuples of
polynomials in (3) to the pair of sums there. Use the same definition
at $s=0$, allowing only the zero polynomial for $a_i=A$.
At level $J$ these are exactly the pair checks, so $r_J=n-y$.
Replace the indeterminate of (3) by $W$ and extend coefficients
to $K(X)$. On the relation space, evaluation of all $P_i$ at
$W=X$ has kernel exactly $W-X$ times the preceding relation space.
Division preserves both identities and lowers all the degree caps
by one. Thus the rational rank of the evaluated relations is
$M-r_s+r_{s-1}$ by rank-nullity at consecutive levels. Multiplying
their coordinates by $L_i(X)$ is invertible. Taking the orthogonal
complement and then removing the two affine directions gives
$$
    h\le b_s:=\dim H_s=r_s-r_{s-1}-2,\qquad
                     \sum_{s=1}^J b_s=2e-y-r_0 .              \tag{4}
$$

## 3. Why growth cannot stop

Let $D_j$ be the rational span modulo affine tuples of all compatible
messages and all their Hasse derivatives through order $j$. If
$D_j\subseteq H_s$ for even one $s\ge1$, then
$$
                            \dim D_j\ge h+j .                  \tag{5}
$$
Indeed, a failure of strict growth would make a preceding space
stable under ordinary differentiation by the product rule.
The characteristic exceeds $d$, so this space contains all the
derivatives of the original genuine message tuple. Taylor expansion
then gives, for every relation (3),
$$
                    \sum_i P_i(X)L_i(X) f_i(W)=0
$$
in independent variables $X,W$. In particular take constant
coefficients $P_i$ and set $W=x$ for each site. The rule
$$
                (L_i,t_iL_i)\longmapsto f_i(x)L_i
$$
is now well-defined and linear on the constant span of these pairs.
Extend it to the direct sum of two copies of $K[X]_{\le e}$.
The two blocks of this linear map give precisely (1) with $l_i=L_i$
and $r=e+1\le k$. But $n/(A-d)<64$ and
$nk+65k^2<M$. Alternatively (2a) gives $M\le(e+1)^2$, also
impossible. This proves (5).

## 4. One choice at all orders

Choose a generic compatible pair and write $f$ for its tuple.
For a single generic parameter $z$ use
$$
 g_j=\sum_{l=0}^j \binom{d-l}{j-l}
                 z^{j-l}(1-zX)^l f^{[l]}(X) .                  \tag{6}
$$
This is the coefficient of $U^j$ in the homogenized message
$F(X+U,1+zU)$, where $F(X,Y)=Y^d f(X/Y)$. In particular it has
degree at most $d-j$ even though the expanded formula obscures
this. It is a directional Hasse derivative on binary forms. Each
map to degree $d-j$ forms is onto by changing coordinates and
using $p>d$.

Let $c_j$ be the obstruction codimension of Section 1 of the
[two shifts](mca-shift-rank.md) for $g_j$, and put
$\delta_j=(J-c_j)_+$. Then
$$
    \boxed{\sum_{j=1}^d\delta_j\le 2e-y-r_0-hJ,\qquad
               (h+j)\delta_j\le 2e-y-r_0\quad(1\le j\le d).}       \tag{7}
$$
All generic statements may first be understood over the field of
rational functions in the parameters.

For a level-$s$ relation (3), a nonzero $\sum P_i L_i g_{ji}$
would give $J-s+1$ independent elements of the obstruction space
by multiplication by $1,\ldots,X^{J-s}$. Indeed these are the
third coordinates of checks with the first two coordinates zero,
and their degrees are below $n$. Thus $s\le\delta_j$ forces
$g_j\in H_s$. In (6) the coefficients of the derivatives are
independent over $K(X)$ as polynomials in $z$, by their distinct
lowest powers. Genericity in the compatible pair then gives
$D_j\subseteq H_s$. This use of genericity is a polynomial identity
argument on membership, not an assertion about the rank of one
specialized tuple.

By (4) and (5), $s\le\delta_j$ costs at least $h+j$ dimensions
at level $s$. This proves the individual bound. At a given level
the number of positive orders reaching it is at most $b_s-h$,
by taking the largest such order. Summing proves the first bound.

The two shifts change $g_j$ only by an affine tuple of polynomials,
leaving $c_j$ unchanged. Their generic rank formula applies at all
orders simultaneously by surjectivity above. All these choices can
be made over the BLS field. For each order take one maximal nonzero
minor for the augmented checks and one for the shifted checks.
Each has size at most $3n$ and entries of total degree at most
$d+1$ in all the parameters. For each label retain one nonzero
jointness obstruction and one nonzero affine evaluation difference
per miss. These linear tests are nonzero at the original pair.
The product has degree at most $6kn(d+1)+M(n+1)<p$, hence admits
a nonvanishing choice. This preserves exactly the original full masks.

For example $y\le2636$ guarantees full shifted check span through
degree $n-j-2$ at every order $j\ge61$. Indeed $h\ge1$ and
$62(J-c_{61})_+\le2e-y$ imply $y\le c_{61}+62$, and the same
comparison only improves at larger orders. Without the choice of
direction, the argument for the individual bound still works with
$\max_{1\le l\le j} c_l$ for the ordinary derivatives of a generic
compatible pair, since one can then test the entire prefix directly.

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/McaDerivativeBudget.lean)
proves the shared and individual counts from the level inequalities,
the pencil incidence estimate given the separate counts, and the BLS
comparisons. The polynomial arguments and the application of Bézout
are written. This proof rules out premature stabilization inside a
space $H_s$. It leaves open families which leave these spaces quickly.
In particular it does not rule out the rigid $y=1$ case.
