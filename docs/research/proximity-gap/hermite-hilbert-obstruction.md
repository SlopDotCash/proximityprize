# What the full Hermite rank sequence misses

At half rate, **all six supports** of the [Hermite schedule](hermite-half.md)
admit the same set of more than $\lfloor p/2^{128}\rfloor$ polynomial
trajectories passing the raw rank inequalities at $A=723170000$.
The set spans the full message space affinely. Yet no centre can
give even two hits to every member. This separates information about
the ranks from information about the actual hits. It gives no new
first-failure integer.

## The inequality for the whole flag

Use the [Hermite minor argument](hermite-trajectory-rank.md#the-matrix-and-the-local-ranks)
with order four, a nonempty list, $D<A\le n$, $A$ marked hits per
message and a monomial down-set spanning $V$ over $K=F(X)$.
Let $Z=\dim V$, and let $P,U$ be the sums of total degree and
derivative weight over its monomials. Use the free local rank $R(m)$,
including arbitrary coefficient powers modulo the site parameter
to order $m$. Put
$$
 C_0=DP-U+nR(m),\qquad S=mAZ-C_0,\qquad \gamma=A-D+4 .
$$
For $j\ge0$ let $I_j\subseteq V$ consist of the polynomials of
multiplicity at least $j+1$ at every listed jet over $K$. Write
$b_j=\dim I_j$ and $r_j=Z-b_j$, with $I_{-1}=V$ and $r_{-1}=0$.
Assume characteristic zero or larger than four, the maximum
total degree and the derivative depth under consideration.

Greedy row selection by increasing derivative length keeps exactly
$r_j-r_{j-1}$ rows of length $j$. Through depth $J$ the length sum is
$$
 H_J=\sum_{j=0}^J j(r_j-r_{j-1})=Jr_J-\sum_{j<J}r_j .
$$
Combining [the minor degree and local order bounds](hermite-trajectory-rank.md#local-orders-of-every-maximal-minor)
before bounding the average length gives $mAr_J\le C_0+\gamma H_J$.
Equivalently,
$$
 S\le (mA-J\gamma)b_J+\gamma\sum_{j<J}b_j. \tag{1}
$$
This holds in particular for $J\gamma\le mA$. At full column rank
it gives
$$
 S\le\gamma H,\qquad H=\sum_{j\ge0} b_j. \tag{2}
$$
Indeed the nullities thereafter vanish. The largest total degree
suffices for full rank since Taylor expansion at even one point
detects every polynomial. We study (1) and (2) with the enlarged free
rank, discarding the site-specific marked images. The numerical test
alone makes sense even on trajectories with no common hit data.

## A quadratic with many polynomial solutions

Take $n=2^{30}$, $k=2^{29}$, $D=k-1$ and the BLS12-381 scalar prime
$p$. With independent parameters consider
$$
 f(X)=a+bX+u(X-z)^D,\qquad
 G=Y_2Y_4-\lambda Y_3^2,\qquad
 \lambda=\binom D2\binom D4\big/\binom D3^2 .
$$
The Hasse jets $Y_i=f^{[i]}(X)$ satisfy $G=0$. Over $K$ this is
their entire equation ideal's generator. Indeed $G$ is primitive
linear in $Y_4$ and irreducible. On $Y_2Y_3\ne0$ the ratio
$Y_3/Y_2=\binom D3/(\binom D2(X-z))$ recovers $z$, then $Y_2$
recovers $u$, and $Y_1,Y_0$ recover $b,a$. This provides a rational
inverse on a dense open subset. In particular there is no relation
on the first four slots alone.

Let $B=\lfloor p/2^{128}\rfloor$, $v_*=6897440$, $R_*=v_*+1$
and $L=Dv_*+1$. For the $B+1$ distinct nonzero field elements
$\xi=1,\ldots,B+1$ set
$$
 z=\xi,\qquad u=\xi^L,\qquad a=\xi^{LR_*},\qquad b=\xi^{LR_*^2}.
$$
A jet polynomial of total degree at most $v_*$ becomes a polynomial
in the four independent parameters of degree below $L$ in $z$ and
below $R_*$ in each of $u,a,b$. The specialization sends distinct
monomials to distinct powers by mixed-radix expansion, all of degree
below
$$
 LR_*^3=1215127326118798834096596935813725761
 <B=154095187621958656428822154526901524485 .
$$
Thus if the polynomial vanishes on the finite set of jets it vanishes
identically in the parameters by the univariate root bound. It is
therefore divisible by $G$.

The message coefficients in degrees $D,D-1,\ldots,2$ are nonzero
scalar multiples of $\xi^L,\ldots,\xi^{L+D-2}$ since $p>D$.
The degree-zero and degree-one coefficients introduce distinct
additional powers $LR_*$ and $LR_*^2$ above $L+D$. Together with
the constant function 1, all coefficient functions are linearly
independent on the chosen parameters by the same root bound. Hence
these messages span the full affine space. Any at most $k-2$ of
their projections onto degrees $2,\ldots,D$ are linearly independent
by the Vandermonde determinant after removing the nonzero factors
$\xi^L$. This proves distinctness and shows that an affine flat of
dimension $r\le k-4$ contains at most $r+1$ messages.

**No centre supplies the hits.** At a fixed site $x$ and received
value $y$ the equation is
$$
 \xi^{LR_*}+x\xi^{LR_*^2}+\xi^L(x-\xi)^D-y=0 .
$$
The coefficient at exponent $LR_*$ is 1 even for $x=0$. There are
at most $LR_*^2$ roots per site. Across all $n$ sites there are at
most $nLR_*^2<2(B+1)$ incidences, independently of the grid and
the received word. Also, at the origin of the local parameter the
free chart sends $G$ to $U_1U_3-\lambda U_2^2\ne0$ at every site.
This is precisely the type of contact information left out of (2).

## Exact deficiencies and weights

For each support write $Z(v,W,c,C)$ for the number of monomials
of total degree $t\le v$, derivative weight at most $W$, last
degree at most $c$, and grade $3t+2x\le C$ with $x$ the degree in
positive slots. Use zero for a negative cap. The maxima for $G$ are
$(2,6,1,10)$ respectively. Each maximum adds under multiplication
by taking highest weighted parts over a domain.

Every selected point has $Y_2\ne0$, so $G$ has multiplicity one
there. Dividing a polynomial vanishing on all the jets by $G$
decreases its multiplicity at each by exactly one and keeps its
degree within the range of the finite root argument. Induction
shows that $I_j$ consists exactly of the supported multiples of
$G^{j+1}$. Consequently
$$
 b_j=Z(v-2(j+1),W-6(j+1),c-(j+1),C-10(j+1)).
$$
Multiplication by the power is injective, and the four additive
degrees justify all the quotient caps in both directions.

In fact the [weighted greedy argument](hermite-trajectory-rank.md#retain-the-derivative-weights-in-the-minor)
charges exactly $\gamma H_J$ on this example. On $I_{j-1}$ the pure
order-$j$ partial in $Y_4$ evaluates $G^j Q$ as $j!Y_2^j Q$ at
each jet. The joint kernel there is exactly $I_j$. These rows come
first at length $j$ by decreasing weight, so they account for the
entire rank increment. Each has weight $4j$.

All increments have $j\le\lfloor W/6\rfloor<m$ in the six profiles.
Thus each contributes positively to $mAr_J-\gamma H_J$ for $A>D$
since $D>4$. The full sequence is the strongest depth for this
comparison. Even replacing $\gamma$ by $A-D$, an optimistic lower
cost per derivative, does not reject the example at $723170000$.
For cost $A-D+i$ the first integer giving strict rejection is
$$
 1+\left\lfloor\frac{C_0-(D-i)H}{mZ-H}\right\rfloor .
$$
Here $mZ-H>0$. The columns below use the supports and reference
orders of [the six half-rate profiles](hermite-half.md#increasing-primary-multiplicity).
The tests use each support separately with uniform order, without
the deletion or contact-dependent comparisons of that schedule.

| Support | $m$ | First rejection at $i=0$ | First rejection at $i=4$ |
|---|---:|---:|---:|
| Primary | 2480 | 725,400,278 | 725,400,279 |
| Light | 2200 | 725,332,647 | 725,332,647 |
| Low contact | 1100 | 725,524,806 | 725,524,806 |
| Middle | 256000 | 725,156,558 | 725,156,558 |
| Adaptive | 384000 | 725,170,230 | 725,170,230 |
| Linear | 5120000 | 725,178,789 | 725,178,789 |

On Primary one gets $r_0=640161521829$, $r_{39}=21308449435752$,
$r_{40}=21737310265897$, $H=3156320494289292$ and
$S=313956034383211693869739$ at $A=723170000$.

## Cardinality alone and the Johnson range

There is a simpler obstruction for $D<A\le\sqrt{nD}$ at these
half-rate parameters. Take $B+1$ distinct constant messages. For a
fixed positive-slot exponent tuple of length $x$ and weight $w$,
write $0\le b<l$ for its allowed powers of $Y_0$. At the constant
jets, a nonzero evaluation after differentiation needs the exact
positive-slot tuple of partials. At length $x$ these rows already
give rank $l$ by univariate interpolation, since $l\le v+1<B+1$.
Their derivative weight $w$ cancels the column weight in the
full-rank minor. Here $x\le W<m$, so again every rank increment
improves the weighted test.

The enlarged free rank is at least $\sum(m-b-x)_+$ over all
monomials. After translating the received value away, the chart of
each monomial has its own monomial in the free variables times the
site parameter to degree $b+x$. All other terms have strictly lower
derivative weight. Taking shifts by powers zero through $m-b-x-1$
therefore gives independent images whenever $m>b+x$.

With $y=m-x>0$, the full weighted inequality follows tuple by tuple
from
$$
 \sum_{b=0}^{l-1}(Ay-Db)\le n\sum_{b=0}^{l-1}(y-b)_+ .
$$
Indeed the left side is the row contribution $mA-(A-D)x-w$
less the discounted column cost $D(b+x)-w$, summed over $b$.
For $l\le y$ use $2A\le n+D$. For $l\ge y$ the left side is at most
$(Ay+D/2)^2/(2D)$ by maximizing the quadratic over real $l$.
This is at most $ny(y+1)/2$ since $A^2\le nD$, $y\ge1$ and
$A+D/4\le n$ in this range. Thus even keeping the derivative
weights does not force rejection from cardinality alone.

## Reproduction

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/hermite_hilbert_obstruction.py)
with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/hermite_hilbert_obstruction.py

It checks the encoding and hit bounds, recomputes the support
moments and [triangular ranks](triangular-contact.md), and counts
$H$ by adjoining the positive exponent of $G$ to the five quotient
exponents in one lattice count. It checks both sides of every
integer crossing. The algebraic statements are written proofs.
