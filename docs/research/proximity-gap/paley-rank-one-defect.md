# A growing defect for quadratic rank-one rectangles

Let $p$ be an odd prime and $A,B$ disjoint subsets of the projective line
over $\mathbb F_p$, of sizes $a=m+1,\ b=n+1$ with $3\le m\le n$. Put
$d=(p-1)/2$. Suppose the matrix of determinant powers $([v,u]^d)$,
$u\in A,\ v\in B$, has rank one. Equivalently, after multiplying rows
and columns by signs every entry is one.

**Claim (written proof).** There are absolute constants $\delta>0,p_0$
such that for $p>p_0$,
$$
                mn\le (p-3)/2-\delta\sqrt p.                         \tag{1}
$$
This also applies to nonzero sets of sizes $m,n$ on which every shifted
product $1-uv$ is a nonzero square, by the [projective normalization](paley-rank-one-equality.md).
The proof does not supply numerical constants.

The argument has two parts. Here we show that approaching the old bound
too closely forces a locator to satisfy a linear differential equation
of order at most five. At most four possible local expansions then occur
at its ordinary roots. The [moving-center argument](paley-moving-center.md)
shows that this is impossible. It uses interpolation to **every fixed
order** and a local obstruction in characteristic zero. Only finitely
many orders are used at any one stage in positive characteristic.

This is a research proof with a separate [integer computation](../../../scripts/probes/probe_paley_rank_one_defect.py).
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRankOneDefect.lean)
checks nine scalar lemmas. The differential, specialization and
formal power series arguments are written mathematics. In particular
(1) is not an unrestricted discrepancy estimate. It subtracts a term
of order $\sqrt p$ from a bound of order $p$, and it assumes exact
factorization of all the signs.

## What near equality would imply

Write $s=d-1-mn$. By [the equality classification](paley-rank-one-equality.md)
we may take $s\ge1$ for large primes. If (1) fails, pass to a sequence
with $p\to\infty$ and $s=o(N)$ for $N=\sqrt p$. The [unequal-side bound](paley-rank-one-unequal.md#counting-poles)
gives $n\le2m+2s-3$. Since $mn\sim p/2$, both sizes are comparable to
$N$ and $1\le n/m\le 2+o(1)$. We will sometimes exchange the two sets.
In either orientation all nonconstant fixed linear integer polynomials
in just one of $m,n$ are nonzero modulo $p$ eventually.

Work over $\overline{\mathbb F}_p$. Call a rational function **small**
if its height (total pole order on the projective line) is $O(s+1)$
along this sequence. Fixed rational operations with nonzero denominators,
and any fixed number of differentiations, preserve this bound. A small
nonzero function cannot vanish at a positive proportion of the sites
on either side. This gap between the two degrees is the reason for the
scale $\sqrt p$ in the argument.

In a chart avoiding the sites and residual roots at infinity, let $P,Q$
be the source and target locators. Write $x=P'/P,\ y=Q'/Q$. The
[homogeneous interpolation construction](paley-rank-one-slack.md#choosing-coordinates)
gives forms $RQ^m$ and $SP^n$ with $R,S$ of degree $s$ avoiding $B,A$
respectively. Thus at each root $v$ of $Q$ one has
$$
 [z^j]\frac{R(v+z)}{R(v)}
 \left(\frac{Q(v+z)}{zQ'(v)}\right)^m
   =c_j[z^j]\frac{P(v)}{P(v+z)},\qquad
 c_j=\frac{(3/2)_j}{(m+1)_j}.                                       \tag{2}
$$
There is also the reversed identity at $P=0$. Each fixed $j$ is allowed
eventually since $d+m-1<p$ and $m+j\le d+m-1$. The coefficients $c_j$
are then units. The only use of the original signs after this point
is through these identities.

## Two differential equations

Let $r=R'/R,\ t=S'/S,\ L=m(m+1),\ V=n(n+1)$, and put
$$
\begin{aligned}
 M&=(m-1)(m-2)(4m+3),& G&=4(m+2)(V+3)-45,\\
 Z&=7LV+6(L+V)-27,& D&=G/M,\qquad J=V(4m+4n-5)/M .
\end{aligned}
$$
Use a superscript $\vee$ to exchange $m$ and $n$. At any fixed step
we may exclude a set of $O(s+1)$ exceptional points, starting with
the roots of $RS$ and adding poles of the small coefficients in use.
Call the other points ordinary.

The two orientations of (2) with $j=1$ cancel the simple poles at
ordinary roots of the two locators. Consequently
$$
       LQ''/Q+3xy+VP''/P+2ar y+2bt x=C_2                             \tag{3}
$$
for a small function $C_2$. The possible poles at the excluded points
have bounded order. Cancellation at **all** locator roots would be false.
At $p=29$, $A=\{0,1,2,3\}$, $B=\{6,12,19,24\}$, weights $(1,1,1,-1)$
give rank one. The source interpolant at $1+z$ starts with $27z^2$,
so $R$ has a double zero there. Since $y(1)=-1$, $2ar y$ contributes
residue $13$. This example is included in the computation.

At an ordinary $v\in B$ write
$$
 P(v+z)/P(v)=1+uz+p_2z^2+\cdots,\qquad
 Q(v+z)/Q'(v)=z+q_2z^2+q_3z^3+\cdots .
$$
Here $u=x(v)$. Write $\equiv$ for equality modulo terms affine in $u$
with small coefficients evaluated at $v$. Put $l=2q_2,\ w=2p_2$ and
$q=6q_3$. The first two comparisons and the first derivative of (3)
after multiplication by $PQ$ give
$$
 \begin{aligned}
 l&=-3u/L-2r(v)/m,\\
 q&\equiv 9(7L+6)u^2/(4L^2(m+2))-45w/(4L(m+2)),\\
 Lq+(L+3)ul+(V+3)w&\equiv0 .
 \end{aligned}
$$
Eliminating $q$ gives $Gw\equiv3Mu^2/L$. Thus $ul+Dw\equiv0$,
even if $G=0$.

We claim that
$$
        \frac{P'Q''+DP''Q'+JP'''Q}{PQ}
        =C_0+C_x x+C_y y+C_P P''/P+C_Q Q''/Q                         \tag{4}
$$
with small coefficients. At a root of $Q$ the residue is $ul+Dw$.
At a root of $P$ use the reverse definitions of $u,l,w,q$.
The residue there is $w+Dul+Jq$. Use the last comparison in reverse
to replace $q$. The coefficients of $w,ul$ become
$$
             1-J(L+3)/V=-G^\vee/M,\qquad
             D-J(V+3)/V=-M^\vee/M .
$$
So the reverse version of $ul+Dw\equiv0$ cancels the quadratic part,
without dividing by $G^\vee$. At each kind of root the remaining affine
residue can be removed using the logarithmic derivative and second
derivative quotient of that locator, whose residues are $1,l$ with
nonzero slope in $l$. This constructs $C_x,C_y,C_P,C_Q$.
At the exceptional points the locator ratios have at most simple poles
and the small coefficients introduce only $O(s+1)$ total pole order.
The remainder $C_0$ is therefore small.

## Obtaining a bounded number of possible expansions

First consider $Z\ne0$. At least one orientation has $G\ne0$.
Indeed
$$
 G-G^\vee=4(m-n)(1-mn-2(m+n)).
$$
If $m\ne n$ and both vanish, $2s+5-4(m+n)=0\bmod p$, impossible
by size. If $m=n$, reducing $G$ by $2m^2=-2s-3$ gives
$(14-4s)m-12s-39$. This is odd and $o(p)$ as an integer. The Lean
lemmas `orientations` and `diagonal` verify both calculations.

Choose an orientation with $G\ne0$. Then $p_2,q_3$ are polynomials
in $u$ of degree at most two with small coefficients. The leading
parts of $q_2,p_2,q_3$ in order are
$$
           -3u/(2L),\qquad 3Mu^2/(2LG),\qquad 3Zu^2/(2L^2G).
$$
We explain the exact finite calculation that permits advancing one
or two more steps.

Give $p_i,q_{i+1}$ weight $i$. To calculate the coefficient of the
highest power of $u$, set $u=1$ and retain only the leading coefficients
in the two local series. Call the resulting series $P_*,Q_*$. For
$k=3$ and, if needed, $4$, assign the as yet undetermined coefficient
$[z^k]P_*=w$. Supply $[z^{k+1}]Q_*$ from
$$
 m[z^{k+1}]Q_*=
   c_k[z^k]P_*^{-1}-[z^k]\left(1+\sum_{j=1}^{k-1}
                               ([z^{j+1}]Q_*) z^j\right)^m .         \tag{5}
$$
The other two equations at this weight have affine left sides
$$
 \begin{aligned}
 a_kw+d_k&=[z^{k-1}]\,(LP_*Q_*''+3P_*'Q_*'+VP_*''Q_*),\\
 b_kw+e_k&=[z^{k-2}]\,(P_*'Q_*''+DP_*''Q_*'+JP_*'''Q_*).
 \end{aligned}
$$
They follow from (3) and (4) after multiplication by $PQ$. All terms
involving small coefficient functions on the right of (4), the terms
with $r,t,C_2$ in (3), and the nonconstant terms of the residual ratio
in (2) have lower weight. Thus in the actual equations the unknown
$p_k$ has slopes $a_k,b_k$, and eliminating it gives a polynomial in $u$
whose coefficient at $u^k$ is $\Delta_k=a_ke_k-b_kd_k$. In particular
$$
 a_k=3k+k(k-1)V-k(k+1)Lc_k/m,\qquad
 b_k=k(k-1)(D+(k-2)J).
$$
Define the integral polynomial $\mathcal F$ of bidegree $(4,4)$ by
$$
 \Delta_3=\frac{-27(2mn+3)\mathcal F(m,n)}
                    {L^2(m+2)(m+3)(4m+3)G}.
$$
The computation checks the cancellation in this definition. Since
$2mn+3=-2s$ in the field, if $G\mathcal F\ne0$ in either orientation
we have a cubic constraint on $u$. At least one of its two slopes
is nonzero, so we can also recover $p_3,q_4$.

### When both cubic tests fail

In the chosen orientation $\mathcal F=0$ and $H=0$ for
$H=\mathcal F^\vee$ or $G^\vee$. For a polynomial $f$ put
$$
 \widehat f=(2m)^{\deg_n f} f(m,T/(2m)),\qquad
 R_H(f)=\operatorname{Res}_m(\widehat H,\widehat f).
$$
Write $\operatorname{num}$ for the reduced numerator. In (5) continue
to the fourth step using $[z^3]P_*=-d_3/a_3$, writing $Q_4=[z^4]Q_*$.
The following entries are the primitive gcds of $R_H(\mathcal F)$
and $R_H(\operatorname{num}(Y))$ in $\mathbb Q[T]$. Set
$U=T^{16}(T-1)^2(T+1)^2(T+3)^2(2T-9)^2$ and
$W=T^4(T-1)(T+1)(T+3)^2$.

| $Y$ | $H=\mathcal F^\vee$ | $H=G^\vee$ |
|---|---|---|
| $a_3$ | $T^8(T+1)(T+3)$ | $T^2(T+3)$ |
| $Q_4$ | $U$ | $W(2T-9)$ |
| $\Delta_4$ | $U(2T-1)$ | $W(2T+15)$ |

The [script](../../../scripts/probes/probe_paley_rank_one_defect.py)
computes (5) using the differentiated power series, constructs both
operators by their derivative orders, and verifies the six gcds.
Run `uv run --no-project --with sympy python scripts/probes/probe_paley_rank_one_defect.py`.
After $G\ne0$, the only new denominator test needed is $a_3\ne0$,
so apply the rows in order. For each row a simultaneous zero would
force the gcd to vanish at $T=2mn=-2s-3\bmod p$. Indeed specialization
preserves the necessary resultant vanishing, and a rational Bézout
identity for the gcd can be cleared away from finitely many fixed primes.
None of the displayed linear factors vanishes at a negative odd integer
at most $-5$, and the evaluated factors have size $o(p)$. Thus $a_3$,
$Q_4$ and $\Delta_4$ are all nonzero. This gives a quartic constraint,
recovers $p_4,q_5$, and keeps the leading coefficient of $q_4$ nonzero.

### The linear differential equation

Let $l=3$ or $4$ according to the successful step. At the ordinary
roots of $Q$ the residues of $Q^{(j)}/Q$ for $1\le j\le l$ are
polynomials of degrees $0,\ldots,l-1$ in $u$ with nonzero leading
coefficients. They are $j!q_j$, with $q_1=1$. The recovered residue
of $Q^{(l+1)}/Q$ can be reduced modulo the degree-$l$ constraint.
Subtract a small linear combination of the first $l$ functions to
cancel it. The remaining poles have total degree $O(s+1)$, giving
$$
                Q^{(l+1)}=\sum_{j=0}^l A_j Q^{(j)}                    \tag{6}
$$
with small $A_j$. Repeated differentiation of (6) determines the
normalized $Q$ series through every fixed order from $u$ and small
coefficients. Equation (2) determines the normalized $P$ series
likewise, since each required $c_j$ is a unit eventually. Splitting
the polynomial for $u$ therefore gives at most $l$ possible types of
expansion. For each fixed truncation the exceptional set still has
size $O(s+1)$.

## The singular case $Z=0$

We give the details because in this case $q_3$ loses its quadratic
term and cannot be used for the residue interpolation above. Now
$$
       V=(27-6L)/(7L+6),\qquad G=15M/(7L+6).
$$
The denominator cannot vanish by the equation for $Z$ in large
characteristic. Thus both orientations have $G\ne0$. Since $q_3$
is affine in $u$, residue cancellation yields (6) with $l=2$.
Differentiating gives $q_4$ affine in $u$ as well. At step three
of (5), write $[z^4]Q_*=w_0-c_3w/m$. Comparing the affine $q_4$
and the first operator now gives a cubic with leading coefficient
$$
 24(a_3w_0+d_3c_3/m)=
 -\frac{27(m-2)(2m-1)(2m+3)(4m+1)(4m+3)}
 {2L^3(m+2)(7L+6)}\ne0 .
$$
The script also checks this specialization. Both orientations thus
have at most three possible types to every fixed order.

Here is a degree argument to exclude this branch. At each prime take
the $32$ monomials $x^iy^j$ for $0\le i\le3$, $0\le j\le7$, with
polynomial multipliers of degree at most $E$. At a root of $P$ cancel
the three possible polar coefficients for each of its at most three
types. At a root of $Q$ cancel seven for each of its at most three
types. More explicitly, compute each principal coefficient with a
variable center, including the Taylor expansion of the polynomial
multipliers. Reduce the expression modulo the monic cubic for the
type on that side. Each of its three coordinates is linear in the
multiplier coefficients with a common denominator of degree $O(s+1)$
and numerator degree at most $E+O(s+1)$. Requiring all coordinates
to vanish identically costs at most $30(E+O(s+1))$ scalar conditions.
After cancellation the resulting rational functions have poles only
at the exceptional sites and infinity, of total degree at most
$E+O(s+1)$ with a common pole bound. Their dimension is at most
$E+O(s+1)+1$ by clearing the finite poles. Since $32>30+1$, taking
$E$ a large fixed multiple of $s+1$ gives an identically zero
combination with some nonzero coefficient. Reversal also gives a
relation of bidegree at most $(7,3)$.

In each relation retain an irreducible factor $H(X,U,V)$ vanishing
at $(U,V)=(x,y)$. Its degree in $X$ is $O(s+1)$. It must involve
both $U,V$. For example, a relation in $x$ alone after clearing
powers of $P$ would force its leading coefficient to vanish on every
root of $P$ because $P'$ is nonzero there. This contradicts its degree.
The two factors are associates. Otherwise their resultant in $V$
would give just such a nonzero relation in $x$, still of degree
$O(s+1)$ in $X$, by bounded bidegrees and Gauss's lemma.

Pass to a subsequence with fixed bidegree $(l,k)$ of $H$ and convergent
$b/a$. Then $1\le l,k\le3$. To compute the limit, fix $D\ge4$ and put
$M=\lfloor Dl/k\rfloor$. Seek an identity
$$
           A(U,V)+V^D B(U,V)=H(X,U,V) C(U,V)
$$
over $\overline{\mathbb F}_p(X)$ with bidegrees at most $(M,k-1)$
for $A,B$ and $(M-l,D-1)$ for $C$. The number of unknowns exceeds the
coefficient count by $(M+1)k-Dl>0$. A nonzero solution with polynomial
coefficients of $X$-degree $O_D(s+1)$ follows by minors. Necessarily
$B\ne0$ by the $V$-degree condition. Also $B(x,y)\ne0$ for large $p$,
since the resultant with $H$ in $V$ would otherwise give a forbidden
relation in $x$. Express $y^D$ as $-A(x,y)/B(x,y)$ and clear their
common denominator $P^M Q^{k-1}$. The height inequality is
$Db\le Ma+(k-1)b+O_D(s+1)$. Take the limit first, then let $D\to\infty$.
Exchanging $x,y$ gives the opposite inequality, hence $\lim b/a=l/k$.

In the original ordering the possible limits are $1,3/2,2$. Put
$T=-2s-3$ and $w=m+n$. The integer
$$
               7T^2+14Tw-10T+24w^2+24w-108
$$
is congruent to $4Z$ by the Lean lemma `singular`. It is odd and hence
its quotient by $p$ is an odd integer. Yet $s=o(N)$ and $mn\sim p/2$
make that quotient tend respectively to $48,50,54$. This contradiction
excludes $Z=0$.

We now have (6) with $l=3$ or $4$ in one orientation and the
corresponding expansion types. The [second part](paley-moving-center.md)
uses them to rule out the assumed sequence.
