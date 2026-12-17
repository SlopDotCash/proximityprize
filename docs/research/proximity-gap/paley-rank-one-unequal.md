# A bound for unequal rank-one rectangles

Let $p$ be prime, $r\ge2$ divide $p-1$, $d=(p-1)/r$ and let $A,B$ be
disjoint subsets of the projective line over $\mathbb F_p$. Suppose
$a=|A|=m+1,\ b=|B|=n+1,\ 3\le m\le n$ and the matrix of bracket powers
$([v,u]^d)_{u\in A,v\in B}$ has rank one. Put $s=d-1-mn$.

[Interpolation](paley-rank-one-equality.md) gives $s\ge0$ and classifies
$s=0$. **For $s>0$ one has**
$$
 n\le 2m+2s-4
 \quad\text{except at }(p,r,m,n,s)=(79,2,4,9,2).                  \tag{1}
$$
The exception is one orbit of ordered pairs under common projectivity.
For the quadratic character (1) gives $(2a-1)n\le p+2a-9$.
For example, the improvement in the bound for $mn$ over $d-1$ grows
at least as $(n-2m+4)/2$ when the long side exceeds twice the short side.

This is a written proof. The [Lean checks](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRankOneUnequal.lean)
cover the integer range of a pole coefficient, the size implication from
the two degree alternatives, and the singular source determinant after
clearing denominators. The [exact computation](../../../scripts/probes/probe_paley_rank_one_unequal.py)
handles the elimination and orbit count. The differential argument and
its application to Paley rectangles are outside those Lean checks.

## One polynomial, two local conditions

The idea is to take a logarithmic derivative **before** counting degrees.
The zeros of the residual polynomial then cost at most two poles each,
independently of their multiplicities. At the limit of the degree count
one further derivative has almost the same pole budget. Its vanishing
will impose an extra global equation.

Use the homogeneous construction in the [one-degree argument](paley-rank-one-slack.md#choosing-coordinates).
The locators $P,Q$ of $A,B$ have degrees $a,b$ as binary forms. The
interpolant from $A$ is $Q^mR$ with $R$ of degree $s$ and nonvanishing
on $B$. We may work over the algebraic closure, choosing infinity away
from all three forms. With $h=1+1/r$ and $c_j=(h)_j/(a)_j$ one has
$h+mn+s=0$ in the field and, for $t\in B$,
$$
 [z^j]\frac{R(t+z)}{R(t)}
 \left(\frac{Q(t+z)}{zQ'(t)}\right)^m
 = c_j[z^j]\frac{P(t)}{P(t+z)} \qquad(0\le j\le3).               \tag{2}
$$
Indeed the quotient of the two binomial coefficients in the interpolation
at orders $m+j,m$ is $(-1)^j c_j$. The comparison is valid under changes
of chart by the homogeneous construction. Equivalently its coefficient
rule commutes with $z\mapsto z/(1+\lambda z)$ by
$c_i\binom{-h-i}{j-i}=c_j\binom{-a-i}{j-i}$.

Set
$$
\begin{aligned}
 x&=P'/P,\qquad y=R'/R,\qquad q=Q'/Q,\qquad u=h/(am),\quad v=1/m,\\
 U&=q+ux+vy,\qquad H=x'+x^2/a,\qquad C=H'+4xH/a,\\
 \alpha&=3u(a-h)/(a+1),\qquad
 \beta=u(a-h)(2h-a)/((a+1)(a+2)),\\
 F&=U'+U^2-\alpha H.
\end{aligned}
$$
Here $\beta\ne0$, since $rm-1$ and $r(m-1)-2$ lie strictly between
zero and $p$. For a fractional linear map $X=f(z)$ let $J=f'$ and let
$\theta$ be the logarithmic derivative of its denominator. Differentiating
the forms after multiplying by the denominator to their respective degrees
gives
$$
 \widetilde U=JU+\theta,\qquad \widetilde H=J^2H,\qquad
 \widetilde C=J^3 C,\qquad \widetilde F=J^2 F
$$
with the right sides evaluated at $f(z)$. This uses $b+au+sv=1$,
$J'=-2\theta J$ and $\theta'=-\theta^2$.

We claim that $F$ is regular at $t\in B$ and
$$
                       F(t)=0,\qquad F'(t)=\beta C(t).               \tag{3}
$$
Use $X=t+z/(1+\lambda z)$ with $\lambda=-x(t)/a$ and normalize
$P=1+p_2z^2+p_3z^3+O(z^4)$. Multiply the series on the left of (2)
by $P^{c_1}$, using the binomial series only through degree three.
The result is $1+(c_1-c_2)p_2z^2+(c_1-c_3)p_3z^3+O(z^4)$.
Its logarithmic derivative through degree two is $m(U-1/z)$.
Consequently $U'+U^2$ is regular with constant and linear coefficients
$6(c_1-c_2)p_2/m$ and $12(c_1-c_3)p_3/m$. Since
$H(0)=2p_2,\ H'(0)=C(0)=6p_3$, this gives (3) in the new chart.
The transformation laws give it in the original chart too.

## Counting poles

At a root of $PR$ let $\epsilon$ be its multiplicity in $P$, either
zero or one, and $\ell$ its multiplicity in $R$. Then $F$ has at most
a double pole with leading coefficient
$$
 (u\epsilon+v\ell)(u\epsilon+v\ell-1)+\alpha m\epsilon/a .
$$
In particular, at a source outside $R$ this is
$$
 f=u(u-1)+\alpha m/a
 =\frac{h(m-1)(2ma-(3m+2)h)}{m^2a^2(a+1)}.                         \tag{4}
$$

Suppose $n\ge2m+2s-3$. Then $0<2rma-(3m+2)(r+1)<p$ by the integer
range lemma `numerator`. Hence $f\ne0$. If $F$ vanishes identically,
every root of $P$ lies in $R$, giving $s\ge a$. By (3), $C$ vanishes
on $B$. Yet
$$
 \mathcal C_P=P^3 C=P^2P'''-\frac{3(a-2)}aPP'P''
                 +\frac{2m(a-2)}{a^2}(P')^3
$$
is a binary form of degree $3a-6$ by the transformation law and is nonzero
at each simple source. This contradicts $b\ge 4m$.

Thus $F\ne0$. At infinity $F=O(X^{-4})$ by inversion. If $R$ has $t_R$
distinct geometric roots outside $P$, the numerator of $F$ in reduced
form has degree at most $2(a+t_R)-4$. Consequently
$$
                 b\le2(a+t_R)-4\le2(a+s)-4 .
$$
This proves $n\le2m+2s-3$ including repeated roots and common factors.
It remains to analyze equality.

## A second equation at equality

Now $n=2m+2s-3$, $R$ is squarefree and disjoint from $P$, and
$$
             F=\lambda Q/(PR)^2,\quad \lambda\ne0 .                  \tag{5}
$$
Write $c=2m(a-2)/a^2,\ g=v(v-1),\ k=\beta c/f$. In
$$
             G=F'+((2+k)x+2y)F-\beta C
$$
the triple-pole terms cancel at the sources by $kf=\beta c$, and at
the residual roots by the coefficient two of $yF$. Thus $(PR)^2G$ is
a polynomial of degree at most $2(a+s)-5=b-1$, using $G=O(X^{-5})$
at infinity. By (3) it vanishes on $B$. Substituting (5) into $G=0$
and comparing the term in $X^{-5}$ gives
$$
                 F(q+kx)=\beta C,\qquad k=-b/a .                     \tag{6}
$$
The second equality makes the first invariant under changes of chart.
Substitute $s=-(m(2m-3)+h)/(2m+1)$ into $k=-b/a$. Clearing the units
in $fk=\beta c$ now gives
$$
 E=(4m^2+7m+3)h^2-(6m^3+13m^2+2m-3)h+2m^4+5m^3-3m=0.            \tag{7}
$$

At a root of $P$ use the same local map with $\lambda=-P''/(2mP')$
there, normalizing $P=z+O(z^3)$ and $Q(0)=R(0)=1$. The next terms
of (5) and (6) give
$$
 (f-2u)q(0)-2(f+uv)y(0)=0,\qquad (1+k)q(0)-2ky(0)=0 .
$$
The determinant is $-2h(m-2)Z/(m^2a^2(m+2))$ where
$Z=3h(m+1)-2m^2-m+3$. If $Z=E=0$, the Lean lemma `center` gives
$m=3$ in the field and hence as an integer. Now $Z=0$ gives $h=3/2$,
forcing $r=2$ and $p=21+14s$, impossible. Thus both first derivatives
vanish in this chart.

At a root of $R$ center $P$ by $\lambda=-x/a$. Equation (6) forces
$q(0)=0$ and comparing simple poles in (5) forces $R''(0)=0$ since
$v(2v-1)\ne0$. Returning to the original coordinates gives
$$
 \frac{R'}R=\frac{s}{2m}\frac{P''}{P'}\ \text{ on }P=0,\qquad
 \frac{R''}{2R'}=\frac{s-1}a\frac{P'}P\ \text{ on }R=0 .
$$
For $s=1$, $RP''-2mR'P'$ vanishes on the $a$ sources but has degree
$a-1$ with nonzero leading coefficient. For $s>1$ evaluating at every
root of $PR$ gives the identity
$$
              PR''-\frac{2(s-1)}aP'R'+\frac{s(s-1)}{am}P''R=0 .      \tag{8}
$$
Its degree is at most $a+s-2$. Direct substitution shows that (8)
also holds after projective change of coordinates.

## Detecting a correction by order five

For any squarefree binary form $L$ of degree $e\ge3$ with $2e-4<p$ and
$e<p$, let
$$
 H_L=LL''-\frac{e-1}e(L')^2,\qquad
 C_L=LH_L'-\frac{2e-4}eL'H_L .
$$
These have respective weights $2e-4,3e-6$ by the transformation laws
above with $a=e$. It is impossible to have $L=z+O(z^7)$ after centering
and normalizing at **every** root. Otherwise the two forms equal the
same respective nonzero constants modulo $z^6$ in each such chart.
Taking the ratio of their leading values gives a fixed $\gamma$ for
which $H_L^3-\gamma C_L^2$ vanishes to order six at every root. Degree
$6e-12$ forces the identity. A geometric root of $H_L$ of multiplicity
$j$ is disjoint from $L$ and has multiplicity $j-1$ in $C_L$ since
$j<p$. This contradicts $3j=2(j-1)$. Here $H_L$ is nonzero at each
root of $L$ and has positive degree, so such a geometric root exists.

Apply this test to $P$, and to $R$ if $s\ge3$. Their degrees meet the
conditions since $p=r(mn+s+1)+1$ and $m,n\ge3$. We detail the recurrences
so the finite elimination can be checked independently.

At a centered source take $P=z(1+wz^j+\cdots), R=1+tz^j+\cdots,
Q=1+l z^j+\cdots$, where lower corrections vanish. Put
$$
 T_j=j(j-1+2u),\quad L_j=j(j-1+2/a),\quad
 C_j=L_j(j-2+4/a)-4mj/a^2 .
$$
In (5) compare terms of degree $j-2$, in (6) degree $j-3$ using (5),
and in (8) degree $j-1$ dividing by $j$. The matrix on $(w,t,l)$ is
$$
 \begin{pmatrix}
 -2f-uT_j+\alpha L_j&-2f-vT_j&f-T_j\\
 k(j-2-C_j/c)&-2k&j+k\\
 s(s-1)(j+1)/(am)&j-1-2(s-1)/a&0
 \end{pmatrix}.
$$
Write $D_j$ for its determinant. Some $D_j$ for $2\le j\le5$ must
vanish, since otherwise induction forces the forbidden expansion at
every source.

At a centered residual root take $R=z(1+tz^j+\cdots)$,
$P=1+wz^j+\cdots,\ Q=1+lz^j+\cdots$. Now (8) and (6) give
$$
 t=t_jw,\quad l=l_jw,\qquad
 t_j=\frac{(s-1)(2m-(j-1)s)}{am(j+1)},\qquad
 l_j=-k+\frac{\beta(j-1)(j-2)}g .
$$
Equation (5) gives $V_jw=0$ with
$$
 V_j=g(l_j-2-2t_j)-j(j-1+2v)(l_j+u+vt_j)+\alpha j(j-1).
$$
For $s\ge3$ some $V_j$ for $2\le j\le5$ must vanish by the same test.

## Finite calculation

For $s\ge3$ substitute the values of $s,k$ from (6) and (7). For each
$Y=D_i,V_j$ write $N_Y$ for the reduced numerator, $A_Y$ for
$\operatorname{Res}_h(E,N_Y)$ with unit factors removed, and $U_Yh+W_Y$
for the polynomial pseudo-remainder of $N_Y$ by $E$ in $h$. The script
checks the denominators and the removed factors, using only
$2,3,5,m,m-1,m+1,m+2,m+3,2m+1$. At a solution the pseudo-remainder
vanishes even if the leading coefficient of $E$ specializes to zero.

For each of the sixteen pairs $(D_i,V_j)$ take the gcd of the three
pairwise resultants in $m$ of
$$
           A_{D_i},\quad A_{V_j},\quad U_{D_i}W_{V_j}-U_{V_j}W_{D_i}.
$$
Every possible prime divides that gcd. The counts of distinct prime
divisors at least $35$ by row are $(3,2,3,5)$, $(6,4,5,3)$, $(4,3,4,6)$
and $(2,5,4,3)$. The script verifies the factorizations recursively by
the Lucas criterion. Modulo each such prime the first two polynomials
have gcd of degree at most one. The only roots satisfying $m\ge3$ and
$4m^2-2m+5\le p$ give $(i,j,p,m)=(2,5,79,4),(3,2,61,3)$.
Both violate $p\ge4m^2+6m+9$, necessary when $s\ge3$.

For $s=2$ send the two residual roots to zero and infinity, so $R=X$
in this chart. Equation (8) becomes $XP''=mP'$ and hence $P$ is a
multiple of $X^a-c'$ for $c'\ne0$. The residual recurrence forces
all lower corrections of $Q$ at zero to vanish and gives $V_a=0$.
Here $h=-2m^2-m-2$ and
$$
 E=(2m+1)J,\qquad J=8m^5+24m^4+43m^3+41m^2+26m+6 .
$$
The absolute resultant of $J$ and the specialized numerator of $V_a$ is
$2^{19}3^{11}7^2\cdot79\cdot4519$. Testing $J(m)=0\bmod p$,
$2m^2+m+3\mid p-1$ and $2(2m^2+m+3)<p$ leaves $p=79,m=4,r=2$.

## The exceptional sets

Take $A=\{\infty,0,1,29,30\}$ and $B=\{3,6,24,27,41,43,53,56,66,68\}$.
For every $z\in B$ the four values $(z-u)^{39}$ on the finite source
points in order are $(-1,1,-1,1)$. Conversely normalize three sources
to $\infty,0,1$. For every choice of two remaining sources group the
other labels by their four signs and take all ten-element subsets of
each group. This yields exactly six normalized pairs. All six result
from the displayed example by affine changes of coordinates.

Run `uv run --no-project --with sympy python scripts/probes/probe_paley_rank_one_unequal.py`
for the determinant checks, integer certificates and orbit calculation.

The step from a rank-one matrix to (2) uses exact cancellation at every
target. The resulting bound does not imply a power saving on arbitrary
biased rectangles.
