# Movable branches of a fourth-order equation linear in the last jet

At half rate, a finite pole or cubic growth in the third derivative forces a
nonzero shifted Hankel determinant in the following weight-eleven cases.
If all three determinants vanished, variations in the four free initial
coordinates of a fractional-power solution would force weight at most ten.

Take the [packed field](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
$\mathbb F$ of characteristic $p\ge P_{\rm BLS}$. Let
$\mathcal H=B Y_4+C$ be primitive over $\mathbb F[x]$, irreducible in
the jets over $\mathbb F(x)$, with $B\ne0$ and $B,C$ independent of
$Y_4$. Assume **exact** jet degree $24\le d\le27$ and exact weight
eleven for weights $(0,1,2,3,4)$. In every weight-eleven monomial,
require at least six positive slots counted with multiplicity, including
slot four. Write $y=Y_0,v=Y_1,h=2Y_2,s=6Y_3$.

On the open graph $B\ne0$ use the [trajectory derivation and invariants](amplified-hankel.md#locator-cancellation)
with $b_i=\mathcal H_{Y_{4-i}}/B$, and the
[cubic denominator modification](twenty-nine-quarter.md#a-fourth-invariant-with-a-cubic-denominator)
$$
 Z_2=I_2,\quad Z_3=I_3,\quad Z_4=J_4=I_4+I_2^2/2-I_3'/2+I_2''/12 .
$$
Here primes denote trajectory derivatives. For integer $1\le U\le10^7$ set
$h_j=\min(j,3)U$, $r_j=2h_j$ and
$$
 \mathcal M_j=\left(\frac{\mathcal D^{32+i+l}Z_j}{(32+i+l)!}
                 \right)_{0\le i,l<r_j}.
$$

**Branch theorem.** If all three determinants vanish in the function
field of $\mathcal H$, then $B$ omits $s$ and $\deg_s C\le2$.

At $722375000$ agreements and $U=2600000$, the complementary cases have
at most $121192953874845437616067045554827673600$ regular trajectories
of deficit below $U$ under the discounted degree hypothesis in §6.
The full regular population is too small to carry the
[residual list](residual-synthesis.md) in the finite-pole cases with
the grades in §6, and in the cubic case at every grade. This is
a written result with exact arithmetic checks.

Assume simultaneous vanishing. Suppose either that $B$ has a finite
root in $s$ over the algebraic closure of the lower-coordinate field,
or that $B$ omits $s$ and $C$ is cubic in $s$.

## 1. Generic roots and finite precision

In ordinary coordinates use $y^{(4)}=F=N/B,\ N=-24C$ after
rescaling the slots. Put $E=\mathbb F(x,y,v,h)$ and
$$
 \mathcal D=\partial_x+v\partial_y+h\partial_v+s\partial_h+F\partial_s.
$$
Weight bounds give $\deg_s B\le2,\deg_s N\le3$. The two polynomials are
coprime in $E[s]$ by irreducibility and Gauss's lemma. Thus every root of
$B$ gives a genuine pole, even with lower-slot content in $B$.
Call the leading coefficient of the pole $R$, using $R=[s^3]F$
at cubic infinity. Use $m$ for the finite pole order and $m=-3$
at infinity. A simple root $\phi$ is separable of degree at most two. A double root
of $B_2s^2+B_1s+B_0$ is $-B_1/(2B_2)$ in $E$.
Differentiate this expression directly. Implicit differentiation using the
full polynomial at a multiple root would be invalid. Derivations extend
uniquely through all the separable extensions used here.

At a finite pole set $u=s-\phi,\ e=m+1$. At cubic infinity set
$u=1/s,\ e=2$. Work over $E'=E(\phi)$ at a finite pole and $E'=E$
at infinity. On $E'[u]_{(u)}$, $\delta=u^{e-1}\mathcal D$ is regular
and $r=\delta u$ is a unit of residue $R$ at the finite pole and
$-R$ at infinity. In the latter case $u\mathcal D h=1$.
Put $V=\delta/r$, so $Vu=1$.

The following construction avoids assuming an infinite integral curve
exists in positive characteristic. Take $N_*=100$. Send $u$ to a
uniformizer $z$ and each generator $g=x,y,v,h$ to
$$
 \iota g=\sum_{i=0}^{N_*+e} (V^i g\bmod u)\,z^i/i!
$$
with residues renamed $a,y_0,v_0,h_0$ as free indeterminates.
Lift the chosen separable root by its minimal polynomial with this
substitution and the prescribed residue. This is an embedding in the
Laurent field, because nonzero lower coefficients have nonzero residues
and $u$ has value one. Use the displayed truncations as exact images.
Leibniz's rule gives $d\iota g/dz=\iota(Vg)+O(z^{N_*+e})$ on the four
generators, hence on every regular element by the chain rule and
separability. Indeed the Taylor map modulo $z^{N_*+e+1}$ agrees with
the separable lift by uniqueness. For an element of order $q$, factor
out $u^q$ to obtain error $O(z^{q+N_*+e})$.

Write $t=\iota x-a=z^e/(er(0))+\cdots$. Then
$dt/dz=z^{e-1}/\iota r+O(z^{N_*+e})$. Since $\mathcal D$ lowers
order by at most $e$, division by $dt/dz$ and induction give
$$
 \iota(\mathcal D^l g)-\partial_t^l\iota g
                   =O(z^{q-el+N_*})\qquad(l\ge0).                      \tag{A}
$$
Each further $\partial_t$ loses at most $e$ powers of $z$ and
the new error satisfies the same bound. Replace $z$ by the inverse
series in $t^{1/e}$ after adjoining an $e$-th root of a nonzero
constant. Only separable radicals occur. The leading fractional term
of the third derivative is $\kappa t^\lambda$, with
$\lambda=1/(m+1),\ \kappa^{m+1}=(m+1)R$ for $m=1,2,-3$.

For $g=I_2,I_3,J_4$ one has $q\ge-ej$ for the corresponding $j$.
Multiplication by $t^l/l!$ makes the error in (A) of order at least
$N_*/e-j>10$ in $t$, **uniformly in $l$**. The largest index is
$120,000,030<p$. Only the leading blocks will be used, so precision
does not grow with the matrix size. Similarly $f=\iota y$ and its
first four derivatives agree with the state and right side through
order at least $N_*/e-4$ in the sense of (A). Substitution in $F$
loses at most two further orders because the denominator at a finite
pole is a unit times $u^m$, and at infinity $F$ is cubic. A variation
at fixed $x$ loses at most one further order. This suffices through six.

## 2. The determinant and the normalized operator

Apply the construction to $f=\iota y$, writing $x=a+t$ and
dropping subscripts on the free initial values. The Hasse linearization is
$$
 \partial_t^4/24+b_1\partial_t^3/6+b_2\partial_t^2/2+b_3\partial_t+b_4,
 \quad (b_1,b_2,b_3,b_4)=(-F_s/4,-F_h/12,-F_v/24,-F_y/24).
$$
In both cases $b_1=c/t+\cdots,\ c=(1-\lambda)/4$.
Lower partials are of order at least $-1$ at a finite pole, allowing
derivatives of its location, and at least $-3/2$ at infinity.
This gives the invariant pole bounds used in (A).

Write $r=r_j$, so $r>j$. Let an invariant have first nonintegral term $d t^\beta,\ \beta\le10$.
After row and column scaling by signs and powers of $t$, a term at
$\eta$ contributes its coefficient times
$t^\eta(-\eta)_{32+i+l}/(32+i+l)!$, using rising factorials.
Nonnegative integer terms before $\beta$ disappear. Let $b$ be the
largest earlier pole order or zero. For $b>0$ take backward differences
of order $b$ on rows and columns of indices at least $b$, in descending
order. All earlier terms are confined to the leading $b$-square block.
Up to its leading coefficient that block at $-b$ is
$\binom{32+i+l+b-1}{b-1}$, of determinant $(-1)^{b(b-1)/2}$
by successive differences. The remaining block at $\beta$ is
$$
 d\,\frac{(-\beta)_{32}(1+\beta)_{2b}}{(32+2b)!}
 \left(\frac{(32-\beta)_{i+l}}{(33+2b)_{i+l}}\right)_{0\le i,l<r-b}.
$$
This follows by $2b$ forward differences starting at $32+i+l$ and
covers $b=0$ as well. Factor $t^{-b}$ from each of the first $b$
rows and $t^\beta$ from each remaining row. The constant matrix is
block lower triangular because $-b<\beta$ when $b>0$.
Thus no mixed permutation can cancel the product. The moment determinant
of size $n=r-b$, $x=32-\beta,\ y=33+2b$, is
$$
     \prod_{i=0}^{n-1} i!(x)_i(y-x)_i/(y)_{n+i-1}
$$
by [polynomial evaluation](amplified-hankel.md#a-sufficient-ramification-test).
All fractional factors have denominators two or three and nonzero
cleared numerators of magnitude below $10^9$. All integral denominators
are below $p$. Thus the constant determinant after scaling is nonzero,
even if $J_4$ loses all its integer poles.

Therefore simultaneous vanishing forces all three expansions to have
only integral exponents through ten. The conjugated operator has constant coefficient $I_4$. For $g'/g=-b_1$ the
normalized Hasse derivatives satisfy $a_0=1,\ (i+1)a_{i+1}=a_i'-b_1a_i$.
Conjugation by $g$ gives coefficients $\sum_{i=0}^j b_i a_{j-i}$,
exactly the exponential formula with $b_0=1$. In particular
$$
 I_2=b_2-(b_1^2+b_1')/2,\quad I_3=b_3-b_1b_2+b_1^3/3-b_1''/6,\quad
 I_4=J_4-I_2^2/2+I_3'/2-I_2''/12 .
$$
The last expression has no nonintegral terms through eight. Write
$g^{-1}=t^c G,\ G'/G=b_1-c/t,\ G(0)=1$.
Each positive index in the $1/e$ lattice through the required precision
is invertible. The formal factor $t^c$ just shifts $t\partial_t$.

## 3. Varying the initial data

Denote the initial coordinates by $a,y,v,h$. All partials include
the dependence of $\phi,\kappa$ on these variables. At infinity let
$\phi$ denote the constant coefficient of $s$. For
$F=Rs^3+A_2s^2+\cdots$, comparison at $t^{-1}$, **before** knowing
$R_h=0$, gives
$$
       3R\phi+A_2+2\kappa^2 R_h=0 .
$$
The final term comes from $h(t)-h=2\kappa t^{1/2}+\cdots$.

The variations at fixed $x$ are $f_y,f_v,f_h$ and
$W=(D-\partial_t)f,\ D=\partial_a+v\partial_y+h\partial_v+\phi\partial_h$.
The $-\partial_t$ cancels the explicit variation of $x=a+t$.
Their products by $G$ solve the shifted normalized Euler equation.
After multiplication by $24t^4$ and removal of $t^c$, the indicial
polynomial is the original $z(z-1)(z-2)(z-2-\lambda)$.
The lower partials are less singular than the corresponding Euler
orders. All positive increments through order six are integers by §2.
In each residue class a first nonzero coefficient must occur at an
indicial root, and there are no other congruent roots modulo $p$
in this range. This allows integer resonances.

The leading terms of $f_y,f_v,f_h$ are $1,t,t^2/2$, with first
possible nonintegral term at $3+\lambda$. Thus $Gf_y$ excludes
all nonintegral terms of $G$ before $2+\lambda$. It follows that
$Gf_v,Gf_h$ have zero coefficient at $2+\lambda$ and are integral
through six. For $W$ the coefficients at $0,1,2$ vanish by choice
of $D$. This persists for $GW$ even at infinity since $G_{1/2}=0$.
Only the class $2+\lambda+\mathbb Z$ can occur in $GW$, starting
with $-\kappa/((1+\lambda)(2+\lambda))$ at $2+\lambda$.
The term of $Gf_h$ at $3+\lambda$ gives $\kappa_h=0$, hence
$R_h=0$. Before rationality is established, this derivative identity
suffices for Taylor expansions since all mixed derivatives involving
$h$ vanish and the orders used are below $p$.

## 4. Removing other poles and comparing coefficients

For the rest of the argument use $u=s-\phi$ also at infinity. Subtract the formal flow
$s=\phi$ with the same starting data when comparing integral powers.
This flow is killed by $D-\partial_t$ to the stated precision, as seen
by its Taylor series in powers of $D$.

At a finite pole, comparing a correction $u_\rho t^\rho$ in
$u'=R/u^m+\cdots$ gives multiplier $\rho+1-\lambda$ after
moving the linear contribution to the left.
At a double pole an extra $S/u$ in $u'$ gives a correction
$S/(\kappa(1+\lambda))$ to $s$ at $2\lambda$.
After its removal, a constant $T$ in the regular part of $u'$
at either finite pole gives $T/(2-\lambda)$ at one. After its removal
at a simple pole a quadratic term $V u^2$ gives $V\kappa^2/(3-\lambda)$
at two. In the last comparison $R_h=0$ prevents a change in $R$
at $1+\lambda$. At each stage the indicated coefficient of $s$
survives in $GW$ two orders later with multiplier
$-1/((\rho+1)(\rho+2))$ for an exponent $\rho$.
The earlier flow cancels and $G$ has no fractional coefficient low
enough to interfere. These exponents are forbidden, so the indicated
coefficients vanish. With two simple poles the polynomial part has
degree at most one and the quadratic coefficient would be the other
nonzero residue divided by the cube of the separation. This excludes
a conjugate pair over a nonsplit base as well.

Thus a remaining finite pole is rational, and the polynomial part of
$F$ has degree at most one by $\deg_s N\le3$ and the preceding
quadratic test. At infinity $R_h=0$ gives $A_2=-3R\phi$,
so translation removes the quadratic term. Since
$u'=F-D\phi-\phi_h u$, with $M=m+1$ all
cases take the form
$$
 u'=R u^{1-M}+Q u+T,\qquad \kappa^M=MR. \tag{1}
$$
Here $T=0$ at finite poles. To check varying coefficients put
$u=\kappa_0 t^\lambda U(t)$, $U(0)=1$. Subscript 0 denotes initial value.
Then
$$
 (t\partial_t+\lambda)U=
 \lambda(\kappa(t)/\kappa_0)^M U^{1-M}
       +tQ(t)U+t^{1-\lambda}T(t)/\kappa_0 .
$$
Each unknown $U_{n/e}$ has multiplier $1+n/e$ after moving its linear
term to the left. Evaluate the Taylor series in moving variables by
integrating $h'=s,\ v'=h,\ y'=v$. This is the recurrence used in
the symbolic check with independent coefficient partials.

Use $L=\kappa_v/\kappa,\ a_1=D\kappa/\kappa,\ M=1/\lambda$.
Write the following coefficients of $s$, in addition to the flow
of $s=\phi$.
$$
 \kappa t^\lambda(1+B_1t+C_1t^2),\qquad \kappa^2 E t^{2+2\lambda}.
$$
When an exponent is integral, subtract the corresponding coefficient
of the flow before using this notation. Put
$p_1=(1+\lambda)/(4+\lambda)$ and $p_2=p_1(2+\lambda)/(5+\lambda)$.
These are the relative factors from integrating the three terms
in the parenthesis three times. Direct expansion gives
$$
 U_1=(a_1+Q)/2,\quad B_1=U_1+\phi_h/(1+\lambda),
$$
$$
 E=\frac{L/((1+\lambda)(2+\lambda))+Q_h/(1+\lambda)+T/\kappa^2}{3+\lambda}
       +\frac{\phi_{hh}}{2(1+\lambda)^2}.                         \tag{2}
$$
Indeed $u^M$ obeys $(u^M)'=MR+MQ u^M+MT u^{M-1}$.
Alternatively the forcing at $t^{1+2\lambda}$ in $u'$ comes
from the fractional changes of $v,h$ in $R,Q$, and from $T$
only at infinity. Divide by $3+\lambda$ and add the quadratic
Taylor term of $\phi$. The first changes relative to the flow in $h,v$ start at
$\kappa t^{1+\lambda}/(1+\lambda)$ and
$\kappa t^{2+\lambda}/((1+\lambda)(2+\lambda))$.

Let $P=(1+\lambda)(2+\lambda)(3+\lambda)$.
The coefficient of $G$ at $2+\lambda$ is $-\kappa_v/P$ by $Gf_v$
at $3+\lambda$. Then $G f_h$ at $4+\lambda$, and $GW$
at $4+2\lambda$, respectively, give
$$
 (B_1)_h=L/(2p_1),\qquad
 E=\frac{L(3+2\lambda)(4+2\lambda)}
 {(1+\lambda)^2(2+\lambda)^2(3+\lambda)}.                         \tag{3}
$$
In the horizontal variation the two contributions are
$$
 -\frac{\kappa^2 E}{(3+2\lambda)(4+2\lambda)}
 +\frac{\kappa\kappa_v}{P(1+\lambda)(2+\lambda)} .
$$
These sum to zero. The integral flow cancels as before.

For finite poles (2) and (3) imply
$\phi_{hh}=H L,\ Q_h=J L$, with
$H=2/((1-\lambda)(2+\lambda))$, $J=(3-2H)/(1+\lambda)$.
At infinity the first identity of (3) gives $Q_h=6L-4\phi_{hh}$.
Here the numerator of $R$ omits $h$ and has $v$-degree
at most one by the length restriction on $s^3h,s^3v^2$. Thus
$R_h=0$ makes $B$ independent of $h$. Now $\phi=-A_2/(3R)$
has degree at most two in $h$ since $s^2h^3$ exceeds the weight cap. The displayed $Q_h$ identity makes
$Q$ affine in $h$, by the degree argument of §5. A quadratic term
in $\phi$ gives a degree-four term in $3R\phi^2+\phi_h+Q$, impossible
by the restriction on $sh^4$. Hence $\phi_{hh}=0,\ Q_h=6L$, and
(2),(3) give the explicit equality
$$
                         T/\kappa^2=-8L/3 .
$$
In particular $T_h=0$. **The order of these deductions matters.**
Use $H=0,J=6$ at infinity.

In all cases, with $T_h=0$, expansion one order further gives
$$
 \begin{split}
 W_1&=(Da_1/2+M a_1^2/2+DQ+M Q U_1)/3-(M-1)U_1^2/2,\\
 C_1&=W_1+\phi_h B_1/(2+\lambda)
      +D\phi_h/(1+\lambda)+\phi_v/((1+\lambda)(2+\lambda)).
 \end{split}                                                     \tag{4}
$$
For $W_1$ compare the coefficient of $t^2$ in $(u^M)'$
after dividing by $MR$ at the initial point. At infinity the
$T$-term starts at $t^{3/2}$ and cannot contribute at $t^2$
since $T_h=0$. The second line adds the first changes in $\phi$.
In the infinity case $\phi_{hh}=0$ and $Q_h=6L$ is independent
of $h$, so no omitted quadratic changes in $h$ contribute there.

Before applying these derivative restrictions, the coefficient of $s$
at $2+\lambda=3/2$ in excess of the displayed $\kappa C_1$
in (4) would be
$$
   \frac43\kappa^3\phi_{hhh}
   +\frac23\kappa^3 Q_{hh}
   +\frac23\kappa T_h .
$$
They all vanish when (4) is used. The symbolic check verifies both the
unrestricted discrepancy and the restricted equality.

The quotient $f_h/f_v=(Gf_h)/(Gf_v)$ has integral steps through the
required order, beginning $t/2+\phi_h t^2/6$. At $5+\lambda$ only
the first two quotient terms multiply fractional coefficients of $f_v$.
Comparing $f_h=(f_h/f_v)f_v$ at that order gives
$$
 p_2(C_1)_h=p_1((B_1)_v+L B_1)/2+L\phi_h/6.                     \tag{5}
$$
Differentiate (5) in $h$ before substituting
$\phi_{hh}=HL,\ Q_h=JL$ and their derivatives. All other symbols
cancel, leaving $X L_v+Y L^2=0$.

| $m$ | $H$ | $J$ | $X$ | $Y$ | $X/(\lambda Y)$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 8/5 | −2/15 | 1039/5940 | 1099/8910 | 3117/1099 |
| 2 | 9/7 | 9/28 | 607/4368 | 761/11648 | 4856/761 |
| −3 | 0 | 6 | −11/252 | 17/126 | 11/17 |

## 5. Field descent and weight

Measure a rational function by the larger numerator or denominator degree
separately in $v,h$. Products and sums have bound the sum of the bounds,
partial derivatives at most twice the bound. Each original coefficient
has bound 27. At a remaining finite pole write $B=B_m(s-\phi)^m$,
using subscripts for coefficients in $s$. Then
$$
 \phi=-B_{m-1}/(m B_m),\quad R=N(\phi)/B_m,\quad
 Q=N_{m+1}/B_m-\phi_h .
$$
Here $\deg_s N\le m+1$ after removing the quadratic term at a single
simple pole. Clearing powers of $B_m$ gives bounds $27,108,108$
respectively. At infinity
$$
 R=N_3/B,\quad\phi=-N_2/(3N_3),\quad Q=N_1/B-3R\phi^2-\phi_h .
$$
Bounds $27,27,162$ suffice. A rational function of bounded degree $d$
whose derivative of order $j=1,2$ is polynomial, $d+j<p$, cannot
have a finite pole. A pole of order $a$ has nonzero leading multiplier
$(-1)^j(a)_j$ under differentiation. The resulting polynomial has degree
below $p$, so ordinary degree comparison applies. This proof works over
an imperfect coefficient field, using its algebraic closure only for the
pole test in the variable in question.

Consequently $R_h=0$ gives $R\in\mathbb F(x,y,v)$ after pole reduction.
As $L=\lambda R_v/R$, nonconstant dependence on $v$ would give a finite
zero or pole of signed order $a,\ 0<|a|\le108$. The coefficient of
$(v-v_*)^{-2}$ in the identity from §4 gives
$\lambda a(-X+\lambda aY)=0$. None of the three displayed fractions
is such an integer modulo a sponsor prime. The check verifies all integers
from $-500$ to 500 by an absolute numerator bound.
Thus $R\in\mathbb F(x,y)$, $L=T=0$, and $\kappa$ belongs to a
separable algebraic extension of $\mathbb F(x,y)$. Its logarithmic
partials are $\lambda R_i/R$. Rationality of $\kappa$ would require
extra evidence, as $2x$ for example has no square root in this rational
function field. No such claim is needed.

Now $\phi=H_0h+L_0$, $Q_h=0$. The reduced denominator of $\phi$
is independent of $h$ by Gauss's lemma, so the coefficients retain the
$v$-degree bound. Since $G_{2+\lambda}=0$, $Gf_y$ also has integral
steps. The quotient $f_v/f_y$ starts $t+O(t^3)$ and has no fractional
terms at the required orders. Set $Z=\kappa_y/\kappa$. Comparing $f_v=(f_v/f_y)f_y$
at $4+\lambda,5+\lambda$ gives
$$
 p_1(B_1)_v=Z,\qquad p_2(C_1)_v=p_1((B_1)_y+Z B_1).
$$
From (4) and the formula for $B_1$,
$$
 (B_1)_v=(Z+Q_v)/2+(H_0)_v/(1+\lambda),\qquad
 (C_1)_h=Z/6+Q_v/3+
 \frac{3+\lambda}{(1+\lambda)(2+\lambda)}(H_0)_v .
$$
By (5) and $p_1(B_1)_v=Z$ both expressions lie in $\mathbb F(x,y)$.
The determinant is $(5+\lambda)/(6(1+\lambda)(2+\lambda))\ne0$.
Thus $Q,H_0$ are affine in $v$. In (4) at $h=0$,
$a_1,Q,B_1,H_0$ are affine in $v$, and $Da_1,DQ,D H_0$ have
degree at most two. Therefore $(C_1)_v|_{h=0}$ is affine apart from
$(L_0)_{vv}/((1+\lambda)(2+\lambda))$. Its required right side is
affine, proving $\deg_v L_0\le3$ by the same pole test.

In particular $\phi,Q,D\phi$ have weights at most three, one and
four. Rewriting (1) as
$$
 24Y_4=D\phi+(\phi_h+Q)(s-\phi)+R(s-\phi)^{-m}
$$
and multiplying by $(s-\phi)^m$ only for $m>0$, we obtain an
equation over $\mathbb F(x,y)$ that has weight at most $4+3m$
for $m=1,2$, or nine at infinity. Clear only denominators in $x,y$.
The resulting nonzero polynomial in the original slots is divisible
by the original primitive linear equation, by Gauss's lemma or the
kernel of evaluation at $Y_4=-C/B$. Weighted degree is additive and
the cleared denominators have weight zero. This contradicts weight
eleven over the **original** field.

## 6. Counting regular trajectories

Take one centre on an injective grid of length $n=2^{30}$ over the
specified prime field, with any positive finite interleaving width.
Set $k=2^{29}$, $D_0=k-1$, $A=722375000$, $\gamma=A-D_0+4$.
Suppose $\mathcal H$ has discounted degree $\Delta\le31275506287$
for weights $1,D_0,\ldots,D_0-4$ on $x,Y_0,\ldots,Y_4$. This
[active-product bound](active-products.md) is inherited by each
factor in the [residual census](residual-synthesis.md), which we may
first apply using 722000000 of the available hits.

Count distinct packed polynomials $f$ of degree below $k$ solving
$\mathcal H(x,j_4 f)=0$ identically with $B(x,j_4 f)\ne0$ as a
polynomial. Here $j_4$ uses Hasse derivatives. Choose $A$ distinct
hits $I_f$ per word and put $u_f=\Delta+\gamma-\sum_{a\in I_f}g_a$
with [forward orders](saturated-contact.md#1-a-sharp-contact-inequality)
of this factor. Suppose **either** $B$ involves $s$ **or** $B$
omits $s$ and $C$ is cubic in $s$. Choose $j$ with nonzero determinant
by the branch theorem. For $1\le U\le10^7$ we have
$U<A-D_0$ and $p>\max(k+3,\Delta+4,d,32U+200)$.

We adapt the [amplified counting lemma](amplified-hankel.md#level-and-multiplicity)
from a quadratic to this linear equation.

* For $u_f<U$ the contact sum exceeds $\Delta+4$. Thus the four
  tails $c_k,\ldots,c_{k+3}$ are local parameters by the
  [rank identity](saturated-contact.md#2-detecting-the-kernel-with-only-r-rows).
  The points are distinct over $\mathbb F(x)$ already in coordinate
  $Y_0$. On this graph the first four coordinates are free locally.
* [Locator cancellation](amplified-hankel.md#locator-cancellation)
  uses only regularity and the partial degree bounds
  $\deg_x \mathcal H_{Y_i}(x,j_4 f)\le\Delta-D_0+i$. It gives
  $Q_4\ne0$ and $\deg Q_i\le u_f-4+i$, hence $u_f\ge0$.
  $I_j(f)$ has denominator $Q_4^j$ and numerator degree at most
  $j(u_f-1)$ for $j=2,3$. For $J_4$ the
  [cubic denominator identity](twenty-nine-quarter.md#a-fourth-invariant-with-a-cubic-denominator)
  gives denominator $Q_4^3$ and numerator degree at most $3u_f-4$.
  Thus numerator degree is below $h_j$ and denominator degree at
  most $h_j$. The translated Taylor coefficients have a recurrence
  of length $h_j$ starting at that index. The last $r_j-h_j$ columns
  of the shifted matrix vanish modulo the point ideal after triangular
  column operations, so the determinant has order at least $r_j-h_j$.
* Retain all five coordinates. The [linear graph recurrence](saturated-contact.md#4-the-cost-of-isolated-solutions-at-order-four)
  puts the cleared tails at levels at most $k+4$ for caps
  $(d-1,8)$. Since $B$ omits $Y_4$, $\mathcal D B$ has level one,
  and $B\mathcal D$ increases levels by at most one. Also $B^i b_i$
  has level $i$ by the partial degree and weight bounds. The identity
  $B^{i+1}\mathcal D Z=(B\mathcal D)(B^iZ)-i(\mathcal D B)B^iZ$
  gives level $j+l$ for $B^{j+l}\mathcal D^l Z_j$. Consequently
  $B^{\Lambda}\det\mathcal M_j$ has level
  $\Lambda=r_j(r_j-1+32+j)$, preserving the order bound since
  $B$ is a unit at each point.

The [filtered degree formula (20)](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees)
uses actual direction $(d,11)$ and gives
$$
 \mathcal E_d=\frac{d\,8^4+44(d-1)8^3-(25/12)11\cdot8^4}{24}.
$$
The local-parameter and separator proof of the amplified counting
lemma now applies on the irreducible graph. It uses the nonzero
cleared determinant and three linear combinations of the four tails.
Thus the number with $u_f<U$ is at most
$$
 \mathcal E_d(k+4)^3\frac{\Lambda}{r_j-h_j}
 \le \mathcal E_d(k+4)^3(12U+70).
$$
For $U=2600000$ the maximum, at $d=27$, is
$121192953874845437616067045554827673600$. This part needs no
grade or variance hypothesis.

### Adding the complementary population

Use $U=2600000$ here. Let grade be the maximum of $3t+2x_+$,
with $t$ total jet degree and $x_+$ positive-slot length of a
monomial. Under the listed additional grade bounds the cases above
cannot carry the required $146759943553630590310599705471681762236$
regular words.

| Exact degree | Minimum grade | Cofactor margin | Combined ceiling |
|---:|---:|---:|---:|
| 24 | 94 | 1191064 | 106044364238838253028521805293789462528 |
| 25 | 93 | 1127439 | 111439768740676512719068350385409671168 |
| 26 | 90 | 633191 | 116835173242514772409614895477029879808 |
| 27 | 81 | 1009179 | 122230577744353032100161440568650088448 |

Indeed the complementary words satisfy
$\sum g_a-\Delta\le\eta=\gamma-U$ with $3\eta\ge D_0$.
Use the [cofactor test](focused-grades.md#six-degrees-and-four-grades)
at this spacing with support
$(m,W,v,c,h)=(480000,355147,645868,66492,2256774)$.
With $\mu$ the listed minimum grade and $l\ge1$ count quotient
monomials of caps $(W,v,c,h)-l(11,d,1,\mu)$ in weight, degree,
last exponent and grade. Impose the additional height cut
$$
 3t+(3d+1)l\le\lfloor3(mA+W+\eta)/D_0\rfloor .
$$
This follows from $\Delta+11\ge dD_0$ and deficit greater than
$(l-1)\eta$ in block $l$. The margin is
$\lfloor(S-1)/M\rfloor-\eta$ for the source surplus $S$ and
summed shifted count $M$. If even one complementary word escaped
the [maximizing cofactor](critical-product.md#one-cofactor-for-all-choices-of-hits),
the spacing bound would imply $S\le\eta M$, contradicting the
positive margin. Add one [regular section charge](primary-w-half.md#regular-proper-sections)
$\lceil8(k+80)^3\phi(d,11;v,W)/3\rceil$ to the high-contact bound.
Here $d>11$, $v<k-2600$, $6A\ge n$, $10(A-k)\ge n$ and
$mn+5<\lfloor P_{\rm BLS}/2^{128}\rfloor$.

### Cubic growth at every grade

Suppose $B$ omits $s$ and $\deg_s C=3$. Here $B$ may involve $h$.
Use only $y,v,h,s$ with the same level caps $(d-1,8)$. This is the
[four-coordinate count](linear-denominator.md#2-a-determinant-bound-on-four-coordinates)
with $\mathcal D B=B_x+vB_y+hB_v+sB_h$ still at level one.
Indeed $B\mathcal D$ increases level by at most one since
$N\partial_s$ costs at most $(d-1,8)$. For $B^i b_i$ the possible
terms are multiples of $B^{i-1}N_{Y_{4-i}}$ and, for $i\ge2$,
$B^{i-2}N B_{Y_{4-i}}$, both at level $i$. The latter has weight at
most $7(i-2)+11+7-(4-i)=8i$, and is absent for $i=1$ because
$B_s=0$. The same differentiation identity puts $B^i c_i$ at level
at most $i+1$ starting with $c_0=y$. Thus we can keep the tail
level $k+4$ and replace $\mathcal E_d$ by the ambient four-coordinate
degree $V_3(d-1,8)=(4(d-1)8^3-(11/6)8^4)/6$.

Use the splits below and the same cofactor support with automatic
grade $\mu=3d$. Omit the additional height cut entirely, so the
cofactor test only needs $\eta=\gamma-U>0$. This enlarges the
shifted mass while keeping all margins positive. The branch theorem
supplies nonvanishing at each of these sizes.

| Degree | $U$ | Cofactor margin | Combined ceiling |
|---:|---:|---:|---:|
| 24 | 10000000 | 67095 | 123458550372281546404779943183774056448 |
| 25 | 8000000 | 525573 | 104060813011529058549810765012005552128 |
| 26 | 5000000 | 45579 | 68606167688985809570444691272365047808 |
| 27 | 3000000 | 625448 | 43504002499702393421281879148852543488 |

The branch theorem leaves $B$ independent of $s$ and $\deg_s C\le2$.
The [separate denominator argument](linear-denominator.md) studies
$B\in\mathbb F(x)[y,v]$ in that remaining class. It uses this branch theorem
to handle cubic growth at infinity. The population bounds here apply to one factor
and do not establish unrestricted list safety.

### Replay

The [symbolic probe](../../../scripts/probes/fourth_order_lists/movable_branches.py)
checks the gauge, series recurrences and gaps, coefficient elimination,
signed orders, small moment determinants and full index ranges. It uses
the general determinant product at production size. The separate
[population probe](../../../scripts/probes/fourth_order_lists/movable_branches_population.py)
replays the cofactor margins and both charges.

    python3 -B scripts/probes/fourth_order_lists/movable_branches.py
    python3 -B scripts/probes/fourth_order_lists/movable_branches_population.py
