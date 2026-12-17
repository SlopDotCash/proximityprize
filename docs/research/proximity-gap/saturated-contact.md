# When a long list forces four independent equations

A word in a large list solves an auxiliary differential equation.
A point where the equation has high contact with the received word
is expensive in the [quotient argument](coupled-incidence.md).
There is a second way to use the same contact. At the sites where the
separant has the least possible order, every infinitesimal polynomial
variation must vanish. Enough such sites kill the entire tangent space.

This suggests separating two populations. Charge low contact to an
auxiliary equation with a much smaller allowance. For high contact,
use the equations cutting out the prescribed polynomial degree. The
potential difficulty is the number of equations. An arbitrary coefficient
of a substituted differential equation can involve the whole polynomial.
A Taylor expansion about a variable centre solves this problem. The
gradients of successive coefficients obey a differential recurrence.
After their first dependence, the preceding rows span every later row.

The [earlier bound](coupled-incidence.md#5-the-charts-used-for-final-factors)
gets one proper section by studying a pole of a rational function.
Here we can take four proper sections at every high-contact point,
including points on charts where there is no such pole argument.
The proof below gives the analogue in arbitrary order. The application
to the [half-rate bound](isolated-half.md) uses order four.
This is a written theorem with Lean proofs of the local contact and
row-span steps. We make no claim of priority for the method.

## 1. A sharp contact inequality

Let $r\ge1$, $k>r$, $D=k-1$, and let $F$ be a field. Use Hasse
derivatives, so that $f^{[j]}(X)=[T^j]f(X+T)$. For
$H\in F[X,Y_0,\ldots,Y_r]$ put
$$
 \Delta=\max_{X^aY^\alpha\text{ in }H}
       \left(a+\sum_{i=0}^r(D-i)\alpha_i\right).
$$
Suppose $\deg f<k$, $H(X,j_rf)=0$ identically, and
$$
 A_i(X)=H_{Y_i}(X,j_rf), \qquad S=A_r\ne0.
$$
Here $j_rf$ is the vector of Hasse derivatives from order zero to $r$.
We call $S$ the separant along $f$. At any selected hit $a$ with
$f(a)=y_a$, let $g_a$ be the order in $T$ of $H$ under the substitution
$$
 X=a+T,\qquad Y_0=y_a+TU_0,\qquad
 Y_i=U_{i-1}+TU_i\quad(1\le i\le r)
$$
with independent $U_i$. Write $s=\sum_{a\in E}g_a$ over a set $E$ of
distinct selected hits. Define
$$
 \mathcal L_f(v)=\sum_{i=0}^r A_i v^{[i]},\qquad
 t=\dim_F\ker(\mathcal L_f:F[X]_{<k}\longrightarrow F[X]_{\le\Delta}).
$$
In particular $\deg A_i\le\Delta-D+i$ whenever $A_i\ne0$.

**Theorem.** If $t>0$, then $s\le\Delta+1+r-t$. In particular,
$s>\Delta+r$ implies $t=0$.

Differentiate the substitution in each $U_i$, then substitute the
jets at $a+T$ of the polynomial $(f(X)-y_a)/(X-a)$ for the $U_i$.
The product rule gives the actual trajectory. Consequently, with each
$A_i$ evaluated at $a+T$,
$$
     T A_i+A_{i+1}\equiv0\pmod{T^{g_a}}\quad(i<r),\qquad
     T A_r\equiv0\pmod{T^{g_a}}.
$$
Call a selected hit saturated if $\operatorname{ord}_a S=g_a-1$.
At such a hit, each step backwards forces the leading term of
$A_{i+1}$ to cancel that of $T A_i$. This gives
$$
       \operatorname{ord}_a A_i=g_a-1-r+i
       \qquad(0\le i\le r).
$$
In particular $g_a\ge r+1$. If $v(a)\ne0$, the zeroth summand in
$\mathcal L_f(v)$ has strictly smaller order than every other summand.
Every polynomial in the kernel therefore vanishes at each saturated hit.

Let $b$ be the number of saturated hits. Their vanisher divides the
entire kernel, giving $b\le k-t$ when $t>0$. At every other hit
$\operatorname{ord}_a S\ge g_a$. Therefore
$$
 s-b\le\sum_{a\in E}\operatorname{ord}_a S
       \le\deg S\le\Delta-D+r .
$$
Substituting $D=k-1$ proves the claim. The same proof works for a
product $H$ whenever its separant on the trajectory is nonzero.

## 2. Detecting the kernel with only r rows

Assume henceforth characteristic zero or characteristic
$p>\max(k+r-1,\Delta+r)$. Work over $K=F(X)$ with $X$ transcendental.
At a regular point of the hypersurface $H=0$ over $K$, the first $r$
coordinates $Y_0,\ldots,Y_{r-1}$ are local parameters up to translation.
On $H_{Y_r}\ne0$, differentiation at fixed $X$ uses the implicit
function rule for $Y_r$. Let $\mathcal D$ denote the derivation tangent
to the equation given by
$$
 \mathcal D X=1,\quad \mathcal D Y_i=(i+1)Y_{i+1}\ (i<r),
 \qquad \mathcal D Y_r=
 -\frac{H_X+\sum_{i<r}(i+1)Y_{i+1}H_{Y_i}}{H_{Y_r}}.
$$
Set $N=\max(k+r-1,\Delta+r)$. Define $c_0=Y_0$ and
$(j+1)c_{j+1}=\mathcal D c_j$ for $j<N$. Thus $c_i=Y_i$ for $i\le r$.
Their specializations at $f$ are $f^{[j]}(X)$ because ordinary
differentiation along $f$ agrees with $\mathcal D$.

Let $R_j$ be the row gradient of $c_j$ in the first $r$ local
coordinates, evaluated at the trajectory of $f$.
Write $M$ for the Jacobian of $(Y_1,2Y_2,\ldots,rY_r)$ in those
coordinates, evaluated at the same point. The chain rule gives
$$
                   (j+1)R_{j+1}=R_j'+R_jM .                 \tag{1}
$$
Indeed, in the implicit local parameters the derivation consists of
the base derivative plus the displayed vector field. Differentiating
its coefficients supplies the term $R_jM$, and the derivative of the
gradient along the trajectory supplies $R_j'$.

**Rank identity.** The matrix of rows $R_k,\ldots,R_{k+r-1}$ has
rank $\rho=r-t$ over $K$.

First these rows span every $R_j$ for $k\le j\le N$. In full rank this
is automatic. Otherwise, consider the first dependent row, allowing
the first row to be zero. By (1) the span of its predecessors beginning
at $k$ is stable under $R\mapsto R'+RM$. This map satisfies the Leibniz
rule even though it need not be $K$-linear. The subsequent rows stay
in that span since each $j+1$ used in (1) is invertible.

Now let $u\in K^r$ be annihilated by the $r$ rows in the rank identity.
The scalar Taylor coefficients $R_j u$ vanish for $k\le j\le N$.
Define
$$
                 v(Z)=\sum_{j=0}^{k-1}(R_j u)(Z-X)^j .
$$
We check that $\mathcal L_f(v)=0$ as a polynomial in $Z$, with $K$
as the field of constants for this calculation. On the chart, applying
$\sum_{\ell=0}^{N-r} T^\ell\mathcal D^\ell/\ell!$ to $H=0$
gives, modulo $T^{N-r+1}$,
$$
 H\left(X+T,\left(\sum_{\ell=0}^{N-r}
           \binom{i+\ell}{i}c_{i+\ell}T^\ell\right)_{0\le i\le r}\right)=0 .
$$
The truncated Taylor map is multiplicative by Leibniz. Differentiate
this identity in the local coordinates in direction $u$ and specialize
at $f$. Each slot variation is $v^{[i]}(X+T)$ modulo $T^{N-r+1}$.
Hence $\mathcal L_f(v)$ vanishes to order at least $\Delta+1$
at $Z=X$. Its degree is at most $\Delta$, proving the identity.

Conversely a kernel polynomial over $K$ gives $u$ from its first $r$
Taylor coefficients at $X$. The coefficient of order $\ell$ of
$\mathcal L_f(v)$ determines the next coefficient with multiplier
$S(X)\binom{r+\ell}{r}\ne0$ for $0\le\ell\le N-r$. Thus its
coefficients through order $N$ are $R_j u$. The two maps are inverse,
and extending a finite linear system from $F$ to $K$ preserves its
nullity. This proves the rank identity.

Combining the two sections, $\rho<r$ implies
$$
                         s\le\Delta+1+\rho .                 \tag{2}
$$
In particular if $s>\Delta+r$, the $r$ equations
$c_k=\cdots=c_{k+r-1}=0$ cut transversely at the trajectory.

### Cross-check by a Wronskian

There is a second proof that also evaluates every prefix. For
$0\le j\le r$ the rank of the first $j$ rows beginning at $R_k$ is
$\min(j,r-t)$. Set $W=\mathcal L_f(F[Z]_{<k})$. Its dimension is $k-t$.
For the first $b$ Hasse coefficients at a transcendental centre, the
image of $W$ after extending scalars has dimension $m=\min(b,k-t)$.
Indeed choose $m$ polynomials in $W$ with distinct degrees $e_i$ by
elimination. The coefficient of the top possible power
$X^{\sum e_i-\binom m2}$ in their first $m$ rows of Hasse coefficients
is the product of the leading coefficients times
$$
     \det[\tbinom{e_i}{a}]_{0\le a<m,\,1\le i\le m}
       =\frac{\prod_{i<l}(e_l-e_i)}{\prod_{a=0}^{m-1}a!}\ne0 .
$$
Here every degree is at most $\Delta$.

The first $k-r$ equations on $\mathcal L_f(v)$ leave precisely the
first $r$ coefficients of $v$ free by triangular elimination. For the
next $j$ equations, $v$ has degree below $k$, so its next $j$ slots
must be zero. The same triangular recurrence makes these extra
equations equivalent to vanishing on the first $j$ rows beginning at
$R_k$. The additional rank is $\min(k-r+j,k-t)-(k-r)$ as claimed.
This proof only uses $p>\max(k+r-1,\Delta)$ in positive characteristic.

## 3. Two limits of the argument

**The strict inequality is necessary.** Choose $m=k-r+\rho$ for
$0\le\rho<r$, and a monic polynomial $P$ with $m$ distinct roots at
selected sites. Use the zero word and the linear jet equation
$$
 H(X,j_rv)=P(X)^{r+1}(v/P)^{[r]} .
$$
Expanding the reciprocal in the Taylor variable clears all denominators.
Each coefficient of $v^{[i]}$ has degree at most $rm-r+i$, and the
separant is $P^r$, so $\Delta=rm+D-r$. At a root $a$ write
$P(a+T)=TQ(T)$ with $Q(0)\ne0$. The forward chart substitutes the jet
of $Tu$ for $v$ with the jet of $u$ free. It gives
$T^{r+1}Q^{r+1}(u/Q)^{[r]}$ of exact order $r+1$ by the coefficient
of $u^{[r]}$. At other sites the coefficient of $U_{r-1}$ coming from
the separant is a unit at $T=0$. Include all the roots in $E$.
A pole of $v/P$ at a simple root would survive differentiation with
nonzero leading coefficient. Thus kernel polynomials are precisely
$P$ times polynomials of degree below $r$ with total degree below $k$.
This gives $t=r-\rho$ and $s-\Delta=1+\rho$.

**A fixed Taylor centre can lose rank.** Take $H=Y_r-X^kY_0$,
$f=0$, in characteristic zero. Every nonzero polynomial variation
has a term of degree $k+\deg v$ in $\mathcal L_f(v)$, so the kernel
is zero. At centre zero the recursion
$\binom{j+r}{r}c_{j+r}=[X^j]\,(X^k v)$ forces every $c_r,\ldots,c_{k+r-1}$
to vanish for all initial jets. The $r$ rows at that centre have rank
zero. The differentiation in (1) must precede any specialization of $X$.

## 4. The cost of isolated solutions at order four

Suppose $H=S(Y_0,\ldots,Y_3)Y_4-P_0$ over $K$ is irreducible, with
jet degree $d$ and derivative weight $w$ using weights $0,1,2,3,4$.
Keep all five coordinates. Use the simultaneous total and weight
filtration with caps $E_0=\max(1,d-1)$ and $G=w-3\ge1$.
The derivation $S\mathcal D$ lifts to a polynomial operator on these
coordinates increasing the degrees by at most $(E_0,G)$.
Indeed its last coefficient has caps $(d,w+1)$ before applying
$\partial_{Y_4}$. Moreover $\mathcal D S$ is polynomial of caps
$(E_0,G)$ since $S$ omits $Y_4$. Writing $c_{4+j}=N_j/S^j$ gives
$$
 N_0=Y_4,\qquad (5+j)N_{j+1}=(S\mathcal D)N_j-j(\mathcal D S)N_j.
$$
Thus $N_j$ has caps $(1+jE_0,4+jG)$. For $k\le i\le k+3$,
$N_{i-4}$ lies in filtration level at most $i$. At a zero, clearing
the denominator scales the gradient by a unit.

Use the [filtered section inequality](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees)
with the hypersurface degree bound $T=\Phi_4(E_0,G;(d,w))$ there.
Intersect with these four equations in succession, retaining
components containing one of the target transverse points. At each
target, the first $j$ equations have independent differentials for
every $j\le4$. The local intersection is regular of codimension $j$,
so the next equation cuts its component properly. A component where
the equation vanishes identically cannot contain such a target.
The resulting zero-dimensional degree bounds the number of target
points. Distinct polynomials give distinct points already in their
zeroth coordinate over $K$. Consequently the high-contact cost is at most
$$
          T\,k(k+1)(k+2)(k+3) \ \le\ T(k+4)^4 .             \tag{3}
$$
The production verifier uses the right-hand side. The bound needs no
generic transversality statement about the other points of the chart.

## Checks and remaining formal steps

[SaturatedContact](../../../ArkLib/Research/ProximityGap/Frontier/SaturatedContact.lean)
works with the specialized partial polynomials and the supplied chain
congruences.
[TaylorRowSpan](../../../ArkLib/Research/ProximityGap/Frontier/TaylorRowSpan.lean)
proves propagation of row dependence under the stated Leibniz and
recurrence assumptions. The construction of the implicit chart, its
comparison with polynomial variations, and the geometric section count
are written arguments.

Run the [independent matrix tests](../../../scripts/probes/fourth_order_lists/test_saturated_contact.py)
with the following command.

    python3 -B scripts/probes/fourth_order_lists/test_saturated_contact.py

They compare the full polynomial operator with the Taylor recursion
in orders one through five. The tests cover the sharp family over both
$\mathbb F_{65537}$ and the BLS scalar field, the exceptional centre
above, and 100 further operators. At any regular centre the true
polynomial kernel gives solutions of the truncated recurrence, so a
specialized rank can only drop. Finding a centre attaining the bound
verifies the generic rank in that test case.
