# Quotients through degree three in the Paley clique estimate

For a prime $p\equiv1\bmod4$ and a Paley clique of size $n\ge6$ the [odd-jet argument](paley-clique-odd-jets.md#using-the-vertex-at-infinity-for-a-stronger-endpoint) gives $2r\ge n+6$ for $r=(p-1)/2-n(n-1)$. We show
$$
             2r\ge n+9,\qquad 2n^2-n+10\le p,\qquad
             n\le \frac{1+\sqrt{8p-79}}4 .
$$
For example this rules out $n=6$ at $p=73$. The proof below retains the quotient by the clique form when the vanishing identity has slightly too high a degree to be zero. Moving a root of the quotient to infinity makes both its derivative and a second quotient at most linear. Eliminating the quotient at the residual roots then forces a global equation.

## Notation and nonvanishing

Suppose $s=2r-n-5$ equals one, two or three. Thus $p=2n^2-n+6+s$. Use the polynomials and field constants of the [previous step](paley-clique-odd-jets.md), with $N=n+1$, $L_j=n-1+c_j$ and
$$
 K=2n/r,\quad C=-n(n+1)/(r(r-1)),\quad
 u=-3/L_2-K-C,\quad v=u(r-1)/r,\quad w=(-4/L_3-K-2C)/2,
 \qquad \lambda=2w(r-2)/(ru).
$$
We need $L_2,L_3,u,w$ and the determinant of
$$
 M=\begin{pmatrix}
 1+v/K & 2v-u+vC/K\\
 \lambda-(r-4)/r & w(r-2)/r
 \end{pmatrix}
$$
to be nonzero. Substitute $r=-n(n-1)-1/2$ in the field. For each quantity in this order take the integer numerator after cancellation. The prime factors larger than 41 of its resultant with $2n^2-n+6+s$ are as follows.

| Quantity | $s=1$ | $s=2$ | $s=3$ |
|---|---|---|---|
| $L_2$ | 193 | 337 | 463 |
| $L_3$ | 71, 227 | 13337 | 3821 |
| $u$ | 12097 | 21841 | 7433 |
| $w$ | 1033, 1667 | 389, 4649 | 101, 3539 |
| $\det M$ | 193, 12161573 | 53, 9014903 | 7980341 |

Only $p=12097$ can be $2n^2-n+6+s$ for an integer $n\ge6$ in the indicated column. At $n=78$, $r=42$, the value $3+L_2(K+C)$ is $4622$ modulo $12097$. The common root responsible for the resultant is the **other** root $5971$ of the quadratic modulo this prime. In particular $u\ne0$. This last check is necessary because divisibility of a resultant alone does not identify the root. The [exact verifier](../../../scripts/probes/probe_paley_clique_short_quotient.py) recomputes the table, tests all prime factors by trial division and checks the two root equations below.

## The two quotients

Recall that $P$ is a squarefree binary form of degree $N$ including the point at infinity, $R$ is the residual of degree $r$ coprime to $P$, and $B$ has degree cap $r-4$. Use the same symbols for their dehomogenizations. We have
$$
 RP''=K R'P'+(C R''+B)P,\qquad H=rRR''-(r-1)(R')^2 .
$$
The identities proved at all projective roots in the previous step give
$$
 \begin{aligned}
 PD=Z_2&=RB-uH/r=RB-uRR''+v(R')^2,\\
 PE=Z_3&=RB'+(\lambda-(r-4)/r)R'B-wH'/r .
 \end{aligned}                                                       \tag{1}
$$
The derivation of vanishing at the roots uses only the first three centered coefficients and the displayed nonzero denominators. It applies for all three values of $s$. Here $D$ has weight $s$ and $E$ is a polynomial in each chart. In reciprocal coordinates the transformations are
$$
 D^*(t)=t^s D(1/t),\qquad
 E^*(t)=-t^{s-2} E(1/t)+\lambda r\,t^{s-1} D(1/t).                   \tag{2}
$$
They follow by dividing the reciprocal identities for $Z_2,Z_3$ by $P^*$. Constant rescaling of the form $P$ is harmless. One can work over the algebraic closure, translating and using inversion to move any desired point to infinity. Equation (2) ensures that polynomiality in every chart is preserved, and translations preserve (1) directly.

### The identically zero case

If $D=0$ then $E_2=0$ in the [pole computation](paley-clique-residual-jets.md#the-test-at-a-pole) because $6R^2E_2=L_2 Z_2$. For $6\le n\le9$, parity, the congruence class and primality leave only $p=73,n=r=6$. There $Z=n(2n^2+1)(2n^2-2n+1)=0$ in the notation of that computation, but $V=4n^4-4n^2-3n+3\ne0$ modulo 73. The equation $V\ell=Z$ at a root is impossible.

For $n>9$ we have $0<r<n$, hence all roots of $R$ have the same multiplicity $\ell$. By (1) a simple root would give $Z_2=v(R')^2\ne0$. If $\ell\ge3$, then $4(r/\ell-1)\le 2(n+2)/3<n$, so the third and fourth pole equations contradict each other as before. For $\ell=2$ we have $3(r/2-1)\le3(n+3)/4<n$ if $s\le2$. When $s=3$, parity requires $4\mid n$, and $p=285$ at $n=12$ is composite. Thus $n>12$ and $3(r/2-1)=3(n+4)/4<n$ also in that case. The third equation and $2V-Z=0$ leave only $p=293$ by the resultants in the [previous step](paley-clique-odd-jets.md#conclusion-in-the-enlarged-range). This prime does not have the required form for any of the three values of $s$.

### A nonzero quotient

First take $s\le2$. Place a geometric root of $D$ at infinity. Then $\deg D\le s-1\le1$. Since $E^*$ in (2) is regular at zero, $\deg E\le s-2\le0$. In particular $D'$ and $E$ are constants.

A simple root of $R$ cannot be a root of $D$ by (1). At any multiple root of $R$ of multiplicity $j\ge2$, the differential equation and $P\ne0$ imply $\operatorname{ord}B\ge j-2$. Consequently $\operatorname{ord}D\ge2j-2$ by (1), including at infinity by using its local chart. As $s\le2$, only a double root is possible. It would absorb the whole zero divisor of $D$, and therefore could occur only at infinity in the chosen chart. Put $r_0=\deg R$ here. We have $r_0=r$ or $r-2$, so $r_0\ge4$. Every finite root of $R$ is simple.

At such a root, $PD=v(R')^2$ and $P'/P=-(C R''+B)/(K R')$. Differentiate the first polynomial identity of (1) **before** evaluating at the root. The result and the second identity of (1), divided by $R'$, give
$$
 M\binom{D B}{D R''}=v R'\binom{D'}{E}.                             \tag{3}
$$
Each entry has degree strictly less than $r_0$ since $\deg B\le r-4$ and $\deg D\le1$. Equation (3) therefore holds identically. Inverting the constant matrix gives $D R''=a R'$ and $D B=b R'$ for constants $a,b$.

If $D$ is constant the first equation is impossible by degrees, since $4\le r_0<p$. Otherwise translate and scale so that $D$ is proportional to $X$. In this case $R$ has full degree $r$ because a root at infinity would have to be double and would exhaust the divisor of $D$. The second equation now forces $b=0$ by degrees, hence $B=0$. In the first equation comparison of leading terms gives $X R''=(r-1)R'$. Since $r<p$, coefficient comparison leaves $R=h+a_0 X^r$ with both constants nonzero, the constant term being nonzero since $D$ and $R$ have no common finite root. Thus
$$
 H=r^2(r-1)h a_0 X^{r-2}.
$$
Now $PD=-uH/r$ implies $P$ is a constant times $X^{r-3}$, contradicting squarefreeness since $r\ge6$. This excludes the first two cases.

### A cubic quotient

Now $s=3$, so $2r=n+8$. Since $r$ is even, $4\mid n$. The values at $n=8,12$ are $p=129,285$, both composite. Hence $n\ge16$ and $r\ge12$.

Suppose first that $R$ has a multiple root. The local estimate $\operatorname{ord}D\ge2j-2$ proved above allows only one such root, necessarily double. Move it to infinity. Then $r_0=\deg R=r-2$ and $\deg D\le1$. Moreover $E^*(0)=0$ because $R^*$ has a double zero there, so each summand of $Z_3^*$ vanishes and $P^*(0)\ne0$. In (2) the term $t^2D(1/t)$ vanishes at zero. Thus $E$ is constant. All finite roots of $R$ are simple. As above, (3) holds identically, giving $D R''=a R'$ and $D B=b R'$ with constant $a,b$. A constant $D$ is impossible by degrees. Translate so $D$ is proportional to $X$. Then
$$
      R=h+a_0 X^{r_0},\qquad X^{r_0-2}\mid B
$$
by coefficient comparison in the first equation and division in the second. Thus $X^{r_0-2}$ divides both $RB$ and $H$, even though the coefficient in $H$ is still $r$. Equation (1) gives $X^{r_0-3}\mid P$, contradicting squarefreeness.

Suppose instead that $R$ is squarefree. Place any root of $D$ at infinity. It is not a root of $R$, so $\deg R=r$. Now $\deg D\le2$ and $\deg E\le1$ by (2). Define
$$
             \binom{\ell}{a}=vM^{-1}\binom{D'}{E}.
$$
Both entries have degree at most one. At every root of $R$, (3) says $DB=\ell R'$ and $D R''=a R'$. Thus $\ell R''-a B$ vanishes at all $r$ roots and has degree at most $r-1$. It vanishes identically. Since $\deg R''=r-2$ and $\deg(a B)\le r-3$, we must have $\ell=0$. Hence $DB$ vanishes at all $r$ roots while $\deg(DB)\le r-2$, forcing $B=0$.

By (1) every finite root of $P$ is now a common zero of $H$ and $H'$. There are at least $n$ such roots, all distinct. But $H$ is nonzero at each simple root of $R$ and has degree at most $2r-4=n+4<2n$. This final contradiction proves the bound.

## Scope

This is a written argument supported by symbolic checks. In particular the change of chart and the degree comparison in (3) are not yet formalized. For $s\ge4$ the elimination at simple roots can have degree $r$ or higher, so the same zero count no longer suffices.

~~~sh
uv run --no-project --with sympy python scripts/probes/probe_paley_clique_short_quotient.py
~~~
