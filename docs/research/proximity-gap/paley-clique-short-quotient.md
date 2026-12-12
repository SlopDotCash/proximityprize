# Linear and quadratic quotients in the Paley clique estimate

For a prime $p\equiv1\bmod4$ and a Paley clique of size $n\ge6$ the [odd-jet argument](paley-clique-odd-jets.md#using-the-vertex-at-infinity-for-a-stronger-endpoint) gives $2r\ge n+6$ for $r=(p-1)/2-n(n-1)$. We show
$$
             2r\ge n+8,\qquad 2n^2-n+9\le p,\qquad
             n\le \frac{1+\sqrt{8p-71}}4 .
$$
For example this rules out $n=6$ at $p=73$. The proof below retains the quotient by the clique form when the vanishing identity has slightly too high a degree to be zero. Moving a root of the quotient to infinity makes both its derivative and a second quotient constant. Two linear equations at the residual roots then determine the shape of the residual itself.

## Notation and nonvanishing

Suppose $s=2r-n-5$ equals one or two. Thus $p=2n^2-n+6+s$. Use the polynomials and field constants of the [previous step](paley-clique-odd-jets.md), with $N=n+1$, $L_j=n-1+c_j$ and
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

| Quantity | $s=1$ | $s=2$ |
|---|---|---|
| $L_2$ | 193 | 337 |
| $L_3$ | 71, 227 | 13337 |
| $u$ | 12097 | 21841 |
| $w$ | 1033, 1667 | 389, 4649 |
| $\det M$ | 193, 12161573 | 53, 9014903 |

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
The derivation of vanishing at the roots uses only the first three centered coefficients and the displayed nonzero denominators. It applies for either $s$. Here $D$ has weight $s$ and $E$ is a polynomial in each chart. In reciprocal coordinates the transformations are
$$
 D^*(t)=t^s D(1/t),\qquad
 E^*(t)=-t^{s-2} E(1/t)+\lambda r\,t^{s-1} D(1/t).                   \tag{2}
$$
They follow by dividing the reciprocal identities for $Z_2,Z_3$ by $P^*$. Constant rescaling of the form $P$ is harmless. One can work over the algebraic closure, translating and using inversion to move any desired point to infinity. Equation (2) ensures that polynomiality in every chart is preserved, and translations preserve (1) directly.

### The identically zero case

If $D=0$ then $E_2=0$ in the [pole computation](paley-clique-residual-jets.md#the-test-at-a-pole) because $6R^2E_2=L_2 Z_2$. For $6\le n\le9$, parity, the congruence class and primality leave only $p=73,n=r=6$. There $Z=n(2n^2+1)(2n^2-2n+1)=0$ in the notation of that computation, but $V=4n^4-4n^2-3n+3\ne0$ modulo 73. The equation $V\ell=Z$ at a root is impossible.

For $n>9$ we have $0<r<n$, hence all roots of $R$ have the same multiplicity $\ell$. By (1) a simple root would give $Z_2=v(R')^2\ne0$. If $\ell\ge3$, then $4(r/\ell-1)\le 2(n+1)/3<n$, so the third and fourth pole equations contradict each other as before. For $\ell=2$ we have $3(r/2-1)\le3(n+3)/4<n$. The third equation and $2V-Z=0$ leave only $p=293$ by the resultants in the [previous step](paley-clique-odd-jets.md#conclusion-in-the-enlarged-range). This prime does not have the required form for $s=1,2$.

### A nonzero quotient

Place a geometric root of $D$ at infinity. Then $\deg D\le s-1\le1$. Since $E^*$ in (2) is regular at zero, $\deg E\le s-2\le0$. In particular $D'$ and $E$ are constants.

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
Now $PD=-uH/r$ implies $P$ is a constant times $X^{r-3}$, contradicting squarefreeness since $r\ge6$. This proves the bound.

## Scope

This is a written argument supported by symbolic checks. In particular the change of chart and the degree comparison in (3) are not yet formalized. If $s$ is larger, $D'$ and $E$ may cease to be constant and the degree comparison no longer works as stated.

~~~sh
uv run --no-project --with sympy python scripts/probes/probe_paley_clique_short_quotient.py
~~~
