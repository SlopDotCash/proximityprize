# When the rank-one Paley bound is sharp

Let $p$ be prime and $r\ge2$ divide $p-1$. Write $d=(p-1)/r$. Take disjoint projective sets $A,B$ over $\mathbb F_p$ of sizes $a=m+1,\ b=n+1$, with $3\le m\le n$. Suppose the matrix
$$
                  ([v,u]^d)_{u\in A,v\in B}
$$
has rank one, where brackets are determinants of projective lifts. Changing lifts or applying a common projectivity just scales rows and columns. For $r=2$ this means that vertex signs make the rectangle constant. It also describes the case of maximal contacts on [one fixed fiber](paley-jet-companion.md#a-remaining-question-on-one-fiber) when $a$ is even.

**Quadratic result.** Except for $p=73,\ m=5,\ n=7$,
$$
                         (a-1)(b-1)\le (p-5)/2.                      \tag{1}
$$
At the exception equality in the weaker bound $(p-3)/2$ occurs.

**All character orders.** For $r\ge2$ one has $mn\le d-2$ except in exactly three cases. Equality $mn=d-1$ occurs for $(p,r,m,n)=(41,4,3,3),(61,6,3,3),(73,2,5,7)$. The [uniform argument](#all-character-orders-at-once) uses one more derivative of the Hessian quotient. The interpolation and uniform classification are written mathematics with an exact finite computation.

To translate to shifted products, send a point of $A$ to infinity and a point of $B$ to zero. The row at infinity is constant. Dividing each finite row by its entry in column zero now gives
$$
                    (1-uv)^d=1\qquad(u\in U,\ v\in V),
$$
where $U$ consists of the inverses of the finite source labels and $V$ of the nonzero target labels. Conversely any such nonzero sets $U,V$ of sizes $m,n$ give a rank-one rectangle. [Kim, Yip and Yoo, Theorem 1.1](https://arxiv.org/pdf/2309.09124#page=2) gives $mn\le d-1$ for this shifted product. The question here is when the last unit can be removed.

## Two interpolation polynomials

The reason to use both orientations is that at equality each interpolation polynomial is a pure power of the opposite locator. Its next coefficient constrains one locator at the roots of the other. The two resulting constraints combine into a polynomial identity on the entire line.

The ratio of any two rows before taking $d$th powers is a projectivity. Constancy after taking powers gives $b\le d$, and likewise $a\le d$. Thus there is a chart making both sets finite. Write
$$
          P(X)=\prod_{u\in A}(X-u),\qquad Q(X)=\prod_{v\in B}(X-v).
$$
Choose nonzero row weights $w_u$ such that $w_u(v-u)^d$ is independent of $u$ at every $v\in B$. Consider
$$
                    H(X)=\sum_{u\in A}\frac{w_u(X-u)^{d+m-1}}{P'(u)}.
$$
Here $m\le d-1$ and $d+m-1<p$, so the top $m+1$ coefficients give a nonsingular Vandermonde system up to nonzero factors. In particular $H\ne0$.

At $v\in B$ the first $m$ coefficients vanish by Lagrange interpolation on $A$, since the corresponding powers of $v-u$ after removing $(v-u)^d$ are $m-1,\ldots,0$. At order $m$ the partial fraction sum $\sum_u 1/((v-u)P'(u))=1/P(v)$ is nonzero. This gives $m(n+1)\le d+m-1$.

Suppose henceforth $mn=d-1$, so $p=rmn+r+1$. Necessarily $H$ is a nonzero scalar multiple of $Q^m$, and the reversed construction gives a multiple of $P^n$. For $1\le j\le5$, comparison at order $m+j$ divided by the coefficient at order $m$ gives
$$
 [z^j]\left(\frac{Q(v+z)}{zQ'(v)}\right)^m
     = c_j(m)[z^j]\frac{P(v)}{P(v+z)},\qquad
 c_j(m)=\frac{(1+1/r)_j}{(m+1)_j}.                                  \tag{2}
$$
Here $(t)_j$ is the rising factorial. Indeed the binomial ratio is $\prod_{i=1}^j(d-i)/(m+i)=(-1)^j c_j(m)$ in the field. The other $(-1)^j$ comes from expanding $1/P(v+z)$ by partial fractions. All denominators are units by the formula for $p$.

As $mn=-(1+1/r)$ in the field, (2) at $j=1$ and its reverse imply
$$
            a m P Q''-2mnP'Q'+b n QP''=0.                              \tag{3}
$$
The left side has degree at most $a+b-2$ and vanishes at every root of both locators.

## Centering at a root

At a fixed root $v$ of $Q$, use $X=v+z/(1+t z)$ and multiply each locator by the corresponding power of $1+t z$. Divide the transformed $P$ by $P(v)$ and the transformed $Q$ by $Q'(v)$. Their constant and linear normalizations at zero are then $P(0)=Q'(0)=1$, $Q(0)=0$. Choose $t$ so that $P'(0)=0$, possible since its coefficient of $t$ is $a$.

Equations (2) and (3) still hold even if the chosen chart moves a site to infinity. Indeed they hold for every $t$ avoiding this event by repeating the rank-one construction in that chart. For (2) the coefficient of order $j$ is polynomial in $t$ of degree at most $j$. For (3) each coefficient is polynomial in $t$ of degree at most $a+b$. There are at least $p-(a+b-1)>a+b$ admissible values since $m,n\ge3$ and $p=rmn+r+1$. Interpolation proves the identities at the chosen $t$ as well.

Suppose the coefficients of $P$ of orders $1,\ldots,j-1$ vanish, for $2\le j\le5$. Then by (2) and $m\ne0$ the two expansions have the form
$$
         P=1+u z^j+O(z^{j+1}),\qquad Q=z+v_1 z^{j+1}+O(z^{j+2}).
$$
The order $j$ equation gives $mv_1=-c_j(m)u$. Equation (3) at order $j-1$ now yields
$$
  \big(n((j-1)(n+1)-2m)-(m+1)(j+1)c_j(m)\big)u=0.                   \tag{4}
$$
Substitute $n=-(r+1)/(rm)$ and clear denominators. If the coefficient $u$ is nonzero then $F_j(m)=0$, where
$$
\begin{split}
 F_j(X)={}& r^{j-2}\big((j-1)(r+1)-(j-1)rX+2rX^2\big)
                       \prod_{i=2}^j(X+i)\\
           &-(j+1)X^2\prod_{i=2}^j(ir+1).
\end{split}                                                          \tag{5}
$$
The analogous reverse obstruction is $F_j(n)=0$.

## How many coefficients are needed?

One has $F_2(X)=(X-1)(2rX^2-(r+3)X-2(r+1))$. Vanishing at either size would give
$$
                           2r(m+n)\equiv r+3\pmod p .
$$
The positive difference $2r(m+n)-(r+3)$ is strictly below $2p$, so must equal $p$. This gives $r(2m+2n-mn-2)=4$. The integer in parentheses is $2-(m-2)(n-2)$, hence positive only for $m=n=3$, leaving $r=4,p=41$.

Outside this case the centered quadratic coefficient vanishes at every opposite root on both sides. Consider
$$
                         H_P=aPP''-(a-1)(P')^2.
$$
It is nonzero by evaluation at a simple root, and its degree is at most $2a-4$ by cancellation of the top two coefficients. Under the centering substitution its transform is $(1+tz)^{2a-4}H_P(X)/P(v)^2$, directly by differentiation. Thus vanishing of the centered coefficients through order $j$ at each opposite root gives $Q^{j-1}\mid H_P$.

Consequently $b\le2a-4$. If $F_3(m)\ne0$, then $2b\le2a-4$, impossible. If all of $F_3(n),F_4(n),F_5(n)$ were nonzero, the reverse argument would give $4a\le2b-4$, also impossible. We have proved
$$
             F_3(m)=0,\qquad F_j(n)=0\text{ for some }j\in\{3,4,5\}.    \tag{6}
$$

## The quadratic exception

Define $F_j^*(X)=(rX)^{j+1}F_j(-(r+1)/(rX))$. At $r=2$,
$$
      F_3(X)=4(X-2)C(X),\qquad C(X)=2X^3+12X^2-6X-9.                 \tag{7}
$$
The dual polynomials for $j=3,4,5$ are respectively $72L_3,216L_4,288L_5$, with
$$
\begin{aligned}
 L_3(X)&=16X^4-4X^3-60X^2-24X+9,\\
 L_4(X)&=128X^5-80X^4-497X^3-118X^2+90X-18,\\
 L_5(X)&=2560X^6-2368X^5-9995X^4-1296X^3+1656X^2-648X+81.
\end{aligned}                                                        \tag{8}
$$
All the discarded factors are units at the eligible sizes. Thus $C(m)=L_j(m)=0$ in $\mathbb F_p$ for some $j$. The [Lean certificates](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRankOneEquality.lean) express $945$, $3706771005$ and $27185216314095$ as integral polynomial combinations of $C$ and the respective $L_j$. Since $p>7$ this leaves $31,59,73,17911,194179$. The conditions $m\ge3$, $2m^2+3\le p$, $m\mid(p-3)/2$, $C(m)=0\bmod p$ leave only $(p,m,n)=(73,5,7)$. Lean checks this elimination from the cleared equations.

The following sets attain all three exceptional cases. Direct powering verifies $(1-uv)^d=1$ on every pair.

| $p$ | $r$ | $U$ | $V$ |
|---|---|---|---|
| 73 | 2 | $1,31,40,45,53$ | $2,3,20,28,47,55,72$ |
| 61 | 6 | $1,48,57$ | $2,10,28$ |
| 41 | 4 | $1,12,13$ | $2,5,38$ |

## All character orders at once

One more constraint on the *same* side allows us to eliminate $r$ from the calculation altogether. With $1+1/r=-mn$ in the field, set
$$
 K_j(m,n)=((j-1)(n+1)-2m)(m+2)_{j-1}+(j+1)m(1-mn)_{j-1}.
$$
The coefficient of $u$ in (4) is $nK_j(m,n)/(m+2)_{j-1}$. Hence outside the $p=41$ case, $K_3(m,n)=0$ and $K_j(n,m)=0$ for some $j\in\{3,4,5\}$. We also know $Q\mid H_P$. Put
$$
             W=H_P/Q,\qquad w=2a-4-b=2m-n-3.
$$
Here $0\le w<a$ and $W$ has degree at most $w$.

**Extra constraint.** Either $w=0$ or $K_4(m,n)K_5(m,n)=0$ in the field.

Suppose both factors are nonzero. At each centered root of $Q$, the first possible positive powers in $P$ and $Q/z$ have degree three. Hence in degrees four and five there are no products of positive-degree coefficients in (2). For (3) the corresponding comparisons are at orders three and four. A product of two nonconstant corrections there first contributes at order five, since the two differentiations remove two powers and $Q$ has a leading factor $z$. Thus (4) still applies in both comparisons despite the possible cubic coefficient. It follows that
$$
            P=1+u_3 z^3+O(z^6),\qquad Q=z+v_3z^4+O(z^7).
$$
In this chart $H_P=6au_3 z+O(z^4)$, so $W=6au_3+O(z^3)$, with the normalization induced by the locators. Therefore
$$
                              J=aPW'-wP'W
$$
vanishes to order at least two there. This conclusion is independent of the chart. Indeed $W$ transforms up to constant as $(1+tz)^wW(X)$ by the Hessian transformation. Substitution in $J$ cancels the two terms differentiating the powers of $1+tz$, leaving a unit times $J(X)$ at zero.

Hence $Q^2\mid J$ while $\deg J\le a+w<2b$, so $J=0$. If $w>0$, its value at every simple root of $P$ now forces $W$ to vanish there, impossible since $W$ is nonzero and $\deg W<a$. This proves the extra constraint. The [Lean bracket lemma](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRankOneEquality.lean) verifies the implication from double contacts to zero weight. In particular this argument never assumes the roots of $H_P$ or $H_Q$ at opposite sites are simple.

## Nine integer eliminations

Write
$$
 f=K_3(m,n)/2=2m^3n^2-m^3-5m^2n-4m^2+5mn+3m+6n+6,\qquad k=K_j(n,m).
$$
For $i=0$ substitute $n=2m-3$ into $f,k$ to obtain $L,T$ and set $C_0=\lvert\operatorname{Res}_m(L,T)\rvert$. For $i=4,5$ let $g=K_i(m,n)$ and compute
$$
\begin{aligned}
 L &= \operatorname{strip}\big(\operatorname{Res}_n(f,g)\big),\\
 T &= \operatorname{Res}_n(f,k),\qquad V=\operatorname{Res}_n(g,k),\\
 C_0 &= \gcd\big(\operatorname{Res}_m(L,T),\operatorname{Res}_m(L,V)\big).
\end{aligned}
$$
Here `strip` removes all factors $m-1,m,m+1,m+2,m+3$. These are units at eligible sizes since $m\ge3$ and $p\ge2m^2+3$. A solution requires $p\mid C_0$ and $L(m)=T(m)=0\bmod p$. Specialization can lower degrees but cannot invalidate the necessary zero of the Sylvester determinant, since evaluation at a common root annihilates its rows.

The [integer verifier](../../../scripts/probes/probe_paley_rank_one_equality.py) computes the resultants by fraction-free elimination. For the first elimination it interpolates the integer coefficients in $m$ by forward differences. The degree bounds in $m$ for $L$ before stripping, $T$, and $V$ are respectively $5i-1$, $5j+1$, and $2ij+2$. These follow by counting rows of each polynomial in the Sylvester matrices, using bidegrees at most $(3,2),(i+1,i-1),(j-1,j)$ for $f,g,k$. For $i=0$ the two bounds are $5,2j-1$. The verifier divides out every listed prime and those below 23, checks the remaining factor is one, and tests all eligible $m$ for common zeros. The prime is at least 23 since $p\ge21$.

| $i$ | $j$ | Prime divisors of $C_0$ at least 23 | Surviving $(p,m)$ |
|---|---|---|---|
| 0 | 3 | 47, 61 | $(61,3)$ |
| 0 | 4 | 73, 80749 | $(73,5)$ |
| 0 | 5 | 3613, 719801 | none |
| 4 | 3 | 23, 359, 11813 | none |
| 4 | 4 | 23, 359, 33361553 | none |
| 4 | 5 | 443, 6596467, 466986071 | none |
| 5 | 3 | 47, 2437, 652699 | none |
| 5 | 4 | 29, 2053, 323549, 481021, 88186247 | none |
| 5 | 5 | 47, 2437, 93083, 3820109, 42627281 | none |

Both survivors have $n=2m-3$. Recovering $r=(p-1)/(mn+1)$ gives $6$ and $2$ respectively. The earlier second-order exception gives $r=4$. This completes the classification. The uniform elimination is an exact finite computation outside Lean.

## Independent fixed-order check

For $j=3,4,5$ put $e_3=2$, $e_4=e_5=1$, and $\epsilon_3=\epsilon_4=1$, $\epsilon_5=-1$. Use the ordinary Sylvester resultant, with the first block formed from $F_3$. Set
$$
 T_j(r)=\frac{\epsilon_j\operatorname{Res}_X(F_3,F_j^*)}
              {r^{4j}(r+1)^{j+6}(3r+1)^{e_j}}.
$$
Then each $T_j$ takes nonzero integer values for integer $r\ge2$. By (6) equality outside the order-four case requires
$$
                             p\mid T_j(r)\quad\text{for some }j.      \tag{9}
$$
Indeed the two polynomials have the common root $m$ modulo $p$ and the denominator is prime to $p$ by $p=rmn+r+1$.

Here is a reproducible certificate for the assertion about $T_j$. In (5) the coefficients have degree at most $j-1$ in $r$. For $F_j^*$ that degree is at most $2j$. The Sylvester matrix has $j+1$ rows of the first polynomial and four of the second, so the numerator degree is at most $10j+2$. The [exact arithmetic verifier](../../../scripts/probes/probe_paley_rank_one_equality.py) evaluates the quotient at $10j+3$ consecutive integers starting at 100. All divisions are exact. With $\Delta f(t)=f(t+1)-f(t)$ the forward differences at 100 have the following bounds.

| $j$ | Last nonzero order $s$ | Signs at orders $0,\ldots,s$ | Upper bound for their sum and for each $\lvert T_j(r)\rvert$ at $2\le r<100$ |
|---|---|---|---|
| 3 | 9 | positive | $10^{24}$ |
| 4 | 15 | positive | $10^{40}$ |
| 5 | 20 | positive | $10^{56}$ |

The resulting polynomial $\sum_{i=0}^s\Delta^i T_j(100)\binom{r-100}{i}$ times the stated denominator has degree at most $10j+2$. It agrees with the numerator at all $10j+3$ arguments, so the identity holds over the rationals. This certifies integrality on integers and strict positivity at $r\ge100$. The verifier independently checks nonvanishing at the remaining 98 orders and agreement with the polynomial there. Bounding each binomial at $r\ge100$ by $r^{20}$ proves the claimed coarse bound.

The two interpolation arguments, Hessian step and higher-order result are written mathematics with exact computations. The conclusion concerns rank one. With even a single disagreeing sign the initial order-$m$ cancellations need not persist, so this does not supply unrestricted discrepancy.
