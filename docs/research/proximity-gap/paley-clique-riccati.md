# A growing residual improvement for prime Paley cliques

Let $p\equiv1\bmod4$ be prime and let $n\ge6$ be the size of a clique. Write
$$
   r=(p-1)/2-n(n-1),\qquad s=2r-n-5,\qquad p=2n^2-n+6+s.
$$
The [short quotient calculation](paley-clique-short-quotient.md) shows $s\ge4$. Here we give a written argument that for all sufficiently large $p$,
$$
                   5s\ge n+5,\qquad 5p\ge10n^2-4n+35.
$$
Thus $n\le\sqrt{p/2}+1/5+O(p^{-1/2})$. The leading square-root scale is unchanged. The proof uses exact clique signs and does not prove unrestricted signed discrepancy.

First we obtain the bound outside $O(\sqrt X)$ exceptional primes up to $X$. A shorter congruence argument gives $s\gg p^{1/6}$ uniformly. Then [three exceptional equations](#three-exceptional-equations) finish the uniform linear gain in $n$.

## Why a logarithmic derivative helps

The previous argument interpolated at the roots of $R$ and ran out of degree at the next quotient. Keep the two interpolation remainders instead. They give a first-order differential equation for $Y=R'/R$ with coefficients of small degree. Both quotient equations can now be tested as polynomial identities in a **free variable** in place of $Y$. The reason is that $Y$ has too many poles to solve a nontrivial low-height polynomial equation. Varying the free variable at the actual solution detects the possible residues of the new differential equation. The sum of these residues would have to be much larger than their total local budget.

We prove that if $5s<n+5$, equivalently $3s<r$, then $p$ divides a fixed nonzero polynomial in $n$ with irreducible factors of degree at most ten. Throughout the differential argument exclude the fixed factors specified in the [arithmetic check](#the-arithmetic-check) and finitely many constant primes. All reductions of rational numbers and polynomials are in characteristic $p$. Arguments with roots are over the algebraic closure.

## The two differential equations

Use the notation and identities of the [two quotients](paley-clique-short-quotient.md#the-two-quotients). Write $\eta=2w(r-2)/(ru)-(r-4)/r$ and $\tau=(r-1)/r$, so $v=u\tau$. The three identities we use are
$$
 \begin{aligned}
 RP''&=K R'P'+(C R''+B)P,\\
 PD&=RB-u(RR''-\tau R'^2),\\
 PE&=RB'+\eta R'B-w(RR''-\tau R'^2)'.
 \end{aligned}                                                           \tag{1}
$$
These hold also for the present range of $s$. Indeed their derivation in the [odd coefficient argument](paley-clique-odd-jets.md#an-extra-root-for-the-coefficient-identities) uses the centered coefficients through degree three, divisibility at the $n+1$ projective sites and the nonzero denominators, before any comparison of quotient degrees. Here $3s<r$ ensures $r<n$ for $n$ large. The projective degrees of $P,R,B,D$ are $n+1,r,r-4,s$, respectively. The reciprocal law is
$$
     E^*(t)=-t^{s-2}E(1/t)+(\eta+(r-4)/r)r\,t^{s-1}D(1/t).             \tag{2}
$$
In particular $\deg E\le s-1$. The forms $P,R$ are coprime, and $P$ is squarefree.

At a root of $R$ of order $j\ge2$, the first equation gives $\operatorname{ord} B\ge j-2$, so $\operatorname{ord}D\ge2j-2$ and $\operatorname{ord}E\ge2j-3$. In a local coordinate $t$ let $Y=R'/R=j/t+O(1)$. The leading coefficients of $B/R$ and $(RR''-\tau R'^2)/R^2$ at $t^{-2}$ are
$$
                  b=-Cj(j-1),\qquad c=j(j-1)-\tau j^2.
$$
The coefficients at $t^{-2}$ in $PD/R^2$ and at $t^{-3}$ in $PE/R^2$ are therefore
$$
                f=b-uc,\qquad e_0=(j-2+\eta j)b-w(2j-2)c.              \tag{3}
$$
They cannot both vanish at any nonzero $j$ by the arithmetic check.

If $D=0$ identically, every root of $R$ is multiple, since a simple root gives $PD=vR'^2\ne0$. Choose a chart with $R$ of full degree. The sum of the orders forced on $E$ is at least $2r-3r/2=r/2>s-1$. Thus $E=0$ too, contradicting (3). From now on choose a chart with $D,R$ of full degree, possible by (2) and the transformation laws. In particular all their roots are finite.

## A differential equation with short coefficients

Put
$$
 M=\begin{pmatrix}1+v/K&2v-u+vC/K\\ \eta&w(r-2)/r\end{pmatrix},
 \qquad
 \binom{\lambda}{\alpha}=v M^{-1}\binom{\Delta}{E/D},
 \qquad \Delta=D'/D .
$$
At every simple root of $R$, $D\ne0$ and [the two root equations](paley-clique-short-quotient.md#a-nonzero-quotient) give $B=\lambda R'$ and $R''=\alpha R'$. At a multiple root of order $j$, both $D\alpha$ and $D\lambda$ vanish to order at least $2j-3$. Hence $D R''-(D\alpha)R'$ and $DB-(D\lambda)R'$ are divisible by $R$ there too, since $3j-4\ge j$. Define
$$
         R''/R=\alpha Y+\beta,\qquad B/R=\lambda Y+\mu.
$$
Then $D\alpha,D\lambda$ are polynomials of degree at most $s-1$, and $D\beta,D\mu$ are polynomials of degree at most $s-2$. The first matrix row reads
$$
          \Delta=c_1\lambda+c_2\alpha,\qquad
          c_1=1/v+1/K,\quad c_2=s/(2(r-1)).                            \tag{4}
$$
At infinity $\Delta=s/X+O(X^{-2})$ and $E/D=(\eta+(r-4)/r)r/X+O(X^{-2})$ by (2). The unique solution of the two leading equations is
$$
                 \alpha=2(r-1)/X+O(X^{-2}),\qquad\lambda=O(X^{-2}).    \tag{5}
$$

Use the derivation $\partial$ on rational functions of $X$ and a formal $y$, given by ordinary differentiation in $X$ and
$$
            \partial y=\alpha y+\beta-y^2.
$$
Evaluation at $y=Y$ commutes with differentiation. Put
$$
 \begin{aligned}
  L&=\lambda y+\mu,\quad T=\alpha y+\beta-\tau y^2,\quad F=L-uT,\\
  J&=C(\alpha y+\beta)+L,\qquad \mathcal A G=\partial G+(2y-\Delta)G .
 \end{aligned}
$$
Since $P=(R^2/D)F(Y)$, the first and third equations of (1) give at $y=Y$
$$
 \begin{aligned}
  0&=\mathcal A^2 F-K y\mathcal A F-J F,\\
  0&=\partial L+(1+\eta)yL-w(\partial T+2yT)-(E/D)F.                  \tag{6}
 \end{aligned}
$$
In fact (6) holds identically in $y$. Clear both polynomials by $D^3$. Their coefficients are polynomials of degree at most $3s$. Indeed the coefficients of $F$ have denominator $D$ and numerators of degree at most $s$. Each application of $\partial$ or $\mathcal A$ increases the denominator exponent by at most one with at most $s$ additional numerator degrees, by the quotient rule.

At any multiple root of $R$ of order $j$, let $m=\operatorname{ord} D\ge2j-2$ and $l=m-2j+3\ge1$. The functions $\alpha,\lambda,\Delta,E/D$ have pole order at most $l$ by (3), and $\beta,\mu$ at most $l+1$ by their defining identities. Give the first four functions weight one, the last two weight two, and $y$ weight one. An ordinary derivative raises weight by one. Every monomial of a coefficient in (6) has weight at most four and at most three function factors, counting each differentiated factor once. Indeed $F,L,T$ start with at most one such factor per term, and each application of a differential operator or multiplication by $J$ adds at most one. A factor of weight $i$ has pole order at most $l+i-1$. The pole order of each coefficient is therefore at most $3(l-1)+4$. After clearing, the order of vanishing there is at least
$$
                 3m-3l-1=6j-10\ge j.
$$
At each simple root $Y$ has a pole. The leading nonzero coefficient in $y$ of a cleared polynomial vanishing at $Y$ must vanish at every such pole, by multiplying by the inverse of the highest power of $Y$. Including the multiple roots gives at least $r>3s$ zeros with multiplicity, impossible by degree. This proves the assertion.

## No higher poles

We show $\alpha,\lambda,E/D$ have at most simple poles. It suffices by (4) and the second matrix row to treat $\alpha$. To use (6) near any root of $D$, put
$$
 y=Y+z,\quad \partial z=Hz-z^2,\quad H=\alpha-2Y,\quad
 \frac{R^2}D F(Y+z)=P+Uz+Vz^2,
$$
where
$$
 U=\frac{R^2}D(2vY+\lambda-u\alpha),\qquad V=vR^2/D .
$$
After multiplication by $R^2/D$, the first equation in (6) acts on $P+Uz+Vz^2$ by
$$
     (\partial+2z)^2-K(Y+z)(\partial+2z)-J(Y)-(C\alpha+\lambda)z.
$$
The coefficient of $z$ is
$$
 U''+(2H-KY)U'+(H'+H^2-KYH-J(Y))U+
     (4-K)P'+(2H-2KY-C\alpha-\lambda)P=0 .                          \tag{7}
$$
Here $J(Y)=P''/P-KYP'/P$ has at most simple poles by coprimality and squarefreeness. If $\alpha$ has pole order $l>1$, then $2vY+\lambda-u\alpha$ has that same pole order by (4) and $u+c_2/c_1\ne0$. At the point in question $\operatorname{ord}(R^2/D)\le2$, also when $R$ does not vanish. Hence $H^2U$ has order at most $2-3l<-l$. Every other term involving $U$ has strictly higher order than $H^2U$, and the remaining terms have order at least $-l$. This contradicts (7).

## Excluding multiple roots of the residual

If $R$ has a root of order $j\ge2$, put $m=\operatorname{ord}D$. If $m>2j-2$ then $f=0$ and also $e_0=0$ by the simple-pole bound for $E/D$, contrary to (3). Hence $m=2j-2$.

Write $A,L_0,E_0$ for the residues of $\alpha,\lambda,E/D$, respectively. They obey
$$
   L_0=(2j-2-c_2 A)/c_1,\qquad
   E_0=(\eta L_0+w(r-2)A/r)/v.
$$
In (6) use $y=Y+z/t$ at this root, now with the **scaled** variable $z=t(y-Y)$. Put $q=A+1-2j$, so $t\partial z=qz-z^2+O(t)z$. The leading polynomials in $t^2 L,t^2 T,t^2 F$ are
$$
 b+L_0 z,\qquad c+(A-2\tau j)z-\tau z^2,\qquad
 f+g z+v z^2,\quad g=L_0-uA+2vj.
$$
For a term $t^{-2-i}G(z)$ the leading action of $\mathcal A$ gives $t^{-3-i}$ times
$$
        (qz-z^2)G'(z)+(2z-i)G(z),
$$
since $m=2j-2$. Thus $t^3\mathcal A F$ has constant term in $t$ equal to $h z+i_2 z^2$ where $h=qg+2f,\ i_2=2qv+g$. The coefficients of $z,z^2$ at $t^{-4}$ in the first identity and of $1,z$ at $t^{-3}$ in the second are now
$$
 \begin{aligned}
    P_1&=h(q-1-Kj)-(CA+L_0)f,\\
    P_2&=i_2(2q-1-Kj)+(1-K)h-(CA+L_0)g,\\
    Q_0&=e_0-E_0 f,\\
    Q_1&=(q+j-2+\eta j)L_0+(1+\eta)b
           -w((q+2j-2)(A-2\tau j)+2c)-E_0g .
 \end{aligned}                                                         \tag{8}
$$
All must vanish. The arithmetic check below rules this out for $j\ne0,1$. We conclude that $R$ is squarefree.

## The residue budget

Now every root of $D$ is disjoint from $R$. At such a root of order $m\ge1$ write $A$ for the residue of $\alpha$. Both $U$ and $V$ in (7) are defined using the unscaled variable. Here $Y$ is regular and $V$ has order $-m$.

If $U$ has order $-m-1$, taking the coefficient of order $-m-3$ in (7) gives
$$
                         (A-m-1)(A-m-2)=0.
$$
Otherwise $U$ has order at least $-m$. In the coefficient of $z^2$ of the same operator, the terms containing $V$ are
$$
        V''+(4H-KY)V'+(2H'+4H^2-2KYH-J(Y))V.
$$
The other terms are $(2-K)U'+((3-K)H-KY-C\alpha-\lambda)U+(2-2K)P$ and have order at least $-m-1$. Taking the coefficient of order $-m-2$ gives
$$
                         (2A-m)(2A-m-1)=0.
$$
Thus every $2A$ is represented by a positive integer at most $2m+4$. Their sum is at most $6s$. But partial fractions and (5) give $\sum 2A=4(r-1)$ in the field. Since $6s<4(r-1)<p$ in our range, this is impossible.

## The arithmetic check

Here is a reproducible specification of the excluded factors. Substitute $r=-n(n-1)-1/2$ in the field and use the constants of the [short quotient argument](paley-clique-short-quotient.md#notation-and-nonvanishing). Exclude the zeros of the denominators used and the zeros of $r,K,C,L_2,L_3,\tau,u,v,c_1,u+c_2/c_1,\det M$. The value $w$ may be zero, since (1)–(8) use no division by it. For (3) exclude the zeros of the resultant in $j$ of the cleared numerators of $f/j,e_0/j$. For (8) proceed as follows.

1. Clear the denominators of $P_1,P_2,Q_0,Q_1$, which depend only on $n$. For each of $P_1,P_2,Q_1$ take its resultant in $A$ with $Q_0$.
2. In each resultant discard powers of $j,j-1$ and put all factors depending only on $n$ into the exclusions. The three remaining polynomials $U_1,U_2,U_3$ have degrees $5,3,3$ in $j$.
3. Both $\operatorname{Res}_j(U_1,U_2)$ and $\operatorname{Res}_j(U_2,U_3)$ must vanish modulo $p$. Exclude the factors of their polynomial gcd in $\mathbb Q[n]$, using primitive integer representatives. This suffices outside finitely many constant primes by clearing denominators in a Bézout identity for the gcd. Integer contents discarded in the other steps likewise cost only finitely many primes.

The [exact verifier](../../../scripts/probes/probe_paley_clique_riccati.py) obtains the following exclusions, grouped by degree. It also checks the four coefficients in (8) directly from the leading operators.

| Degree | Factors |
|---|---|
| 1 | $n,\ n+1,\ n+2,\ 2n-1$ |
| 2 | $2n^2+1,\ 2n^2-2n+1,\ 2n^2-2n+3$ |
| 3 | $10n^3-7n+6,\ 4n^3-4n+3$ |
| 4 | $4n^4+8n^3-4n^2+n+3,\ 6n^4-8n^3+8n-3$ |
| 4 | $8n^4+16n^3-8n^2-16n+15,\ 8n^4-8n^3-8n^2-4n+3$ |
| 5 | $4n^5-8n^4+4n^3+2n^2+4n-3$ |
| 10 | $W=32n^{10}-96n^9-48n^8+384n^7+36n^6-804n^5+394n^4+48n^3-54n^2-252n+135$ |

For each $n$ there are $O(1)$ prime divisors of this product of size at least $n^2$, since the product has fixed degree. A finite number of exceptional integers at which the product itself is zero can be omitted because $5s<n+5$ then bounds $p$ as well. We have $n\le\sqrt X$ for $p\le X$, proving the exceptional-prime count.

## Removing all exceptional primes in a smaller range

Suppose there were arbitrarily large primes with $s=o(p^{1/6})$ along a sequence. Then $n\sim\sqrt{p/2}$ and $s=o(n^{1/3})$. The argument above forces $p$ to divide at least one of the listed factors.

For a factor of degree at most six, take its remainder in $n$ modulo $2n^2-n+6+s$ and clear a fixed power of two. Write it as $a(s)n+b(s)$, where $\deg a\le2$, $\deg b\le3$. The two coefficients have no common root by the verifier. Thus $|b(s)|=o(n)$, so for large $n$ the integer remainder is nonzero, including when $a(s)=0$. Its absolute value is $o(p)$. This excludes divisibility.

For the degree-ten factor there is a shorter second congruence. Modulo $p$ one has
$$
 \begin{aligned}
 -16W&\equiv A_4(s)(n+s)+T_3(s),\\
 A_4(s)&=16s^4+640s^3+9276s^2+55692s+121905,\\
 T_3(s)&=1224s^3+30510s^2+227646s+554850 .
 \end{aligned}
$$
Multiply by $2n-1-2s$, using $(n+s)(2n-1-2s)=p-(2s^2+2s+6)$. Divisibility of $W$ forces divisibility of
$$
               T_3(s)(2n-1-2s)-A_4(s)(2s^2+2s+6).
$$
The first term is positive of size comparable to $ns^3$ since $s\ge4$. The second is $O(s^6)=o(ns^3)$. The difference is therefore positive and $o(p)$, a contradiction. This proves the uniform lower bound with an absolute positive constant.

~~~sh
uv run --no-project --with sympy python scripts/probes/probe_paley_clique_riccati.py
~~~

[Lean checks the exceptional factor of degree ten](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCliqueRemainder.lean) with an explicit threshold. If $p\mid W(n)$, $s\ge1$ and $p=2n^2-n+6+s$, then $n<2100000s^3$. The divisibility conclusion works over integers and does not require primality. The overall asymptotic threshold is not computed here, since the finite constant primes from the gcd step are absorbed into it. The argument is a written proof supported by polynomial calculations. The residue and elimination steps have not been verified in Lean.

## Three exceptional equations

In fact the $p^{1/6}$ estimate can be strengthened to a linear bound in $n$. The short congruence proof above provides an independent first estimate and in particular ensures $s>4$ for all sufficiently large primes. We now prove
$$
                     5s\ge n+5,\qquad 5p\ge10n^2-4n+35           \tag{9}
$$
for all sufficiently large primes under the same hypotheses. Suppose $5s<n+5$, so $r>3s$. A fixed bounded $n$ cannot violate (9) for arbitrarily large $p$. We may assume $n$ large.

### The factors of degree at most four

For $s\le(n+5)/5$, all the linear and quadratic exclusions are already impossible at large $n$. For the quadratics the remainders are $n-s-5,-n-s-5,-n-s-3$ in table order. For the two cubics and four quartics the remainders, multiplied as needed by $2$ or $4$ to clear coefficients, are in order
$$
 \begin{gathered}
 -(10s+69)n-5s-18,\qquad -(2s+15)n-s-3,\\
 -(12s+69)n+2s^2+23s+72,\qquad (4s+51)n+6s^2+77s+234,\\
 -(12s+87)n+2s^2+23s+81,\qquad -9n+2s^2+29s+105 .
 \end{gathered}
$$
All six have absolute value less than $2p$ and the second, fourth and sixth have absolute value less than $p$. The first five have strict sign for large $n$. If the last were zero, $n\equiv2s^2+s+1\bmod4$ would imply $n+s+5\equiv2\bmod4$, whereas $n+s+5=2r$ is divisible by four.

The first could only equal $-p$ if $(10n+4)s=2n^2-70n-12$. Division of the polynomial on the right by $10n+4$ over the rationals has a nonzero constant remainder, so this is impossible for large $n$ after clearing a fixed denominator. The fifth is even since $n+s$ is odd. This leaves only the third.

### The first quartic

Suppose $G=4n^4+8n^3-4n^2+n+3$ vanishes. All other table factors are units for sufficiently large primes since they are distinct irreducibles. This quartic intervenes only in the two multiple-root tests. Modulo $G$, the numerator of $f/j$ in (3) is a nonzero scalar times $j-r/2$. In (8) the polynomial $U_2$ of the arithmetic check is a nonzero scalar times
$$
                        (j-r/2)^2(j-r/2+1).
$$
The verifier checks both reductions over $\mathbb Q[n]/(G)$, so they hold for all sufficiently large primes on this branch. If $D\ne0$, each of these multiplicities is too large since $2j-2\le s$ and $r>3s$, with $s>4$. Thus the proof for nonzero $D$ works unchanged.

If $D=0$, we still have $E=0$ by the degree count. All roots of $R$ have multiplicity $r/2$ by (3), hence there are two. Move them to zero and infinity over the algebraic closure, so $R$ is proportional to $X^{r/2}$. The equation $PD=0$ in (1) makes $B/R$ a constant times $X^{-2}$. Consequently
$$
                      X^2P''-n XP'=\kappa P
$$
for a constant $\kappa$. The constant term of $P$ is nonzero, so $\kappa=0$. The coefficient of $X^i$ in the left side is $i(i-N)$ times the corresponding coefficient of $P$, hence $P$ is a binomial with exponents $0,N$. Its roots form a coset of the $N$-th roots of unity.

The original forms $P,R$ are defined over $\mathbb F_p$. In this chart Frobenius has the form $x\mapsto c x^p$ or $c/x^p$ because it permutes the two roots of $R$. It fixes every root of $P$ individually. Taking ratios of two of those roots gives $N\mid p-1$ or $N\mid p+1$. Yet $p\equiv s+9\bmod N$ and $1<s+9<N-1$ for large $n$. This eliminates $D=0$.

### The quintic and the seventh coefficient

The quintic is the numerator factor forcing $u=0$. Here one must return to the centered equations **before** dividing by $u$. At each centered root of $P$ we have $B=uR''=0$, so $B=0$ by degree. The first equation in (1) forces $R$ squarefree. Indeed at any root of multiplicity $j\ge2$ the term $CR''P$ has order $j-2$ while the other terms have order at least $j-1$, in the local chart.

Now use the [centered odd coefficient argument](paley-clique-odd-jets.md#two-odd-coefficients) for $j=3,5,7$. The [source identity](paley-clique-residual-jets.md#the-local-identity) holds through order seven, as does the reciprocal proof at infinity because $7<(p-1)/2$. In the centered coordinates $R$ is even through degree seven and $P$ odd through degree eight. The required nonvanishing conditions are
$$
         (j+1)+(n-1+c_j)(K+(j-1)C)\ne0 .
$$
The absolute resultants of their primitive numerators with the quintic are nonzero. For $j=3,5$ see the earlier calculation, and for $j=7$ the value is $2^{20}3^{11}5^2\cdot7^2\cdot251\cdot883\cdot425899752360787$. This costs only finitely many constant primes.

Put $N=n+1$ and, as in that argument,
$$
   H=rRR''-(r-1)R'^2,\qquad T=rRH'-(2r-4)R'H,\qquad t=3r-6-N.
$$
At a centered root $H$ is even through degree five, so $T$ is odd through degree four. Thus $S=T/P$ is a form of weight $t$, even through degree three there. In particular
$$
        C_1=rRS'-tR'S
$$
is odd through degree two and vanishes at the root. This is a form of weight $r+t-2$, since the two extra derivative terms in a fractional-linear change cancel. So $D_1=C_1/P$ has weight $r+t-2-N=2s$ and is even through degree one at each centered root. It follows that
$$
                  rR D_1'-2sR'D_1
$$
vanishes on $P$. Its weight $r+2s-2$ is less than $N$ provided $r>3s+2$. If $r=3s+h$ with $h=1,2$, then $5p=10n^2-4n+35-2h$. This quadratic is coprime to the irreducible quintic over $\mathbb Q$, excluding both cases for large $p$ by Bézout. The expression therefore vanishes identically. At any simple root of $R$, $T=(2r-4)(r-1)R'^3\ne0$, hence $S\ne0$, $C_1\ne0$ and $D_1\ne0$ there, since $t=r+s-2$ lies strictly between zero and $p$. This contradicts the last identity since $0<2s<p$.

### The degree-ten factor

If $p$ divides $W(n)$, the [singular determinant argument](paley-clique-singular.md) replaces inversion of $M$ by a third-order equation and elimination of a quadratic form. The fourth centered coefficient gives a second quadratic. Their combination excludes repeated roots of $R$ and leaves two incompatible equations for each root multiplicity of $D$. The other exceptional factors have no common algebraic root with $W$, so cannot intervene here for large primes. This proves (9).

The last refinement is a written argument with symbolic verification. The Lean certificate above concerns the separate $p^{1/6}$ congruence step.
