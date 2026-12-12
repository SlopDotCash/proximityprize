# A half-size residual lower bound for a Paley clique

Let $p\equiv1\pmod4$ be prime and let $A\subseteq\mathbb F_p$ be a clique in the quadratic Paley graph, of size $n\ge6$. Write $d=(p-1)/2$ and $r=d-n(n-1)$. Then
$$
                         2(r-1)\ge n.                            \tag{1}
$$
Equivalently $2n^2-n+3\le p$, or $n\le(1+\sqrt{8p-23})/4$. The [stronger endpoint](#using-the-vertex-at-infinity-for-a-stronger-endpoint) below improves the bound to $2n^2-n+7\le p$. These are bounds for cliques. Controlling discrepancy between arbitrary polynomial-size sets requires additional estimates.

The key to the last step is a change of local coordinate. At a clique vertex it simultaneously kills the first derivative of the residual and the second derivative of the clique polynomial. Two odd Taylor coefficients then force a second polynomial to have a prescribed derivative there. Its degree is low enough to give a global identity even when the original third and fifth coefficient identities have degrees too high for direct interpolation.

## Inputs from the residual argument

Assume $2(r-1)<n$. We use the reduction in [the residual jet argument](paley-clique-residual-jets.md). It gives $3(r-1)\ge n$, so $r\ge3$, and reduces this range to a squarefree residual $R$ of degree $r$, coprime to $P=\prod_{a\in A}(X-a)$. We have
$$
 \begin{split}
 F(n)&=4n^5-8n^4+4n^3+2n^2+4n-3=0\quad\text{in }\mathbb F_p,\\
 R P''&=K R'P'+C R''P,\qquad K=\frac{2n}{r},\quad C=-\frac{n(n+1)}{r(r-1)}.
 \end{split}                                                     \tag{2}
$$
For $a\in A$ let $U(t)=P(a+t)/(tP'(a))$ and $V(t)=R(a+t)/R(a)$. With rising factorials $c_i=(1/2)_i/(n)_i$ the source identities are
$$
     [t^i]V(t)U(t)^{n-1}=c_i[t^i]U(t)^{-1},\qquad 0\le i\le5.   \tag{3}
$$
All denominators here are units since $p=2n(n-1)+2r+1$, $n\ge6$ and $3\le r<n/2+1$.

## Centering preserves the equations

Write $N=n+1$. At a fixed root $a$ take $g=1+bt$, $z=t/g$ and
$$
 \bar P(t)=g^N P(a+z),\qquad \bar R(t)=g^r R(a+z),\qquad
 b=-\frac{R'(a)}{rR(a)} .
$$
Thus $\bar R'(0)=0$, $\bar P(0)=0$, $\bar P'(0)=P'(a)\ne0$. The weight $N$ for $P$ includes one extra site at infinity. For a function $f$ with assigned weight $m$, its transform $g^m f(a+z)$ has first and second derivatives
$$
 \begin{split}
  &g^{m-2}f'+mbg^{m-1}f,\\
  &g^{m-4}f''+2(m-1)bg^{m-3}f'+m(m-1)b^2g^{m-2}f ,
 \end{split}
$$
with the functions on the right evaluated at $a+z$. Substitution shows that $RP''-KR'P'-CR''P$ transforms with weight $r+N-4$. In particular $\bar P''(0)=0$ by (2).

The normalized transforms are $\bar U=g^n U(z)$ and $\bar V=g^r V(z)$. Hence the left series in (3) transforms with power $d=r+n(n-1)$ of $g$, and the reciprocal on the right with power $-n$. Since $d=-1/2$ in the field,
$$
 c_i\binom{d-i}{j-i}=c_j\binom{-n-i}{j-i}\qquad(0\le i\le j\le5).
$$
Multiplying by $b^{j-i}$ and summing against the coefficients of $U^{-1}$ proves (3) for the transformed series through the same order. No condition on the character of the change of coordinate is needed.

## Two odd coefficients

Use $j=3$ and then $j=5$. Suppose all positive odd derivatives of $\bar R$ below order $j$ and all positive even derivatives of $\bar P$ through order $j-1$ vanish at zero. These hypotheses hold initially by centering. Differentiating (2) $j-1$ times at zero gives
$$
   \frac{\bar P^{(j+1)}}{\bar P'}
     = (K+(j-1)C)\frac{\bar R^{(j)}}{\bar R}.
$$
By parity, the only contributions on the right of (2) are the top derivative of $\bar R'$ times $\bar P'$ and the term with one derivative on $\bar P$ in the second product. In (3) all lower odd coefficients vanish, so
$$
 0=(j+1)\frac{\bar R^{(j)}}{\bar R}
       +(n-1+c_j)\frac{\bar P^{(j+1)}}{\bar P'}.
$$
Consequently $\bar R^{(j)}(0)=\bar P^{(j+1)}(0)=0$ provided
$$
                   J_j=(j+1)+(n-1+c_j)(K+(j-1)C)\ne0.
$$

For completeness substitute $r=-n(n-1)-1/2$ in $\mathbb F_p$ and let $B_j$ be the primitive integer numerator of $J_j$ in lowest terms. The absolute resultants in the variable $n$ are
$$
 \begin{split}
 |\operatorname{Res}(F,B_3)|&=2^{12}3^5\,7,\\
 |\operatorname{Res}(F,B_5)|&=2^{16}3^8\,5\cdot7^2\cdot2440140497.
 \end{split}                                                     \tag{4}
$$
The last factor is prime by trial division through its integer square root. If $p$ equals that prime then $n=34930$ and $r=278$, since $n(n-1)\le d<n(n+1)$ fixes $n$. But $F(34930)$ has residue $1076644602$, contradicting (2). The smaller prime factors are below $p$. Thus both odd coefficients vanish as claimed.

## The lower-degree identity

Define two differential expressions
$$
 H=rRR''-(r-1)(R')^2,\qquad
 T=rRH'-(2r-4)R'H .
$$
The transformation formulas for the derivatives show that $H$ and $T$ have weights $2r-4$ and $3r-6$, respectively. Their polynomial degrees are at most those weights. For instance an expansion of $H$ cancels the top two potential degrees, and the leading term of the two summands of $T$ cancels at degree $3r-5$.

At each centered root $\bar R$ is even through order five, so $\bar H$ is even through order three and $\bar T$ is odd through order two. Thus $\bar T(0)=\bar T''(0)=0$. In the original chart $T=P S$ for a polynomial $S$. Let $s=3r-6-N$. Its actual degree is at most $s+1$, since the affine degree of $P$ is $n$. Locally $\bar T=\bar P\,g^s S(a+z)$ holds even if $s$ is negative. The vanishing second derivatives of $\bar T$ and $\bar P$, and $\bar P'(0)\ne0$, force the first derivative of $g^s S(a+z)$ to vanish at zero. Undoing the choice of $b$ gives
$$
                         r R S'-s S R'=0
$$
at all $n$ clique sites. The left hand side has degree at most $r+s=4r-n-7<n$ under our assumption. Hence the identity holds everywhere.

Choose any root of $R$ over the algebraic closure. It is simple and is not a root of $P$. There $T=(2r-4)(r-1)(R')^3\ne0$, hence $S\ne0$. The identity forces $s=0$ in the field. But after the same substitution for $r$,
$$
 |\operatorname{Res}_n(F,2s)|=2^4\cdot3\cdot803987 .
$$
Here $803987$ is a prime congruent to $3$ modulo four. This contradicts (2) and proves (1).

## Using the vertex at infinity for a stronger endpoint

In fact
$$
                  2r\ge n+6,\qquad 2n^2-n+7\le p .             \tag{5}
$$
Equivalently $n\le(1+\sqrt{8p-55})/4$ for $n\ge6$. We retain (1) above to separate the odd-coefficient argument from this refinement. Suppose $n+2\le 2r\le n+5$, the only extra cases left by (1). Then $4\le r<n$.

### An extra root for the coefficient identities

Use degree caps $N=n+1$ and $r$ for $P$ and $R$, including the projective root at infinity of the first form. In the reciprocal chart put $P^*(t)=t^N P(1/t)$ and $R^*(t)=t^r R(1/t)$. Then $P^*(0)=0$, $(P^*)'(0)=1$, and $R^*(0)\ne0$. Equation (3) holds at zero for $P^*,R^*$ too. Indeed the left series is the reciprocal of the degree-$d$ interpolation polynomial in the sense of reversing its coefficients, normalized by its leading coefficient. For $j\le5$ its coefficient is
$$
 (-1)^j\frac{\binom{d+n-1}{n-1+j}}{\binom{d+n-1}{n-1}}
       \sum_{a\in A}\frac{a^{n-1+j}}{P'(a)}
       = c_j[t^j]\prod_{a\in A}(1-at)^{-1}.
$$
The last sum identity follows by expanding $1/P$ at infinity in partial fractions. The constant subtracted in the interpolation polynomial affects only $j=d$.

The affine first coefficient in (3) and the corresponding identity at infinity now give
$$
 R P''=K R'P'+(C R''+B)P,\qquad \deg B\le r-4 .                 \tag{6}
$$
Indeed the numerator $R P''-K R'P'-C R''P$ transforms with weight $N+r-4$ and vanishes at every root of the degree-$N$ form $P$. For inversion, the first derivative of $t^m f(1/t)$ is $m t^{m-1}f-t^{m-2} f'$ and the second is $m(m-1)t^{m-2}f-2(m-1)t^{m-3}f'+t^{m-4}f''$. Thus the division by $P$ is valid in both charts, and $B^*(t)=t^{r-4}B(1/t)$. Under centering $B$ likewise has weight $r-4$.

Let $L_j=n-1+c_j$ and
$$
    Y=L_2 R B+\big(3+L_2(K+C)\big)H/r .
$$
At a centered root (6) gives $P'''/P'=((K+C)R''+B)/R$, with bars suppressed. Equation (3) in degree two is $3R''/R+L_2P'''/P'=0$. Thus $Y$ vanishes at all $N$ projective roots. Its weight is $2r-4$, so **$Y=0$ if $2r\le n+4$**. In the notation of the [residual argument](paley-clique-residual-jets.md#from-pointwise-to-rational-identities), the exact rational identity is $Y=6R^2E_2$, by substituting $L=K R'/R$ and $M=(C R''+B)/R$ into that argument's recurrence. This calculation uses $r=-n(n-1)-1/2$ and holds whether or not $Y$ vanishes.

### The additional case $2r=n+5$

In this case $p=2n^2-n+6$. Put
$$
 u=-3/L_2-K-C,\qquad w=(-4/L_3-K-2C)/2,\qquad
 \lambda=\frac{2w(r-2)}{ru}.
$$
All are defined and nonzero where used. To check this, substitute $r=-n(n-1)-1/2$ and take absolute resultants of the integer numerators in lowest terms with $2r-n-5=-2n^2+n-6$.

| Expression | Absolute resultant |
|---|---:|
| $L_2$ | $2^2 3^2\cdot157$ |
| $L_3$ | $2^3 3^3\cdot1907$ |
| $u$ | $2^7 3^3\cdot6229$ |
| $w$ | $2^7 3^4 5^2\cdot6263$ |

The four listed factors above five are prime. None is $2n^2-n+6$ for an integer $n\ge6$, as is checked by the quadratic discriminant. This also excludes $F(n)=0$ in (2) at this boundary, since the absolute resultant of $F$ with $-2n^2+n-6$ is $2^2 3^2\cdot6229$.

Define
$$
 Z_2=Y/L_2=RB-uH/r,\quad
 W=RB'-(r-4)R'B/r,\quad Z_3=W-wH'/r+\lambda R'B .
$$
At every centered root $B=uR''$ and $B'=wR'''$. The latter follows from the degree-three identity and the twice-differentiated (6), since $P''=R'=0$ there. Consequently
$$
              R Z_3=R W-wT/r^2+\lambda R' Z_2                  \tag{7}
$$
vanishes at every projective root in either chart. Indeed $Z_2=0$ at the roots, while $R W-wT/r^2$ transforms with weight $3r-6$ under centering and vanishes in centered coordinates. Since $R$ is nonzero there, $Z_3$ vanishes there as well.

The first derivative formula for inversion gives
$$
 Z_3^*(t)=-t^{2r-6}Z_3(1/t)+\lambda r\,t^{2r-5}Z_2(1/t).
$$
Here $Z_3^*$ is computed from $R^*,B^*$ by its defining formula. Since $Z_2$ has weight $2r-4$ and vanishes at infinity, the second term is regular at zero. Hence $\deg Z_3\le2r-6=n-1$. All $n$ affine roots force $Z_3=0$. Evaluating at zero again gives $[X^{2r-5}]Z_2=0$. As $2r-5=n$, the remaining affine roots give $Z_2=0$. This proves $E_2=0$ also in this case.

### Conclusion in the enlarged range

The [pole computation](paley-clique-residual-jets.md#the-test-at-a-pole) now applies because $0<r<n$ and $E_2=0$. It gives a common root multiplicity $\ell$ and the same polynomials $V,Z,G,H,J$ as there. In this paragraph $H$ in the pair $G,H$ denotes the integer polynomial from that computation.

* If $\ell\ge3$, then $4(r/\ell-1)\le 2(n+5)/3-4<n$. The same third and fourth coefficient contradiction applies.
* If $\ell=2$, then $3(r/2-1)\le 3(n+1)/4<n$. So $GH=0$ and $2V-Z=0$. Their two absolute resultants with $G,H$ are $2^6 3^7\cdot13\cdot293$ and $2^8 3^7$. The prime $293$ forces $n=12$, $r=14$ since $n(n-1)\le d<n(n+1)$, outside the enlarged range.
* For $\ell=1$ we have $F(n)=0$ from (2), so the additional case $2r=n+5$ is already excluded. The differential equation (2) follows as before. The centered odd-coefficient proof applies at infinity as well, with $T^*=-t^{3r-6}T(1/t)$ under inversion. Thus the quotient $S=T/P$ now has degree at most $s=3r-6-N$, since $T$ vanishes also at infinity. We still have $T\ne0$ by evaluation at a simple root of $R$. In $rRS'-sSR'$ the highest possible coefficient cancels. Its degree is at most $r+s-2=4r-n-9\le n-1$, so all $n$ affine roots suffice. The previous contradiction applies unchanged.

This proves (5).

## Reproduction

The [symbolic certificate](../../../scripts/probes/probe_paley_clique_odd_jets.py) verifies the differential transformation laws, the coefficient equations after centering, the integer resultants and the reciprocal-chart correction, the primality of their large factors and the numerical exception. The argument is a written proof supported by exact symbolic checks.

~~~sh
uv run --no-project --with sympy python scripts/probes/probe_paley_clique_odd_jets.py
~~~
