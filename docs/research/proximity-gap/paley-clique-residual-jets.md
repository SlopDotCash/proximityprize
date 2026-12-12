# A residual polynomial constraint on near-extremal Paley cliques

Let $p\equiv1\bmod4$ be prime and let $A\subseteq\mathbb F_p$ have $n\ge6$ elements, every nonzero difference a square. Put
$$
 d=(p-1)/2,\qquad r=d-n(n-1).
$$
The [Hanson–Petridis argument](https://arxiv.org/abs/1905.09134) gives $r\ge0$ and [Kalmynin, Theorem 4](https://arxiv.org/pdf/2504.10202#page=6) rules out $r=0$ in this range. [Cochrane, Yip and Yoo, Theorem 4.3 and Corollary 4.6](https://arxiv.org/pdf/2608.02568#page=23) give an independent exclusion and prove $r\ge4$ for $p>41$. Their equation (4.7) is the constant-residual special case of the Taylor identity below. The exception at $p=41,n=5$ is real, as the clique $\{0,1,9,32,40\}$ illustrates.

Here we prove **$3(r-1)\ge n$** and reduce the stronger inequality **$2(r-1)\ge n$** to one squarefree case. The [odd-jet argument](paley-clique-odd-jets.md) eliminates that case. Together these imply
$$
  2n^2-n+3\le p,\qquad n\le\frac{1+\sqrt{8p-23}}4 .
$$
For example, at $p=229$ this gives $n\le10$, compared with $n\le11$ from $r\ge4$. The same continuation and the [short quotient argument](paley-clique-short-quotient.md) sharpen this to $2n^2-n+10\le p$. This improves the additive term of a square-root upper bound. Even a saving in the exponent of a clique estimate would leave separate work to establish uniform signed discrepancy.

## Why keep the residual?

The interpolation polynomial has a large prescribed divisor. If the degree left over is small, its values near the roots of that divisor encode more information than its degree. In particular, matching the first two Taylor coefficients produces a rational differential equation and a constraint on **every** geometric multiplicity of the remaining polynomial. Matching two more coefficients forces incompatible equations in the repeated-root case. This uses the same field element at many sites, which a separate budget for each row forgets.

## The local identity

Write
$$
 P(X)=\prod_{a\in A}(X-a),\qquad D=d+n-1,\qquad
 F(X)=\sum_{b\in A}\frac{(X-b)^D}{P'(b)}-(-1)^{n-1}.
$$
The neighbors of any one point give $n-1\le d$, so $D<p$. The functional $\sum_b f(b)/P'(b)$ reads the leading coefficient in degree $n-1$ for $\deg f<n$ by Lagrange interpolation. Applied to powers of $b$ in the expansion at infinity it gives $\deg F=d$, with leading coefficient $(-1)^{n-1}\binom D{n-1}$. At $a\in A$, replace $(a-b)^d$ by $1$ for $b\ne a$. The coefficients of $(X-a)^j$ with $0\le j<n-1$ vanish by the same functional. At $j=n-1$ the missing term $b=a$ leaves exactly $-\binom D{n-1}/P'(a)$. Thus
$$
 F=P^{n-1}R,\quad \deg R=r,\quad (P,R)=1.
$$
For $r=0$ the pair $(A,-A)$ is critical for the subgroup of order $d$ in the cited classification (also Cochrane, Yip and Yoo, Theorem 4.3(ii)). Its exceptions have $n<6$. Hence $r>0$, and $r$ is even.

Fix $a\in A$. Put $U(t)=P(a+t)/(tP'(a))$. For $0\le j<d$,
$$
  [t^j]\,\frac{R(a+t)}{R(a)}U(t)^{n-1}
     =c_j [t^j]\,U(t)^{-1},
 \qquad c_j=\prod_{i=0}^{j-1}\frac{2i+1}{2(n+i)}.                       \tag{1}
$$
Indeed, divide the coefficient of degree $n-1+j$ of $F(a+t)$ by its coefficient of degree $n-1$. For $j>0$ the first is $\binom D{n-1+j}\sum_{b\ne a}(a-b)^{-j}/P'(b)$. On the other side expand $tP'(a)/P(a+t)$ by partial fractions. The ratio of the two formulas is $(-1)^j\binom D{n-1+j}/\binom D{n-1}=c_j$ since $d=-1/2$ in the field. We use orders at most five, well below the characteristic since $p\ge61$.

## From pointwise to rational identities

Assume $2(r-1)<n$. In the field $n-1+c_1=-r/n$, so (1) at order one gives
$$
 P''=LP'+MP,\qquad L=\frac{2n}r\,\frac{R'}R,\qquad M=\frac QR,\quad \deg Q\le r-2.                     \tag{2}
$$
In fact $RP''-(2n/r)R'P'$ vanishes on $A$ and division by $P$ gives $Q$. Define rational functions by
$$
 (\alpha_1,\beta_1)=(1,0),\qquad
 (\alpha_{i+1},\beta_{i+1})=(\alpha_i'+L\alpha_i+\beta_i,\ \beta_i'+M\alpha_i).
$$
Then $P^{(i)}=\alpha_iP'+\beta_iP$. Let $E_j$ be left minus right in (1) with $[t^i]U$ replaced by $\alpha_{i+1}/(i+1)!$ and $[t^i]R(a+t)/R(a)$ by $R^{(i)}/(i!R)$ as rational functions of $X$. Consequently $E_j(a)=0$ for every $a\in A$.

Let $S$ be the monic radical of $R$, with degree $s$. Both $L$ and $M$ have at most simple poles at roots of $S$. For $M$ this follows from $(P''-LP')/P$ because $P$ is nonzero there. At infinity $L=O(X^{-1})$, $M=O(X^{-2})$, where the notation means a degree bound. Induction gives denominators dividing $S^{i-1}$ for both $\alpha_i,\beta_i$ and orders at infinity at most $X^{1-i},X^{-i}$ respectively. The coefficient of index $i$ from either series has denominator dividing $S^i$ and order at infinity at most $X^{-i}$. Taking powers, including the inverse series, preserves these bounds by convolution. Thus
$$
 S^j E_j\text{ is a polynomial of degree at most }j(s-1).
$$
It is identically zero if $j(s-1)<n$. In particular $E_2=0$.

## The test at a pole

At a root $w$ of $R$ of multiplicity $\ell$, set $B=2n\ell/r$. The coefficient of $(X-w)^{-i}$ in $\alpha_{i+1}$ is $B(B-1)\cdots(B-i+1)$. In the recursion differentiation contributes $-i$ to the next multiplier, $L$ contributes $B$, and $\beta_{i+1}$ has strictly lower pole order. Therefore the coefficient of $(X-w)^{-j}$ in $E_j$ is obtained by making just two substitutions in (1),
$$
       U(t)=\sum_{i=0}^j\frac{B^{\underline i}}{(i+1)!}t^i,\qquad
       R(a+t)/R(a)=(1+t)^\ell .                                     \tag{3}
$$
Denote this coefficient by $e_j$. Define
$$
 T=2n^2-2n+1=-2r,\quad V=4n^4-4n^2-3n+3,\quad Z=n(2n^2+1)T .
$$
Here and below such evaluations are in the prime field. Expanding (3) gives
$$
 e_2=\frac{\ell(V\ell-Z)}{6(n+1)T^2}.
$$
Since $2n^2+1=2(n-r)\ne0$ and $0<\ell\le r<p$, we have $Z\ne0$ and $V\ne0$. All geometric roots have the **same** multiplicity $\ell=Z/V$, also as integers by the range bound.

For compactness write
$$
 G=4n^4+8n^3-4n^2+n+3,\quad H=8n^4-8n^3-8n^2-4n+3.
$$
With $\ell=Z/V$ expansion gives
$$
 e_3=-\frac{n(2n-1)(2n^2+1)GH}{24(n+2)V^3},\qquad
 e_4=\frac{n(2n-1)(2n^2+1)J}{240(n+2)(n+3)V^4},
$$
where
$$
\begin{aligned}
 J={}&1536n^{13}+6080n^{12}-3424n^{11}-29920n^{10}-5616n^9\\
     &+38736n^8+24192n^7-25928n^6-8636n^5+14164n^4\\
     &+7122n^3-6507n^2-2214n+1215 .
\end{aligned}
$$
The [exact calculation](../../../scripts/probes/probe_paley_clique_residual_jets.py) uses the recurrence $f_0=1$, $j f_j=\sum_{i=1}^j((a+1)i-j)U_i f_{j-i}$ for $f=U^a$, obtained by differentiating. It also computes the following polynomial resultants over the integers. The [Lean certificates](../../../ArkLib/Research/ProximityGap/Frontier/PaleyResidualCertificates.lean) check the corresponding exclusions by Bézout identities over a field. The interpolation and differential arguments are written proofs.

## Elimination

If $\ell\ge2$ then $4(s-1)\le 2r-4<n$, so $e_3=e_4=0$. Hence $GH=J=0$. The absolute resultants are
$$
 |\operatorname{Res}(J,G)|=2^{22}3^{17}5\cdot13\cdot17^2\cdot29,\qquad
 |\operatorname{Res}(J,H)|=2^{26}3^{16}5\cdot13\cdot343307.
$$
The last factor is a prime congruent to $3\bmod4$. No eligible characteristic divides either integer.

It remains that $\ell=1$. In this case
$$
 0=Z-V=4n^5-8n^4+4n^3+2n^2+4n-3=:f(n).
$$
If $3(r-1)<n$ then $e_3=0$ too. But the absolute resultants of $f$ with $G,H$ are $2^6 3^7\cdot17\cdot29,\ 2^8 3^8$ respectively. This proves the first asserted inequality.

## The differential equation in the remaining case

Continue under $2(r-1)<n$ and $\ell=1$. Substitute $U_1=L/2$, $U_2=(L'+L^2+M)/6$ into $E_2$. This gives
$$
 0=-\frac{f(n)}{6(n+1)T^2}\left(\frac{R'}R\right)^2
      +\frac{n(2n^2+1)}{6(n+1)T}\frac{R''}R
      +\frac{4n^3-4n+3}{24n(n+1)}M .
$$
The absolute resultant of $f$ and $4n^3-4n+3$ is $2^6 3^8$. Hence $M$ is a constant times $R''/R$. Comparing the leading coefficient of $RP''-(2n/r)R'P'$ with that of $R''P$ determines that constant. We have proved
$$
 P''=\frac{2n}{r}\frac{R'}R P'
     -\frac{n(n+1)}{r(r-1)}\frac{R''}R P .
$$
The [continuation](paley-clique-odd-jets.md) uses this equation and (1) in centered coordinates to finish the half-slack inequality.

## What the argument needs from a clique

Replacing $(a-b)^d$ by $1$ at each of the prescribed sites is essential. With an arbitrary signed bias, even a single wrong sign contributes a nonzero correction to the constant coefficient there. The repeated divisibility needed for the low-degree residual cannot be inferred from bias alone. This is why the clique conclusion does not give the [four-site discrepancy criterion](paley-four-site-rank.md).
