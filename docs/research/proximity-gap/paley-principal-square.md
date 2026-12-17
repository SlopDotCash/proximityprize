# The net principal contribution is an elliptic trace square plus a four-cycle term

Take two disjoint unordered pairs $I,J$ on the projective line over $\mathbb F_p$ for an odd prime $p$. In the [principal-series notation](paley-principal-signs.md) let
$$
 P(I,J)=\sum_{\{\psi,\psi^{-1}\}}\lambda_\psi(P_\psi)_{I,J},
$$
where the sum runs through inverse pairs of even characters with $\psi^2\ne1$. Thus this is the entire signed principal contribution, with no selection by sign or magnitude. Send the four sites by a projectivity to $0,\infty,1,x$ respectively, so $x\notin\{0,1\}$. Put
$$
 t=\frac{x}{x-1},\quad \varepsilon=\chi(-1),\quad
 K=\chi(x),\qquad
 a(t)=\sum_z\chi((z-1)(z^2-t)).
$$
The sign of $a$ is immaterial. Its negative is the Frobenius trace of the indicated elliptic curve. Write
$$
 R(z)=\frac{(z-1)(z-x)}{(1-x)z},\qquad
 W_\theta=\sum_{z\ne 0,1,x,\infty}\theta(R(z)).
$$
When $p\equiv1\pmod4$, take either quartic character $\rho$ and put
$Q=\operatorname{Re}(J(\chi,\rho)^2)W_\chi$. Put $Q=0$ otherwise. Define
$$
 P_0=P-\frac{p+1-Q}{p(p-1)}.
$$
Then
$$
 \boxed{\quad 2P_0= K+\varepsilon\big(a(t)^2/p-1\big).\quad}              \tag{1}
$$
In particular $a(1-t)^2=a(t)^2$, as also seen below. The correction has size at most $(p+1+2p\sqrt p)/(p(p-1))$ by the same Jacobi and cubic character bounds as in the [entrywise calculation](paley-principal-signs.md#uniform-signal-on-every-disjoint-pair-of-pairs). A [finite integer check](../../../scripts/probes/probe_paley_principal_square.py) verifies the grouped Jacobi sum and the transformations below. This is a written proof.

## Summing over the characters

Put $d=p(p-1)/2$. With $J_\eta=\sum_r\chi(1-r)\eta(r)$ the principal projection formula gives
$$
 4d P=\sum_{\eta^4\ne1}J_\eta^2 W_{\eta^2}.
$$
Indeed the four roots $\eta,\eta\chi,\eta^{-1},\eta^{-1}\chi$ give the same projection and the sum of the four Jacobi squares is $4\lambda_{\eta^2}$. The chosen $R$ is precisely the ratio of the two bracket expressions in that projection. Restoring the omitted characters adds $2(p-3)+2Q$ to the right side since $J_1^2=J_\chi^2=1$.

Set
$$
 L(s)=\sum_y\chi(y(y-1)(y-s)),\qquad
 F(t)=\sum_s\chi(s(s-1)(s-t))L(s).
$$
In particular $L(0)=-\varepsilon$, $L(1)=-1$. Character orthogonality gives
$$
 \frac{1}{p-1}\sum_\eta J_\eta^2 W_{\eta^2}
   =\varepsilon\sum_{z\ne 0,1,x,\infty} L(R(z)^2).                \tag{2}
$$
In fact the two Jacobi variables have product $b=R(z)^{-2}$. Their sum of weights is $\sum_{r\ne0}\chi((1-r)(1-b/r))=\varepsilon L(b)$. Scaling the cubic gives $L(b^{-1})=\chi(b)L(b)$ for $b\ne0$.

The multiplicity of a value $v\ne0$ under $R$ is
$$
 1+\chi(v^2-hv+1),\qquad h=4t-2,
$$
by taking the discriminant of $z^2-(1+x+(1-x)v)z+x$. The constant part contributes $\sum_{v\ne0}L(v^2)=2\varepsilon$ before multiplication by $\varepsilon$ in (2). Indeed, for $y\ne0$ the inner sum $\sum_{v\ne0}\chi(y-v^2)$ is $-\varepsilon-\chi(y)$.

For the remaining part put $u=v+v^{-1}$ and
$$
 H(u)=\sum_r\chi((r^2-4)(r-u)).
$$
Then $L(v^2)=\chi(v) H(u)$. To see it, set $y=vw$ in the cubic sum, omit $w=0$, and use that $w+w^{-1}=r$ has $1+\chi(r^2-4)$ solutions. The constant part sums to zero. Hence
$$
 \sum_{v\ne0}\chi(v^2-hv+1)L(v^2)
   =\sum_u(1+\chi(u^2-4))\chi(u-h)H(u).
$$
The term from $1$ is $\varepsilon(p\chi(h^2-4)+1)=\varepsilon(pK+1)$ by quadratic character orthogonality in $u$. The other term is $F(t)$ by putting $u=4s-2$, since $H(4s-2)=L(s)$. Consequently (2) is $pK+3+\varepsilon F(t)$.

## An elementary square identity

We show
$$
                       F(t)=a(t)^2-p+\varepsilon.                  \tag{3}
$$
This is the quadratic case of a finite-field Clausen transformation, related to [Evans and Greene, Theorem 1.1](https://www.d.umn.edu/~jgreene/papers/Clausen_FFA.pdf#page=3). The following direct argument works in both odd residue classes.

Consider the auxiliary sum
$$
 U=\sum_{X,z}\chi\big((X^2-t)(z-1)(z-X)((X-1)z+X-t)\big).
$$
For fixed $z^2\ne t$, the change $w=(Xz-t)/(z-X)$ bijects $X\ne z$ with $w\ne-z$. We have
$$
 w^2-t=\frac{(X^2-t)(z^2-t)}{(z-X)^2},\qquad
 w-1=\frac{(X-1)z+X-t}{z-X}.
$$
Thus this part of $U$ equals the expansion of $a(t)^2$ with $w=-z$ removed. The removed sum is
$$
 \sum_{z^2\ne t}\chi(1-z^2)=-\varepsilon-(1+\chi(t))\chi(1-t).
$$
For each $z^2=t$ in $U$, the last linear factor becomes $(X-z)(z+1)$, so the sum over $X$ is $\chi(1-t)\sum_X\chi(X^2-t)=-\chi(1-t)$. Combining the corrections gives $U=a(t)^2+\varepsilon$.

Next sum $U$ by $X$. The term $X=1$ gives $p-1$. For $X\ne1$ put $z=1+(X-1)y$ and $s=(t+1-2X)/(X-1)^2$. Since $1-s=(X^2-t)/(X-1)^2$, the sum over $z$ becomes $\chi(1-s)L(s)$. The multiplicity of $s$ is $1+\chi(1+(t-1)s)-[s=0]$ by the equation $s(X-1)^2+2(X-1)+1-t=0$. Therefore
$$
 U=p-1+\sum_s\chi(1-s)L(s)
    +\sum_s\chi((1-s)(1+(t-1)s))L(s)-L(0).
$$
The first sum is $1$ by summing in $s$ inside $L$, since the exceptional $y=1$ has zero weight. The second sum has term $L(0)$ at zero, and its remaining sum equals $F(1-t)$ by $s=1/u$ and $L(1/u)=\chi(u)L(u)$. Reflection $u\mapsto1-u$ gives $F(1-t)=F(t)$ since $L(1-u)=\varepsilon L(u)$. We conclude $U=p+F(t)$, proving (3).

Substituting (3) into (2) gives $pK+4+\varepsilon(a(t)^2-p)$. Dividing by $2p$ and subtracting the omitted character correction $(p-3+Q)/(p(p-1))$ proves (1).

[The Lean square identity](../../../ArkLib/Research/ProximityGap/Frontier/PaleySquarePencil.lean)
proves (3) over every finite field of odd characteristic, including
the contribution from the exceptional fibre. The projection formula
for $P$ and the analytic estimates below remain written arguments.
[The convolution identity](../../../ArkLib/Research/ProximityGap/Frontier/PaleyMellinKernel.lean)
also holds in Lean. It gives the expression for $pB(x)$ below for
every $x$ other than zero and one.

## A power saving for products of two cross-ratios

View $P$ as a function of $x$. Extend it by $P(1)=0$, and set
$$
 B(x)=a(x/(x-1))^2/p-1\quad(x\ne1),\qquad B(1)=0,\qquad
 b_p=\frac{p+1+2p\sqrt p}{p(p-1)}.
$$
Let $X,Y$ be independent samples from the same probability law $\mu$ on $\mathbb F_p^\times$. Write $c=\sum_x\mu(x)^2$ and $k=\mathbb E\chi(X)$. Then
$$
 \left|2\mathbb E P(XY)-k^2\right|\le (4\sqrt p+1)c+2b_p.           \tag{4}
$$
There is also a bound for uniform dilation $h\in\mathbb F_p^\times$,
$$
 \left\|2\mathbb E_X P(hX)-\chi(h)k\right\|_{L^2(h)}
 \le \left(4\sqrt{p/(p-1)}+1/\sqrt{p-1}\right)\sqrt c+2b_p.        \tag{5}
$$
Take $\mu$ to be the law of the cross-ratio of a disjoint $m$ by $n$ rectangle, sampling distinct row labels and distinct column labels in order. For $2mn\le p$, the [crossed-grid estimate](paley-active-pair-types.md#an-exact-identity-for-the-coefficients) gives $c=E_4/((m)_2(n)_2)^2\ll1/(mn)$. Thus the error in (4) saves a power for $mn\ge p^{1/2+\gamma}$ with any fixed $\gamma>0$, including balanced sets just above size $p^{1/4}$. The error in (5) saves a power for any polynomial sizes. The product law is defined from two independently sampled quadruples. No assumption is made that a product is itself realized by the given rectangle.

For the proof we need the following bound on the unnormalized multiplicative Fourier coefficients,
$$
              \left|\sum_{x\ne0}\theta(x)B(x)\right|\le4\sqrt p
                  \quad\text{for every character }\theta.          \tag{6}
$$
Use unnormalized multiplicative convolution $*$ and $D(x)=\chi(1-x)$. We have
$$
                    p B(x)=D(x)(D*D*D)(x).
$$
Indeed $D*D=\varepsilon L$ on the multiplicative group. For $x\ne1$ substitute $s=u/(u-1)$ in $F(x/(x-1))$, omitting the zero summand at $s=1$. The identities $L(1-u)=\varepsilon L(u)$ and $L(1/u)=\chi(u)L(u)$ give $L(u/(u-1))=\chi(1-u)L(u)$. This yields
$$
 F(x/(x-1))=\chi(x-1)\sum_{u\ne1}\chi(u(u-x))L(u)
            =\varepsilon+D(x)(D*D*D)(x),
$$
where restoring $u=1$ uses $L(1)=-1$. Apply (3).

The coefficient in (6) is therefore
$$
         \frac{1}{p(p-1)}\sum_\eta J_\eta^3 J_{\theta\bar\eta}.
$$
For $\theta=1$ this is $-\varepsilon-2/p$ since $\sum J_\eta^2=(p-1)(D*D)(1)=-(p-1)\varepsilon$ and $|J_\eta|^2=p$ except for $1,\chi$, where the squares equal $1$. For $\theta\ne1$ use a fixed nontrivial additive character, with Gauss sums $G$. For all $\eta$,
$$
       J_\eta=G(\chi)G(\eta)\overline{G(\chi\eta)}/p.
$$
This includes $1,\chi$, as is seen directly from $G(1)=-1$ and $G(\chi)^2=\varepsilon p$. Replace $G(\theta\bar\eta)\overline{G(\chi\theta\bar\eta)}$ by $\varepsilon\overline{G(\bar\theta\eta)}G(\chi\bar\theta\eta)$. Up to a scalar of absolute value $1$, the coefficient is
$$
  \frac1{p^3(p-1)}
       \sum_\eta\prod_{i=1}^4 G(\alpha_i\eta)\overline{G(\beta_i\eta)},
 \quad
 \alpha=(1,1,1,\chi\bar\theta),\quad
 \beta=(\chi,\chi,\chi,\bar\theta).
$$
The two lists are disjoint. Expanding the eight Gauss sums and averaging over $\eta$ imposes equality of the products of the first four and last four variables. The resulting complete sum before division by $p^3$ is bounded by $4p^{7/2}$ by [Katz's hypergeometric estimate as stated in Xi, Lemma 2.2](https://arxiv.org/pdf/1809.04286#page=4), at argument $1$. This proves (6).

By multiplicative Fourier inversion and Parseval,
$$
 |\mathbb E B(XY)|\le\frac{4\sqrt p}{p-1}\sum_\theta |\mathbb E\theta(X)|^2
             =4\sqrt p\,c,\qquad
 \|\mathbb E_X B(hX)\|_{L^2(h)}^2\le\frac{16p}{p-1}c .
$$
In (1) the extension to $1$ costs $[x=1]$, with expectation at most $c$ on products and $L^2$ norm $\sqrt{c/(p-1)}$ on averaged dilations. The correction away from $1$ costs at most $2b_p$. Multiplicativity of $\chi$ now proves (4) and (5).

### The remaining one-sided estimate

For $mn\ge p^{1/2+\gamma}$, a **one-sided upper bound** $\mathbb E P(XY)\ll p^{-\sigma}$ with any fixed $\sigma>0$ would imply a power saving for the original normalized operator norm whenever both sizes are polynomial. In fact by the [four-cycle count](paley-active-pair-types.md#positive-spectral-contributions),
$$
 D_{\rm op}^4\le 1/m+1/n+|k|,\qquad
 k^2\le 2\mathbb E P(XY)+(4\sqrt p+1)c+2b_p.
$$
The converse also holds up to changes of exponent in this regime since the normalized fourth trace is at most $D_{\rm op}^2$. Thus a bound on this single signed principal average would suffice without an estimate for any complementary type. Neither (4) nor (5) proves that bound. They show precisely how much of the signed average can be removed by completion, leaving the quadratic character term.

## A simultaneous truncation on the original rectangle

Here $X$ has the actual four-site law of the disjoint $m$ by $n$ rectangle $A\times C$, $c=\sum_x\Pr[X=x]^2$, and $B$ is the elliptic trace correction in (6). For any family $H$ of multiplicative characters define
$$
 \widehat B(\theta)=\sum_{x\ne0} B(x)\overline{\theta(x)},\qquad
 B_H(x)=\frac{1}{p-1}\sum_{\theta\in H}\widehat B(\theta)\theta(x).
$$
We have
$$
 \mathbb E|B_H(X)|\le4\sqrt{\frac{p}{p-1}|H|c}.                    \tag{7}
$$
Indeed, apply Cauchy to the probability vector and $|B_H|$ and then use Parseval and (6).

Take $H$ to consist of the characters whose matrices $(\theta(a-b))_{a\in A,b\in C}$ have operator norm at least $\delta\sqrt{mn}$, where $0<\delta\le1$ and $\delta^4\ge2(1/m+1/n)$. Then
$$
             |H|\le 4(p-1)c/\delta^8,\qquad
       \mathbb E|B_H(X)|\le 8\sqrt p\,c/\delta^4.                 \tag{8}
$$
For any such character the normalized fourth trace is at least $\delta^4$. Expanding the trace gives exactly
$$
 \frac{m+n-1}{mn}
     +\frac{(m-1)(n-1)}{mn}\mathbb E\theta(X)
$$
since the four factors on distinct labels give the character of the cross-ratio. The average is real by inversion symmetry and is at least $\delta^4/2$ on $H$. The size bound now follows from $\sum_\theta |\mathbb E\theta(X)|^2=(p-1)c$. Apply (7) to obtain (8).

Thus for every complex weight $W$ of modulus at most one on ordered quadruples, including weights chosen after the sets are known, (1) gives
$$
 \left|\mathbb E\left[W\big(2P(X)-\chi(X)-\varepsilon B_{H^c}(X)\big)\right]\right|
                \le 8\sqrt p\,c/\delta^4+2b_p .                    \tag{9}
$$
In particular take $p^{1/2+\gamma}\le mn\le p/2$ and $\min(m,n)\ge p^\beta$ for fixed positive $\beta,\gamma$. Setting $\delta=p^{-\min(\beta,\gamma)/8}$ gives an error $O(p^{-\gamma/2})$ for sufficiently large $p$. This is simultaneous on all restrictions with the original normalization. Renormalizing on a restriction costs the reciprocal of its fraction of ordered quadruples. For every remaining character, every restriction of its matrix has operator norm at most $\delta\sqrt{mn}$ by compression.

One may also delete products. For fixed $r\ge1$ let $H^r$ denote the set of products of $r$ members of $H$. This includes all shorter products and quotients since $1\in H$ and $H$ is closed under inversion. By (7) and (8)
$$
 \mathbb E|B_{H^r}(X)|\le 2^{r+2}\sqrt p\,(p-1)^{(r-1)/2}
                                  c^{(r+1)/2}\delta^{-4r}.
$$
When $p^{r/(r+1)+\gamma}\le mn\le p/2$ the same choice of $\delta$ gives a power saving. In that case every retained phase matrix still has small operator norm after multiplying its entries by those of any product of at most $r-1$ of the large phase matrices. Otherwise its character would belong to $H^r$.

The truncation estimates concern the original support, without independent products or shifts of $X$. They remove strong individual character correlations from the elliptic correction. They do not bound the coherent sum of the remaining weak correlations.

[The mixed-ratio test](paley-mixed-ratio-spectrum.md) applies the same
truncation directly to the four-cycle term $k$.
