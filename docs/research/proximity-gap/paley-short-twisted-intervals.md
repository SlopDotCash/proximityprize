# Paley operators on short progressions at prescribed rational offsets

Let $p$ be an odd prime, $\chi$ its quadratic character extended by zero, and $e(u)=\exp(2\pi i u)$. For a field element $s$ let $|s|_p$ denote the least absolute value of an integer representative. Take $1\le H\le p$ and any integer $1\le v<p$. Write
$$
 X=\max\{|vs|_p,vH\}.
$$
For every fixed $\xi>0$ the following estimates have implied constants depending only on $\xi$:
$$
 \left|\sum_{j=0}^{H-1}\chi(s+j)\right|\ll_\xi p^\xi\sqrt X,\qquad
 \sup_{\alpha\in\mathbb R}
 \left|\sum_{j=0}^{H-1}\chi(s+j)e(\alpha j)\right|
 \ll_\xi p^\xi H^{1/2}(vX)^{1/4}.                                      \tag{1}
$$
In particular every prime and every initial interval admit an $O_\xi(p^\xi H^{3/4})$ bound uniformly in the linear phase. The same estimate holds at $|s|_p=O(H)$, allowing a dependence on that constant. The use of rational approximations to the frequency together with bounds for Dirichlet $L$-functions is classical. Here the relative offset of the two progressions contributes a second rational approximation. The estimate keeps the length of the support in the Mellin transform, which matters when the support is far from the origin. [Baker and Harman, an earlier application to Möbius sums](https://doi.org/10.1112/jlms/s2-43.2.193)

For two progressions $I=b+d[0,H)$ and $J=c+d[0,H)$ with common nonzero step $d$, take $s=(b-c)/d$. The matrix $(\chi(x-y))_{x\in I,y\in J}$ satisfies
$$
                      \|P_{I,J}\|_{2\to2}\ll_\xi p^\xi H^{1/2}(vX)^{1/4}.       \tag{2}
$$
This also holds for their simultaneous projective images with homogeneous bracket signs. For fixed $\epsilon,\eta>0$, if $H\ge p^\epsilon$ and $vX\le H^{2-\eta}$, taking $\xi=\epsilon\eta/8$ gives relative operator norm $O_{\epsilon,\eta}(p^{-\epsilon\eta/8})$. This covers all polynomial lengths for a common progression, with arbitrary weights and dense subsets chosen independently. On a dense subset of $I\cup J$ the singular ternary four-site density is $1/4+O(p^{-\delta})$ for some $\delta>0$. The first estimate of (1) only needs $X\le H^{2-\eta}$ for a power saving. It applies separately to every column against the whole unweighted progression when each column has such a denominator, possibly varying by column. [Paley interval spectrum and four-site identities](paley-two-interval-rank.md)

## Analytic input and verification scope

The external input is that for every modulus $D\ge1$ and nonprincipal Dirichlet character $\rho$ modulo $D$, $L(z,\rho)$ has no zero in $\Re z>1/2$. This is the nonprincipal case of the all-moduli statement in the published Lean development of Dirichlet GRH. Sutherland's theorem 3 states that for every positive modulus and every Dirichlet character, the $L$-function is nonzero for real part greater than $1/2$, with the sole exception of the trivial character at the pole $1$. This is the statement named `LFunction_ne_zero_of_half_lt_re` in the community source. The argument below is a written deduction. The repository's finite Fourier and interval lemmas do not by themselves formalize this deduction or import the external Lean development. [Alpöge's announcement](https://alpo.ge/remark.pdf) · [Independent verification and exact statement](https://math.mit.edu/~drew/grh/) · [Community Lean sources](https://github.com/leanprover-community/riemann-hypothesis)

For clarity, the only analytic growth bound we need is, for $0<\nu<1/4$,
$$
       |L(\sigma+it,\rho)|\ll_\nu (D(2+|t|))^\nu
       \qquad(1/2+\nu\le\sigma\le 2).                                  \tag{3}
$$
Here is its derivation, including uniformity in imprimitive characters. Use a disc centered at $2+it$. On radius $3/2-\nu/4$ one has $|L|\ll D(2+|t|)$ by partial summation, since complete periods sum to zero and every partial sum is bounded by $D$. The same partial summation gives holomorphy for positive real part. Take the holomorphic logarithm on this disc determined by the convergent Euler series at the center, using nonvanishing. Its real part is at most $O(\log(D(2+|t|)))$ there, and the logarithm itself is bounded absolutely on the concentric disc of radius $1/2$ by the Euler series. Borel–Carathéodory bounds its maximum modulus on radius $3/2-\nu/2$ by $O_\nu(\log(D(2+|t|)))$. The three-circles theorem between radii $1/2$ and $3/2-\nu/2$ bounds the maximum modulus of the logarithm on radius $3/2-\nu$ by $O_\nu((\log(D(2+|t|)))^{a_\nu})$ with $a_\nu<1$. Exponentiation proves (3).

## A localized Mellin estimate

For $D\le p^3$, nonprincipal $\rho$ modulo $D$, and a consecutive set of positive integers $J'\subseteq[1,Y]$ of size $M\ge1$, where $Y\le 4p^2$, we claim, uniformly for $|\gamma|\le p$,
$$
       \left|\sum_{\ell\in J'}\rho(\ell)e(\gamma\ell)\right|
       \ll_\xi p^\xi (Y+|\gamma|M^2)^{1/2}.                              \tag{4}
$$
We use $p^\xi$ here and below for an arbitrarily small fixed power, decreasing $\xi$ in the auxiliary estimates to absorb logarithms.

Write $L=\min J'-1/2$, $U=\max J'+1/2$. Choose a fixed smooth cutoff $\psi$ equal to zero on $(-\infty,1/4]$ and one on $[1/2,\infty)$. Put $W_K(x)=\psi((x-L)/K)\psi((U-x)/K)$. Then $W_1$ restricts to the exact indicator on positive integers. Telescope $W_K-W_{2K}$ over powers of two starting at $K=1$ until $2K\ge2M$, when $W_{2K}$ vanishes. Splitting each product difference into two terms, each term $W$ is supported within $K$ of an endpoint and at least $K/4$ from both endpoints, and $|W^{(j)}|\ll_j K^{-j}$. Thus it is supported on $x\asymp Z$ with $K\ll Z\ll Y$ and $|x-Z|\ll K$ for a suitable $Z$ in its support. Empty terms may be discarded.

Set $\sigma=1/2+\nu$, $F(z)=\int_0^\infty W(x)e(\gamma x)x^{z-1}\,dx$ and $B=1+Z/K+|\gamma|K$. Plancherel in $\log x$ gives
$$
 \int_{\mathbb R}\left(1+\frac{|t+2\pi\gamma Z|^2}{B^2}\right)
          |F(\sigma+it)|^2\,dt\ll K Z^{2\nu}.
$$
Indeed the derivative of $x^\sigma W(x)e(\gamma x)$ with respect to $\log x$, after subtracting $2\pi i\gamma Z$ times the function, is bounded by $O(B Z^\sigma)$ on a set of log-length $O(K/Z)$. This centering is why the oscillatory term in (4) depends on the square of the interval length.

Mellin inversion on real part 2 and a shift to $\sigma$ express the smoothed sum by the integral of $L(\sigma+it,\rho)F(\sigma+it)/(2\pi)$ over $t$. The character is nonprincipal and $F$ has rapid vertical decay by smoothness, so the shift crosses no pole and has vanishing horizontal integrals. Applying (3) and weighted Cauchy–Schwarz gives a bound
$$
 \ll_\nu D^\nu Z^\nu\sqrt{K B}\,(2+|\gamma|Z+B)^\nu.
$$
For the second factor in Cauchy–Schwarz, substitute $u=(t+2\pi\gamma Z)/B$ and use the integrability of $(1+|u|)^{2\nu}/(1+u^2)$. Now $KB\ll Y+|\gamma|M^2$ and all quantities raised to $\nu$ are bounded by fixed powers of $p$ times absolute constants. Choosing $\nu$ small in terms of $\xi$ and summing the $O(\log(2M))$ terms proves (4).

## Two rational parameters

Take a signed lift $a$ of $vs$ with $|a|=|vs|_p$. Set $g=\gcd(a,v)$, $w=v/g$, $c=a/g$. Since $v$ and $g$ are prime to $p$, the character in (1) is $\chi(vg)\chi(c+wj)$. Discard a possible zero integer and split into at most two intervals according to $\tau=\operatorname{sign}(c+wj)$. On either interval put $m=\tau(c+wj)>0$, so $m\le 2X$ and $\gcd(m,w)=1$.

Write $\alpha=A/q+\beta$ with integers $A,q$, $1\le q\le\sqrt H$ and $|\beta|\le1$. Group terms by $d'=\gcd(m,wq)$, which divides $q$ and is coprime to $w$. Put $m=d'\ell$ and $R=wq/d'$. Then $\ell$ runs over the units modulo $R$ in a consecutive integer interval $J'$ cut out by the endpoints, subject to $d'\ell\equiv \tau c\bmod w$. Its ambient interval has upper endpoint at most $2X/d'$ and size at most $1+wH/d'\le 2wH/d'$. On the units modulo $R$ expand
$$
 f(\ell)=\mathbf1_{d'\ell\equiv\tau c\bmod w}\,
             e\!\left(\frac{A(\tau d'\ell-c)}{wq}\right)
$$
in multiplicative characters. This is well-defined modulo $R$. The sum of absolute expansion coefficients is at most
$$
        \sqrt{\varphi(R)/\varphi(w)}\le\sqrt{q/d'} .
$$
Indeed reduction of units modulo $R$ to units modulo its divisor $w$ is onto, so the normalized squared norm is $1/\varphi(w)$. Apply Parseval and Cauchy–Schwarz. This includes $w=1$ and $R=1$ with their one-element unit groups.

For each character $\psi$ in the expansion, $\rho=\chi\psi$ is nonprincipal modulo $pR$ by the Chinese remainder theorem, since $p\nmid wq$. Extending by zero on nonunits implements the unit restriction exactly. The residual linear frequency is $\gamma=\tau\beta d'/w$ up to a constant phase. Applying (4) with these parameters and multiplying by the coefficient bound costs
$$
             \ll_\xi \frac{p^\xi}{d'}\sqrt{qX+q|\beta|wH^2}.
$$
The terms in $\sum_{d'|q}1/d'$ cost at most $1+\log q$. This proves the first bound of (1) on taking $q=1$, $A=\beta=0$.

For the second bound it suffices to take $vX\le H^2$, as otherwise the trivial bound $H$ suffices. Let $Q=H\sqrt{v/X}$, so $1\le Q\le\sqrt H$. Dirichlet approximation supplies $q\le\lfloor Q\rfloor$ with $q|\beta|\le1/Q$ (use the $\lfloor Q\rfloor+1$ points on the circle). Then
$$
       qX+q|\beta|wH^2\le QX+vH^2/Q=2H\sqrt{vX}.
$$
This proves the uniform estimate, including phases chosen after seeing the prime.

## From the estimate to Paley discrepancy

When $2H-1\le p$, divide differences by the common step. Extend the convolution kernel by zero outside the cyclic interval starting at $s-H+1$ of length $2H-1$. Its operator norm is the maximum absolute value of its Fourier coefficients in the unnormalized convention. The second bound of (1) applies with the same $v$ and with height at most $2X$. Restriction to the two progressions proves (2). When $2H-1>p$ the full Paley matrix has norm $\sqrt p$ by quadratic character orthogonality, which suffices. Under projective changes the lifts contribute only row and column signs and one global sign. Applying (2) also to the diagonal blocks (choose $v=1$ there), then deleting overlapping sites on the second side, gives the same order of norm for the union. For a subset of size $n\gg H$ its fourth trace is at most this squared norm times $n(n-1)$. The four-site identity gives a density error $O(1/H+p^{2\xi}\sqrt{vX}/H)$. [Finite operator estimate in Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyIntervalSpectrum.lean) · [Four-site formula](paley-four-site-rank.md)

## An application to every row against a Farey set

For $H^2<p$, put
$$
    \mathcal F_H=\{c/d\bmod p:1\le c\le d\le H,\ (c,d)=1\}.
$$
Take any $x=a/b\bmod p$ with coprime integers $a,b$, $b>0$, $r=\max(|a|,b)<p$. For arbitrary complex weights $|h_d|\le1$,
$$
 \left|\sum_{\substack{1\le c\le d\le H\\(c,d)=1}}
                h_d\,\chi(x-c/d)\right|\ll_\xi p^\xi H\sqrt{r+H}.                \tag{5}
$$
The bound also holds for the natural homogeneous brackets $\chi(ad-bc)$, since the extra factors $\chi(b)$ and $\chi(d)$ are a global sign and a denominator weight. The fractions are distinct modulo $p$ by the determinant bound, and $|\mathcal F_H|\asymp H^2$. Indeed the fraction of pairs in the full square with a common divisor greater than one is at most $\sum_{j\ge 2}j^{-2}<1$, and symmetry gives the triangular count.

Consequently for $H\ge p^\epsilon$, $0<\eta\le1$, the ordinary affine sum against any set of rows of height at most $H^{2-\eta}$ has a relative power saving, with arbitrary bounded row weights. Even a single row is allowed. Taking the rows from $\mathcal F_H$ gives a relative $O_\xi(p^\xi H^{-1/2})$ bound. If $H\ge p^{1/4+\epsilon}$ all finite rows are covered by (5) with $r\le\lceil\sqrt p\rceil$, by applying Dirichlet approximation to $x/p$ using an integer lift of $x$, then reducing the fraction. The column weights in (5) may vary by denominator. The estimate does not supply arbitrary numerator-dependent weights.

The reason for the triangular choice $c\le d$ is that the determinant $n=ad-bc$ then lies between two multiples of $d$. Its congruence modulo $b$ separates by finite multiplicative characters. Its size restriction separates by the Fourier transform of a cutoff in $\log(|n|/d)$. Averaging in this last frequency also handles a large numerator with a small denominator.

### Separating the congruence and the size

In the affine sum absorb $\chi(d)$ into $h_d$ and drop the constant $\chi(b)$. Möbius inversion for $(c,d)=1$ replaces $c,d$ by $kc',kd'$, at cost a sum over $1\le k\le H$ with coefficient $\mu(k)\chi(k)$. For a fixed $k$ group $d'$ by $g=(d',b)$, and write
$$
         B=b/g,\qquad d'=gt,\qquad N=\lfloor H/(kg)\rfloor .
$$
Skip empty ranges. Now $1\le t\le N$, $(t,B)=1$. The integer $m=at-Bc'$ satisfies
$$
             m\equiv at\bmod B,\qquad (a-b)t\le m<at .
$$
Conversely these conditions give precisely one integer $c'$ with $1\le c'\le gt$. The determinant after removing $k$ is $gm$. Discard $m=0$, fix its sign $\tau$, and put $j=|m|$. Then $j\le 2rN$ and $(j,B)=1$. All factors except $\chi(j)$ are constants or bounded weights $z_t$ on $t$, prior to imposing the two displayed conditions.

The congruence indicator on units is
$$
       \frac1{\varphi(B)}\sum_{\psi\bmod B}\psi(j)\overline{\psi(\tau a)}\,
                                              \overline{\psi(t)} .
$$
For the size condition take a smooth cutoff $W$ in $\log(j/t)$ agreeing with the exact indicator $a-b\le\tau j/t<a$ on these integer pairs. With $U_0=r/b$ and $\lambda=1/(100rN)$ one can arrange, for every $A>0$,
$$
  |\widehat W(u)|\ll_A
       \min\{\log(2p)/U_0,\;1/|u|\}(1+\lambda |u|)^{-A},
  \qquad \widehat W(u)=\int_{\mathbb R}W(y)e^{-iuy}\,dy.                   \tag{6}
$$
Indeed intersect the signed inequality with the positive ratio axis, omitting an empty range. If a lower endpoint is zero, replace it by $1/(2N)$. A positive integer endpoint $h$ has log-distance at least $1/(2rN)$ from any distinct sampled ratio, since $|j-ht|\ge1$ and $\max(j,ht)\le2rN$. Move each log-endpoint by $\lambda$ to include or exclude equality as prescribed, and convolve the indicator with a fixed smooth unit-mass bump scaled to radius $\lambda/2$. Its interval length before smoothing is $O(\log(2p))$ when $r\le2b$ and $O(b/r)$ when $r>2b$, since in the latter case both endpoints have magnitude at least $r/2$. The elementary Fourier transform of an interval and rapid decay of the bump give (6).

### The two factors in the Mellin integral

Fourier inversion of $W$ and the character expansion give an average of products of
$$
       D_\psi(u)=\sum_{j\le2rN}\chi(j)\psi(j)j^{iu},\qquad
       T_\psi(u)=\sum_{t\le N} z_t\overline{\psi(t)}t^{-iu},
$$
with coefficient of modulus $|\widehat W(u)|/(2\pi)$ in the integral. Orthogonality extends both factors by zero on nonunits. Since $p\nmid B$, $\chi\psi$ is nonprincipal modulo $pB$. The proof of (4) at $\gamma=0$ with $L(z,\rho)$ replaced by $L(z-iu,\rho)$ gives
$$
             |D_\psi(u)|\ll_\nu p^{O(\nu)}\sqrt{rN}\,(2+|u|)^\nu .
$$
The constants can depend on $\nu$. This uses $(2+|s-u|)^\nu\le (2+|s|)^\nu(2+|u|)^\nu$ in (3). For $T$ we have, for $U\ge1$,
$$
    \frac1{\varphi(B)}\sum_{\psi\bmod B}\int_{-U}^{U}|T_\psi(u)|^2\,du
       \ll N\big(U+(N/B)\log(2N)\big).                                    \tag{7}
$$
In fact the diagonal costs at most $2UN$. Orthogonality restricts the remaining pairs to $t\equiv t'\bmod B$. Each integral is at most $2/|\log(t/t')|\le2N/|t-t'|$, so summing the nonzero multiples of $B$ proves (7).

Use first $|u|\le U_0$, then $U/2<|u|\le U$ for $U=2^j U_0$, $j\ge1$. On each piece (6) is bounded by $O_A(\log(2p)U^{-1}(1+\lambda U)^{-A})$. Cauchy–Schwarz in $u,\psi$ and (7) bound the integral of the mean absolute $T$ by
$$
       \ll U\sqrt{N\big(1+N\log(2N)/(BU)\big)} .
$$
Since $BU\ge r/g$ and $Ng\le H$, the term $N/(BU)$ is at most $H/r$. With $A=2$ the sum over dyadic $U$ of $(2+U)^\nu(1+\lambda U)^{-2}$ is $O_\nu((rN)^\nu)$. Combining the estimates and taking $\nu$ sufficiently small gives a total $O_\xi(p^\xi N\sqrt{r+H})$ for the chosen $k,g$ and sign. Finally $\sum_{k\le H}\sum_{g|b}N\le H(1+\log H)(1+\log b)$, so the adjustable power absorbs both logarithms. This proves (5).

## Why a universal offset argument fails

The tempting inference that each relative shift can be put into this range by a suitable dilation fails by counting. Even to achieve $vX\le H^2$ one needs $v\le\sqrt H$ and $|vs|_p\le H^2/v$. There are at most
$$
      \sum_{v\le\sqrt H}(1+2H^2/v)\ll H^2\log(2H)
$$
such offsets. Even the weaker $X\le H^2$ requires $v\le H$ and covers at most $H(1+2H^2)$ offsets. Thus for $H=\lceil p^\epsilon\rceil$ with $0<\epsilon<1/4$ both sets have density tending to zero. Arbitrary translated intervals still require an additional idea, even before considering general prescribed sets. [Equivalence for two independent starts](paley-interval-criterion.md)

Other recent results have different quantifiers. Kerr, Punch and Trudgian remove a logarithm from the prime-modulus Burgess estimate. Its power threshold still tends to $1/4$. Munsch, Shparlinski, Sun and Xiao treat prescribed shifts averaged over primes. The fixed-prime, arbitrary-shift polynomial-length estimate is the missing interval case here. [Prime-modulus Burgess estimates](https://arxiv.org/abs/2611.08816) · [Large sieve for shifted intervals](https://arxiv.org/abs/2604.23661)
