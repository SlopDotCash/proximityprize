# Moving the additive shift by common powers

Suppose $p$ is an odd prime. Let $I,J$ be integer boxes, each
a product of intervals of the form $[0,L)\cap\mathbb Z$. Let
$G:\mathbb Z^r\to\mathbb F_p^\times$ and
$H:\mathbb Z^s\to\mathbb F_p^\times$ be homomorphisms injective
on their respective boxes. Thus each box parametrizes a proper
generalized geometric progression. The two ranks are bounded,
and the generators can be unrelated.

For $\alpha,\beta,t\ne0$, real phase vectors $\phi,\theta$ of
the corresponding ranks, $e(v)=\exp(2\pi i v)$ and the quadratic
character $\chi$ extended by zero, put
$$
 \Delta=\left|\mathbb E_{i\in I,j\in J}
         e(i\cdot\phi+j\cdot\theta)
         \chi(\alpha G(i)-\beta H(j)-t)\right|.
$$
For every $\epsilon>0$ we have
$$
      \min(|I|,|J|)\ge p^{5/16+\epsilon}
        \quad\Longrightarrow\quad \Delta\ll p^{-\delta}             \tag{1}
$$
for some $\delta>0$ depending only on $\epsilon$ and the rank bound.
This has the following consequences.

* Two prescribed multiplicative cosets at **distinct additive
  centers** satisfy (1) with any multiplicative character weight
  on each. Their orders may differ.
* For the [prescribed-product list and MCA families](paley-rectangular-trace.md#applying-the-alternative)
  the **ordinary mean** now saves a power at grid size
  $h\ge p^{5/32+\epsilon}$ for unrelated off-grid evaluation points,
  with the same density and distinct-center hypotheses as there.
  This uses the coset alternative on both sides and the existing
  $2/13$ estimate if either side has a smaller maximum atom.
  Either label-counting convention is allowed on either side.

The earlier [weighted estimate](paley-rectangular-trace.md) permits
an arbitrary bounded weight on one progression. The large common
power argument below needs a linear phase on each exponent box.
The nonzero difference of additive centers is essential.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCommonPowers.lean)
proves the mixed trace inequality (2) for arbitrary finite abelian
groups, including both expansions and the cubic identity.
The [probe](../../../scripts/probes/probe_paley_common_powers.py)
checks 126 weighted inequalities and 2,204 common shifts.
The character, incidence and asymptotic arguments are written.

## Why move the shift?

Suppose both progressions have about $N$ elements. If there are few
shared powers, the [shifted ratio estimate](paley-ratio-compression.md#a-concentration-bound-for-shifted-ratios)
already disperses the arguments of the character. When there are
many, multiplying both sides by a common power makes the shift
range over a large set. Now the two original full progressions
supply the differences, and the common powers only need to supply
the character average. The two progressions can have different
multiplicative structure. The following mixed estimate is the
reason the same exponent works in that case.

## A difference estimate for two sets

Write $\lesssim$ for an inequality allowing a fixed power of $\log(2p)$.
Let $B,C\subseteq\mathbb F_p^\times$ have sizes comparable to
$N\le\sqrt p$ with $|BB|,|CC|\ll N$. For nonnegative real functions
$b,c$ on an additive finite abelian group and $0\le f\le1$, write
$$
 r_b(z)=\sum_x b(x)b(x+z),\quad T(u,v)=\sum_x b(x)c(x-u)c(x-v),
 \quad L=\sum_{x,y}b(x)c(y)f(x-y).
$$
Then
$$
 L^8\le\left(\sum c\right)^4\left(\sum b\sum f\right)^2
       \left(\sum_z r_b(z)r_c(z)^2\right)
       \left(\sum_{u,v} f(u)f(v)r_b(u-v)^2\right).                  \tag{2}
$$
Indeed take $F(x,w)=\sum_u f(u)c(x-u)b(w+x-u)$. Then
$$
 \begin{aligned}
 \sum_{x,w}b(x)f(w)F(x,w)&=\sum_y c(y)\left(\sum_x b(x)f(x-y)\right)^2,\\
 \sum_{x,w}b(x)F(x,w)^2&=\sum_{u,v}f(u)f(v)T(u,v)r_b(u-v),\\
 \sum_{u,v}T(u,v)^2&=\sum_z r_b(z)r_c(z)^2 .
 \end{aligned}
$$
Use Cauchy–Schwarz on $L$, then on the first line with measure
$b(x)$, then on the second line with measure $f(u)f(v)$, dropping
this last weight from the $T^2$ term. This gives (2).

Now let $b,c,f$ be the indicators of $B,C,P$, where $P$ has size
$l$ and receives a fraction $\eta$ of the differences $B-C$.
We claim
$$
               \eta^8 N^{16/3}\lesssim\max(l,N)^{10/3}.              \tag{3}
$$
Enlarge $P$ to $N$ if needed. We can assume $N\le l\le N^{8/5}$,
as the claim for larger $l$ is trivial. The [ordinary difference
argument](paley-ratio-compression.md#a-spectral-estimate-for-ordinary-differences)
gives $\sum_z r_b(z)^3,\sum_z r_c(z)^3\lesssim N^3$ separately.
By Hölder the mixed cubic factor in (2) is $\lesssim N^3$ as well.

For clarity, write $Z_q=\{z:q\le r_b(z)<2q\}$ for dyadic $q\ge1$.
Multiplying the witnesses by each element of $B$ gives
$|BZ_q|\ll\min(N^2/q,N^3/q^3)$ by the same difference tail applied
to $BB$. This uses $|B^3|\ll N$ by the [small product
bound](paley-ratio-compression.md#product-set-bookkeeping).
Each $u,v\in P$ with $u-v\in Z_q$ supplies $|B|$ incidences of
$(1/j,v)$ on $y=u-j(u-v)x$, $j\in B$. Each incidence determines
$u,v,j$, with $j(u-v)\in BZ_q$. Divide
[Lewko's incidence bound](https://arxiv.org/pdf/2609.27023#page=2)
by $|B|$ to bound the number of pairs by a constant times
$$
       N^{-1/3}l^{4/3}|BZ_q|^{2/3}+l+l|BZ_q|/N+l^2|BZ_q|/p.
$$
Multiply by $4q^2$ and sum dyadically. Since $q^2|BZ_q|\ll N^{5/2}$
and $q^3|BZ_q|\ll N^3$, the last factor in (2) is
$\lesssim N^{5/3}l^{4/3}+N^2 l+N^{5/2}l^2/p
\ll N^{5/3}l^{4/3}$ in the stated range.
Substituting $L\asymp\eta N^2$ gives (3). There was no need
to place $B$ and $C$ in a single set of small doubling.

## Working with exponent boxes

It suffices to consider $|I|,|J|\asymp N$ with $N\le\sqrt p$ and
$N\ge p^{5/16+\epsilon'}$ for a fixed $\epsilon'>0$.
Indeed choose $N=\lfloor\min(|I|,|J|,\sqrt p)\rfloor$, reducing
the exponent margin if needed. For each box keep whole coordinates
until multiplying by the next length would reach $N$. If the
accumulated size is $v$, tile that next coordinate by intervals
of lengths between $\lceil N/v\rceil$ and $2\lceil N/v\rceil$
and fix the remaining coordinates. This gives volumes between
$N$ and $4N$. Translate each box to the origin, absorbing constants
in the phases and scales. Average the resulting block estimates.

Fixed enlargements of a proper exponent box can be tiled by boundedly
many translates of subsets of the box. Their images thus have bounded
multiplicity and size $O(N)$, including when exponents wrap.
All product sets of bounded order of a progression or its inverse
also have size $O(N)$.

We use the following elementary window calculation. On a fixed
enlargement, a test that an exponent sum or difference belongs to
a prescribed box is a sum of products of two linear phases with
total absolute coefficient $\lesssim1$. For each coordinate take
a cyclic period larger than twice the entire range of the arguments
and the tested interval, of size $O(L)$ for that coordinate length
$L$. Expand the interval indicator by finite Fourier inversion.
The normalized coefficients at frequency $j$ have modulus at most
$\min(L,1/(2\|j/q\|))/q$ for period $q$ (use $L/q$ at zero).
Summing costs $O(\log(2L))$. Multiply over the boundedly many
coordinates. This uses integer exponents before reduction in the
field. In particular it imposes no injectivity beyond the original boxes.

For a set $D$ of $d$ distinct field elements, complex weights
$|c_q|\le1$, and a fixed positive integer $r$, put
$F(z)=d^{-1}\sum_{q\in D}c_q\chi(z-q)$. Then
$$
                   \sum_z|F(z)|^{2r}\ll_r \sqrt p+p/d^r .            \tag{4}
$$
Indeed in the expansion all-even tuples have at most
$(2r-1)!!d^r$ choices. Every other tuple gives a nonsquare product
of linear forms with at most $2r$ distinct roots, so apply the
[Weil bound](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14).
If the right side is $O(\sqrt p)$ and the average of $|F|$ for some
argument law is at least $\sigma$, the set $P=\{|F|\ge\sigma/2\}$
has cardinality $O(\sqrt p\,\sigma^{-2r})$ and receives mass at
least $\sigma/2$.

## Few shared powers

Write $A=\alpha G(I)$, $Y=\beta H(J)$, $X=Y/Y$, and set
$$
 D=(A/A)^2\cap(X/X)^2,\qquad d=|D|.
$$
First suppose $d\le N^{2/5}$. Introduce $j'\in J$ uniformly, and
write $j=k+j'$ with $k\in J-J$. The original sum is the average
over $i,j',k$ with window $1_J(k+j')$, times $|J-J|/|J|$.
Factor the phases and the window as above. Since
$$
  \chi(a-t-H(k)\beta H(j'))=
  \chi(H(k))\chi((a-t)/H(k)-\beta H(j')),
$$
each Fourier mode is bounded by a constant times the mean of
$|F((a-t)/x)|$ for uniform $a\in A,x\in X$, with $F$ as in (4)
on $Y$. Here the image of $k$ has bounded multiplicity. This step
even allows an arbitrary bounded first weight.

With $r=2$ the right side of (4) is $O(\sqrt p)$. If the mean
is $\sigma>0$, the [shifted ratio estimate](paley-ratio-compression.md#a-concentration-bound-for-shifted-ratios)
gives
$$
        \sqrt p\,\sigma^{-4}\gtrsim |P|
          \gtrsim \sigma^2 N^{5/3}d^{-1/6}
          \ge \sigma^2 N^{8/5}.
$$
This saves a power because $N^{8/5}\ge\sqrt p\,p^{8\epsilon'/5}$.

## Many shared powers

Otherwise choose for each $q\in D$ integer vectors $a_q,b_q$ with
$q=G(a_q)=H(b_q)$ in $2(I-I)$ and $4(J-J)$ respectively, where
the multiples of boxes denote iterated sumsets. Such vectors exist
by the definition of $D$. For every $i,j$ the exact identity
$$
 \chi(\alpha G(i)-\beta H(j)-t)
    =\chi(q)\chi(\alpha G(i+a_q)-\beta H(j+b_q)-tq)
$$
allows averaging over $q$. Put $k=i+a_q$, $l=j+b_q$ and sum on
the enlarged boxes $I'=I+2(I-I)$ and $J'=J+4(J-J)$ with windows
$1_I(k-a_q)1_J(l-b_q)$. The phase is now
$e(k\cdot\phi+l\cdot\theta)e(-a_q\cdot\phi-b_q\cdot\theta)$.
Expand the windows as above. For each mode, taking absolute values
after averaging over $q$ bounds the contribution by a constant
times the average of
$$
                    |F(b-c)|,\qquad b\in\alpha G(I'),\ c\in\beta H(J'),
$$
with $F$ as in (4) on $tD$. The enlarged images have bounded
multiplicity, sizes comparable to $N$ and separately bounded
multiplicative doubling. The assumption $t\ne0$ keeps all $d$
shifts distinct. Since $d^4>N^{8/5}\ge\sqrt p$, take $r=4$ in (4).

If the resulting mean is $\sigma>0$, (3) gives
$$
       \sigma^{12/5} N^{8/5}\lesssim
               \max(N,|P|)\ll\sqrt p\,\sigma^{-8}.
$$
Again this saves a power. Summing the Fourier absolute coefficients
costs only logarithms, proving (1).

## Multiplicative convolutions of general small-doubling sets

The proof also gives a weighted result without exponent boxes.
Let $A,Y\subseteq\mathbb F_p^\times$ have sizes comparable to
$p^{5/16+\epsilon}\le N\le\sqrt p$ and satisfy $|AA|,|YY|\ll N$.
For $f,g$ supported on $A,Y$ let $\|f\|_{\mathcal A}$ be the sum
of absolute multiplicative Fourier coefficients, normalized using
the uniform probability measure on $\mathbb F_p^\times$. Then
$$
  \frac1{N^2}\left|\sum_{a,b} f(a)g(b)\chi(a-b-t)\right|
      \ll p^{-\delta}\|f\|_{\mathcal A}\|g\|_{\mathcal A}.           \tag{5}
$$
For few shared powers retain $X=Y/Y$ and expand $g(xb')$ with
$x\in X,b'\in Y$. Each $b$ in its support occurs $|Y|$ times.
Every Fourier mode factors, so the same shifted ratio calculation
works using $|f|\le\|f\|_{\mathcal A}$.

For many shared powers use the identity
$$
 \sum_{a,b} f(a)g(b)\chi(a-b-t)
 =\mathbb E_{q\in D}\chi(q)\sum_{x\in AD,y\in YD}
         f(x/q)g(y/q)\chi(x-y-tq).
$$
Each pair of Fourier modes separates between $x,y$ and $q$.
The sets $AD,YD$ have size comparable to $N$ and separately bounded
doubling by the [fixed product estimates](paley-ratio-compression.md#product-set-bookkeeping),
since $D$ lies in a bounded product of quotients of each set.
Use (3) and (4) exactly as in the large branch above and sum the
absolute Fourier coefficients. This proves (5).

For example take independent uniform $a,a'\in A$ and $b,b'\in Y$.
For arbitrary complex weights of modulus at most one,
$$
       \left|\mathbb E\,u(a)v(a')w(b)z(b')\chi(aa'-bb'-t)\right|
                   \ll p^{-\delta}.                                \tag{6}
$$
Indeed the weighted law of $aa'$ multiplied by $N$ has Fourier norm
at most $N/|A|$. Its Fourier coefficients are $N/(p-1)$ times
products of the two normalized weighted character averages on $A$.
Apply Cauchy–Schwarz over the characters and orthogonality. Use the
same calculation on the other side, then (5) for $AA,YY$.
An arbitrary weight depending jointly on $(a,a')$ need not factor.

The argument needs both a way to move the shift and control of the
resulting differences. A generic sparse set need not have many
multiplicative symmetries, and a Fourier expansion of arbitrary
membership weights on a larger progression may cost a power. Neither
step gives a general discrepancy bound on such a set.
