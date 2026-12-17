# How many representations can a translated union lose?

Let $X,Y$ be nonempty subsets of $\mathbb F_p^\times$, with $p$
an odd prime. In the [translated union formula](paley-translated-unions.md)
write $\Delta$ for the largest absolute normalized character sum
over complex vertex weights of modulus at most one, and $b_0$ for
the signed mean with unit weights. Here we prove that for every
$\epsilon>0$ there exist $\kappa,\delta>0$ such that
$$
 \begin{gathered}
 \min(|X|,|Y|)\ge p^{150/409+\epsilon},\quad
 |XX|\le p^\kappa|X|,\quad |YY|\le p^\kappa|Y|\\
 \Longrightarrow\quad
 T(A+X,B+Y)=\frac{|A\cap B|}{|A||B|}T(X,Y)
                    +O_\epsilon(p^{-\delta}),\qquad T=b_0,\Delta. \tag{1}
 \end{gathered}
$$
The parents $A,B$ are arbitrary nonempty sets, even chosen
after $X,Y$. All averages are over ordinary sets. This lowers
the sufficient size exponent from $3/8$ to about $0.366748$.
The [fourth-moment improvement](#a-fourth-moment-improvement)
below reaches $15/41+\epsilon$, about $0.365854+\epsilon$.
It gives a power saving for disjoint parents or when either
parent has size at least a fixed positive power of $p$.
The matching term may still contain the entire original problem
for the structured pair $X,Y$.

The difficulty is that choosing just one representation per
label can concentrate the weights on a small fraction of each
translate. We bound the lost fraction through the spectrum of
the matrix of intersections. For the difficult case of two
large losses we then work with one common character matrix and
count overlaps of its row sets. We obtain two estimates on the
same overlaps by counting maps and by comparing pairs of maps.

This is a written proof. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyTranslateGram.lean)
checks the injection into incidences, the equation for relative
maps and the recovery of the slope parameters. The external
incidence theorem and the asymptotic estimates are used on paper.
A [finite probe](../../../scripts/probes/probe_paley_translate_gram.py)
checks incidence recovery, copy counts, the relative-map equation,
the Gram identity and the exponent arithmetic.

## Parameters and incidence estimates

Write
$$
 \begin{array}{llll}
 m=|X|,&a=|A|,&M=|U|,\ U=A+X,& G=am/M,\\
 n=|Y|,&b=|B|,&L=|V|,\ V=B+Y,& F=bn/L .
 \end{array}
$$
If (1) fails for fixed $\epsilon$, take $\kappa,\delta\to0$
to get a sequence of growing primes with doubling $p^{o(1)}$
and error at least $p^{-o(1)}$. Pass to a subsequence where
all logarithmic sizes divided by $\log p$ have limits. We
write $\lesssim$ for an upper bound up to $p^{o(1)}$ and use
$\gtrsim$ for its reverse. We may assume $M,L\lesssim\sqrt p$.
Otherwise the [large-side bound](paley-geometric-sumsets.md#large-sides-and-longer-lengths)
saves a power on the left of (1). For the right, either some
parent has polynomial size, or $M\le am,L\le bn$ give a
large side already for the original pair.

We use [Lewko, Theorem 1, equation (2)](https://arxiv.org/pdf/2609.27023#page=2).
For a set $S$ of size $s\lesssim\sqrt p$, let
$r_S(c,t)=|S\cap(cS+t)|$, where $c\ne0$. Then
$$
             \sum_{c,t:\ r_S(c,t)\ge2} r_S(c,t)^3\lesssim s^4.      \tag{2}
$$
The [dyadic argument](paley-shifted-energy.md#amplifying-the-energy-at-a-prescribed-center)
includes the density term when $s>\sqrt p$. In particular, if
$N_S(v)$ counts ordered distinct triples $(x,y,z)$ in $S$
with $(x-y)/(x-z)=v$, then $\sum_v N_S(v)^2\lesssim s^4$.
Two such triples with the same ratio determine one affine map
taking the first to the second.

## The spectrum of the intersection matrix

Write $r(d)=|X\cap(X+d)|$. For dyadic $q\ge1$ put
$D_q=\{d\ne0:q\le r(d)<2q\}$. We have
$$
  \max_{d\ne0}r(d)\lesssim m^{2/3},\qquad
  |X^jD_q|\lesssim T_q:=\min(m^2/q,m^3/q^3),\quad j=1,2.            \tag{3}
$$
Here $X^j$ denotes a product set. The first bound is the
[line argument](paley-translated-unions.md#a-deterministic-decomposition)
on $XX\times XX$. For the second, every listed difference
has at least $q$ representations on $W=X^{j+1}$. Both $W$
and $XW$ have size $\lesssim m$ by
[Plünnecke–Ruzsa, Theorem 1.2](https://arxiv.org/pdf/1101.3507#page=2).
Use points $XW\times X^jD_q$ and lines $y=x/u-w$ with
$u\in X,w\in W$. Writing $D=|X^jD_q|$, these supply at least
$mqD$ incidences. The linear point and density terms are
$\lesssim mD$ since $m^2\lesssim p$. If $q$ has positive
limiting exponent they are absorbed, giving
$D\lesssim m^3/q^3+m/q$. For all smaller levels the direct
pair count $D\lesssim m^2/q$ suffices. Equivalently the
absorption cutoff is $p^{o(1)}$, uniform in the levels.

For $v\ne0,1$ put
$$
       s(v)=\max_{d\ne0} r(d)r(vd)r((1-v)d).
$$
We claim
$$
                        \sum_v s(v)^2\lesssim m^{14/3}.             \tag{4}
$$
Fix three levels $q_i$ and for each contributing ratio fix
one maximizing witness $d_1=d_2+d_3$ with $d_i\in D_{q_i}$
and $v=d_2/d_1$. Each $j,k\in X$ produces the incidence
$$
                 (1/k,jd_2)\ \in\ \{y=jd_1-jkd_3x\}.
$$
The point and line recover $k$, then $v$ as the ordinate
divided by the intercept, then $j$ from the fixed witness.
This works even when some of the lines coincide.

The number of possible points is $P\lesssim m T_{q_2}$
and the number of lines is $J\lesssim T_{q_1}T_{q_3}$.
Divide the incidence bound by $m^2$ and multiply by
$(q_1 q_2 q_3)^2$. Using $q^3 T_q\le m^3$,
$q^2T_q\le m^{5/2}$ and (3), the four contributions are

| Term before scaling | Bound after scaling |
|---|---|
| $(PJ)^{2/3}$ | $m^{14/3}$ |
| $P$ | $m^{25/6}$ |
| $J$ | $m^{13/3}$ |
| $PJ/p$ | $m^{13/2}/p\lesssim m^{9/2}$ |

There are only logarithmically many levels per difference.
This proves (4).

The matrix $W=(r(u-v))_{u,v\in A}$ is the Gram matrix of
the indicators of $u+X$. Write $\Lambda$ for its top
eigenvalue. The constant vector and Cauchy–Schwarz give
$\Lambda\ge am^2/M=mG$. Expanding the trace over distinct
triples, then using (2) and (4), gives
$$
 \operatorname{tr}((W-mI)^3)
       \le\sum_v N_A(v)s(v)\lesssim a^2m^{7/3}.
$$
If $\Lambda\ge2m$, positivity of $W$ and (3) give
$$
 \begin{aligned}
 \Lambda^3/4&\le\operatorname{tr}(W(W-mI)^2)\\
 &\lesssim a^2m^{7/3}+a m^{5/3}\Lambda .
 \end{aligned}
$$
Indeed the correction is $m$ times the sum of squares of
off-diagonal entries, and all entries together sum to at
most $a\Lambda$. Thus
$$
 \Lambda\lesssim m+a^{2/3}m^{7/9}+a^{1/2}m^{5/6},\qquad
 G\lesssim1+M^2/m^{8/3}.                                           \tag{5}
$$
For the second inequality substitute $a=GM/m$ in the
three alternatives. The last gives $G\lesssim M/m^{4/3}$,
absorbed by the displayed bound. The same proof bounds $F$.
Also, when $A=X$, the sum of entries is the additive energy,
so every such multiplicatively structured $X$ satisfies
$$
                          E_+(X)\lesssim m^{22/9}.                 \tag{6}
$$

## Slices when one representation ratio is small

Orient so that $F\lesssim1$ if either ratio is subpolynomial.
Choose one representation of each element of $U$ and $V$.
Write $X_i\subseteq X$, $Y_j\subseteq Y$ for the assigned
slices at $i\in A,j\in B$, of sizes $h_i,l_j$. Omit empty
slices. For $i\ne j$, put $t=j-i$ and let $D_{ij}$ be the
operator norm of $(\chi(x-t-y))_{X_i\times Y}$ divided by
$\sqrt{h_i n}$. Then
$$
                        D_{ij}^{12}\lesssim\frac{pm^2}{nh_i^4}.      \tag{7}
$$
Indeed remove $t$ from the row set if present. Apply
[the shifted Gram estimate, equations (2) and (3)](paley-shifted-energy.md#a-finite-estimate-for-the-character-matrix)
with $I=Y^{-1}$ and $k=3/2$. The proof works for this $k$
since the Jensen powers are at least one, $4k=6$ is even
and $|I|^3\ge p$. The shifted multiplicative energy of the
remaining slice is bounded by that of $X\setminus\{t\}$,
which is $\lesssim m^2$ by the maps $z\mapsto xz$, $x\in X$,
into $XX\cup tX$. Their centers $xt$ are distinct since
$t\ne0$. The removed row costs at most $h_i^{-1/2}$ in norm,
whose twelfth power is absorbed even if the slice is a singleton.

For arbitrary allowed weights the absolute unnormalized sum
on this block is at most $D_{ij}h_i\sqrt{nl_j}$. Define
$\Delta_{\ne}$ by retaining only blocks with $i\ne j$ and still
dividing by $ML$. Use $\sum_i h_i^{2/3}\le a^{1/3}M^{2/3}$
and $\sum_j\sqrt{nl_j}\le L\sqrt F$ in (7) to get
$$
 \Delta_{\ne}^{12}\lesssim F^6\frac p{nm^2}G^4
              \lesssim \frac{p}{nm^2}+\frac{p^5}{nm^{38/3}}.        \tag{8}
$$
By (5) this saves a power for size exponent above $15/41$.

If either parent has polynomial size then $\min(m/M,n/L)$
saves a power. Indeed apply (3) and inclusion-exclusion to
a subset of $\min(a,\lfloor m^{1/4}\rfloor)$ centers for
$A$, and similarly for $B$. This minimum bounds the total
relative weight of the matching blocks, since
$\sum_{i\in A\cap B}h_i l_i\le\min(mL,nM)$. The target
main term is also power-small. If both parents have
subpolynomial size, (3) instead bounds the fraction discarded
on passing from labelled to ordinary sets by
$\lesssim m^{-1/3}+n^{-1/3}$. On the labelled sets, all
distinct-center blocks save a power by (7) with $h_i=m$.
The matching blocks are disjoint copies with simultaneous
optimal weights, giving exactly the right main term in (1)
by the [matching argument](paley-translated-unions.md#a-deterministic-decomposition).

## Counting all copies together

We may now suppose both $G$ and $F$ grow polynomially and
orient so that $L\le M$. By (5)
$$
                 b\lesssim L^3/n^{11/3},\qquad F\lesssim L^2/n^{8/3}. \tag{9}
$$
In particular $b\lesssim n^{127/300}$ under the size
assumption at exponent $150/409$. It is enough to prove
a power saving for $\Delta(U,V)$.

Set $I=YY$ and consider the $nb$ copies $Z_{y,j}=y(U-j)$
for $y\in Y,j\in B$. Let $D(Z,I)$ be the normalized
operator norm on these two sets and
$$
                    H(z,w)=\mathbb E_{i\in I}\chi((z-i)(w-i)).
$$
With one chosen representation $v=j+y'$ per column as above,
the same weighted sum is obtained up to the global sign $\chi(y)$
on replacing $u$ by $y(u-j)$ and $y'$ by $yy'$ in its $j$th
slice. Extend the column weights by zero on $I$ outside
$yY_j$. That slice has absolute sum at most
$M\sqrt{|I|l_j}D(Z_{y,j},I)$. Sum over $j$, average over
$y$ and use Cauchy–Schwarz and $\sum_j l_j=L$ to obtain
$$
              \Delta(U,V)^2\lesssim F\mathbb E_{y,j}D(Z_{y,j},I)^2 .
$$
Separate the diagonal in the normalized Gram matrix $H/M$
on each copy before applying the Frobenius bound to the rest.
Power means give
$$
 D(Z,I)^6\ll M^{-3}+M^{-2}\sum_{z,w\in Z,\ z\ne w}|H(z,w)|^3.
$$
The [complete sixth moment](paley-shifted-energy.md#a-finite-estimate-for-the-character-matrix)
is $\sum_{z,w}|H(z,w)|^6\ll p$ since $|I|^3\ge p$.
If $\lambda(z,w)$ counts the copies containing both labels,
Jensen followed by Cauchy–Schwarz thus gives
$$
 \Delta(U,V)^{12}\lesssim F^6\left(M^{-6}
                   +\frac{p\sum_{z\ne w}\lambda(z,w)^2}{n^2b^2M^4}\right).
$$

Put $C=Y/Y$ and let $\pi$ be the law of the random map
$$
                 g(z)=cz+u-cv,\qquad (c,u,v)\text{ uniform in }C\times B^2 .
$$
For a given ratio $c$ there are at most $n$ ordered pairs
of multipliers yielding it. The intersection of any two
copies, after undoing the first change of variables, has size
$r_U(g)=|U\cap gU|$. Thus
$$
 \sum_{z\ne w}\lambda(z,w)^2
 \le n\sum_{c\in C,t\in\mathbb F_p} r_B(c,t)r_U(c,t)(r_U(c,t)-1).
$$
As $n\le|C|\lesssim n$, we obtain
$$
 \Delta(U,V)^{12}\lesssim F^6(M^{-6}+pM^{-2}T_*),\qquad
 T_*=\mathbb E_\pi\mathbf1_{\{r_U(g)\ge2\}}(r_U(g)/M)^2 .            \tag{10}
$$
The contribution with $r_B(g)\ge2$ satisfies
$$
 T_{\rm mult}\lesssim\frac{(b^4)^{1/3}(M^4)^{2/3}}{nb^2 M^2}
                   =\frac{M^{2/3}}{nb^{2/3}}                        \tag{11}
$$
by Hölder and (2). For $r_B(g)=1$ one cannot use (2) on the
centers. Just taking their count $O(|C|b^2)$ in place of
$b^4$ in (11) would give the sufficient exponent $39/106$.

## Keeping slope restrictions at two opposite positions

Group the singleton maps $r_B(g)=1$, $r_U(g)\ge2$ by
$r_U(g)/M\in[\tau,2\tau)$ on dyadic levels. Let $\mu$ be
the restriction of $\pi$ to one level, of mass $w>0$.
For each $u,v\in B$ write $S_{uv}$ for the slopes retained
on that level. Then $\mathbb E_{u,v}|S_{uv}|=w|C|$.
Let $D\mu$ be the measure on $g_1^{-1}g_2$ induced by
$\mu\otimes\mu$. Its counting norm satisfies
$$
        \|D\mu\|_2^2\lesssim n^{-1}(b^{-4}+w^{1/2}n^{-3/2}).         \tag{12}
$$

Indeed four maps satisfy $g_1^{-1}g_2=g_3^{-1}g_4$ only if,
writing $s=c_1/c_3$, we have $c_2=sc_4$ and
$$
     (u_2-u_1)-c_2(v_2-v_4)+c_1(v_1-v_3)-s(u_4-u_3)=0 .
$$
Multiply by every $k\in C$. The coefficients
$$
        (z_0,z_1,z_2,z_3)=k(1,c_1,c_2,s)\in H_0^4,\qquad H_0=C^3
$$
recover all slopes and $k$ by division. Here $C=C^{-1}$
contains one, and $|H_0|\lesssim n$. In counting coefficient
tuples, keep $z_1/z_0\in S_{u_1v_1}$ and $z_2/z_3\in S_{u_4v_4}$.
For any fixed eight parent labels the coefficient count
is divided by $|C|^5$ for the four random slopes and the
additional multiplier. We then average over the eight labels
independently. In particular the four displayed parent
differences use disjoint pairs of coordinates.

For nonzero $\alpha,\beta$ define
$$
 R_S(t)=\#\{(x,y)\in H_0^2:\alpha x+\beta y=t,\ y/x\in S\}.
$$
The same incidence proof as (3), now with multipliers $C$
and set $\alpha H_0\cup(-\beta H_0)$, gives
$\sum_t R_S(t)^3\lesssim n^3$ by dyadic summation. The zero
value contributes at most $|H_0|^3$ separately. As
$\sum_t R_S(t)\le |H_0||S|$, Cauchy–Schwarz gives
$\sum_t R_S(t)^2\lesssim n^2 |S|^{1/2}$.

When all four differences are nonzero, use this bound on
the pairs $(z_0,z_1)$ and $(z_3,z_2)$ and apply Cauchy–Schwarz
to the common value up to sign. The resulting count is at most
$$
              \lesssim n^2(|S_{u_1v_1}||S_{u_4v_4}|)^{1/4}.
$$
After dropping the condition on the differences in this upper
bound, the two pairs of labels are independent. Averaging gives
$\lesssim w^{1/2}n^{5/2}$.

If exactly three differences are nonzero, the unrestricted
cubic bound on a pair and Hölder give $\lesssim n^{5/3}$
choices on the three constrained coordinates. The fourth is
free. With two nonzero differences one coordinate determines
another. One nonzero difference is impossible. Thus the
remaining contributions after dividing by $|C|^5$ are
$$
             \lesssim n^{-1}
                (b^{-1}n^{-4/3}+b^{-2}n^{-1}+b^{-4}).
$$
Each zero difference costs $1/b$. Since $b\lesssim n^{127/300}$
and $127/300<4/9$, this proves (12).

## Using the two overlap estimates

First $w|C|b^2$ distinct maps of the given level have at
least $M\tau$ hits, hence by (2)
$$
                 w\tau^2\lesssim w^{1/3}(M/(nb^2))^{2/3}.           \tag{13}
$$
Second, Cauchy–Schwarz against the indicator of $U$ gives
$$
  (wM\tau)^2\le M\sum_g D\mu(g)r_U(g).
$$
Indeed the sum on the right after removing $M$ is the squared
norm of $\sum_g\mu(g)\mathbf1_{gU}$. Terms with $r_U<2$ cost
at most $w^2$. For the rest, take the cube root of the product
of the mass $w^2$, the squared norm in (12) and the cubic sum
in (2), by [Hölder](../../../ArkLib/Research/ProximityGap/Frontier/PaleyAffineEnergy.lean).
Thus
$$
 w\tau^2\lesssim M^{-1}
       +w^{-1/3}(M/(nb^4))^{1/3}
       +w^{-1/6}(M/n^{5/2})^{1/3}.                                  \tag{14}
$$
If the second term dominates, take its geometric mean with
(13). If the third dominates, use weight $2/3$ on that term
and $1/3$ on (13). Both choices remove $w$. Summing over
the levels and including (11) yields
$$
 T_*\lesssim M^{-1}+\frac{M^{1/2}}{n^{1/2}b^{4/3}}
          +\frac{M^{4/9}}{n^{7/9}b^{4/9}}+\frac{M^{2/3}}{nb^{2/3}} .
$$
Substitute into (10), replace $F$ by $bn/L$ before using
(9) on the remaining positive powers of $b$, and then use
$L\le M\lesssim\sqrt p$. The resulting powers are

| Source | Bound on contribution to $\Delta^{12}$ | Sufficient size exponent, strictly exceeded |
|---|---|---|
| Gram diagonal | $p^3/n^{16}$ | $3/16$ |
| $M^{-1}$ | $p^{11/2}/n^{16}$ | $11/32$ |
| Zero differences | $p^{17/4}/n^{209/18}$ | $153/418$ |
| Four nonzero differences | $p^{50/9}/n^{409/27}$ | $150/409$ |
| Multiple intercepts | $p^{16/3}/n^{131/9}$ | $48/131$ |

For instance the fourth row before eliminating the union sizes
is $pL^{32/3}/(M^{14/9}n^{409/27})$. Every contribution and
(8) save a fixed power under (1). This contradicts the
chosen sequence and completes the proof.

## A fourth-moment improvement

We can lower the exponent in (1) further to
$$
                              15/41+\epsilon .                       \tag{15}
$$
This time we separate the repeated columns spectrally.
We need only (3)–(9) and the copy counting argument up to
(10). The relative-map calculation above is an independent
improvement to the sixth-moment approach.

Write $N=|I|$ and form the real matrix
$$
             Q_{z,(s,t)}=N^{-1}\chi((z-s)(z-t)),
                \qquad z\in\mathbb F_p,\ s,t\in I,\ s\ne t .
$$
Write $Q^TQ=D+E$ with $D$ retaining just pairs of columns
with identical unordered indices. Its blocks have size two
and entries at most $p/N^2$ in absolute value. Every remaining
entry is $O(\sqrt p/N^2)$ by the complete bound for a
nonsquare product, including the case of one repeated root.
Hence $\|D\|_{\rm op}\le 2p/N^2$ and $\|E\|_{\rm HS}^2\ll p$.

Put $K=(QQ^T-2pN^{-2}\operatorname{Id})_+$, replacing
negative eigenvalues by zero. Then $\|K\|_{\rm HS}^2\ll p$.
Indeed the positive eigenvalues of $QQ^T$ and $Q^TQ$ agree,
and $Q^TQ-2pN^{-2}\operatorname{Id}\le E$ in positive
semidefinite order. Compare ordered eigenvalues and sum
the squares of their positive parts.

Expand the fourth trace on each $Z\times I$ and split off the
$N$ equal-column terms. With $\mathbf1_Z$ the indicator of $Z$,
$$
 D(Z,I)^4\le N^{-1}+M^{-2}\|Q^T\mathbf1_Z\|^2
 \le N^{-1}+\frac{2p}{N^2M}+\frac{\langle K\mathbf1_Z,\mathbf1_Z\rangle}{M^2}.
$$
Use the same representative estimate for $\Delta^2$ as
before (10). Apply Jensen, average this inequality, then
square. Hilbert–Schmidt Cauchy–Schwarz against
$\mathbb E_Z\mathbf1_Z\mathbf1_Z^T$ gives
$$
 \Delta^8\lesssim F^4\left(n^{-2}+\frac{p^2}{n^4M^2}
     +\frac{p\mathbb E_{Z,Z'}|Z\cap Z'|^2}{M^4}\right),              \tag{16}
$$
where the copies are independent. Intersections of size
at most one contribute at most one to the expectation.
On the rest use $r^2\le2r(r-1)$ and the argument of (11),
including the trivial $|C|b^2$ bound on the singleton
intercept count. Thus
$$
 \mathbb E|Z\cap Z'|^2\lesssim
                1+\frac{(nb^2+b^4)^{1/3}M^{8/3}}{nb^2}.
$$
The first three terms after substitution in (16) are bounded
using (9) and $L\le M\lesssim\sqrt p$ by
$$
              p^4/n^{38/3}+p^5/n^{44/3}+p^3/n^{32/3}.
$$
For the other two, first write $F=bn/L$. We get
$$
  \frac{pL^4}{n^{58/9}M^{4/3}}+\frac{pL^6}{n^{83/9}M^{4/3}}
           \lesssim\frac{p^{7/3}}{n^{58/9}}+\frac{p^{10/3}}{n^{83/9}} .
$$
So if both representation ratios are polynomial the sufficient
exponent is $21/58+\epsilon$. The earlier case (8) needs
$15/41+\epsilon$, proving (15). In particular, the
[absolute count of exceptional generators](paley-translated-unions.md#counting-exceptional-generators-near-the-square-root-length)
allows any $\sigma<1/2-15/41$.

## A limitation at the cube-root length

Let $m=n=\lceil p^{1/3}\rceil$, take geometric progressions
of this length with a primitive generator, and take distinct
singleton parents. In the copy count before (10), identical
copies alone force
$$
      \sum_{z\ne w}\lambda(z,w)^2\ge n^2(n-1).
$$
Also, writing $s=|I|=\min(2n-1,p-1)$, the complete character matrix
identity $P^TP=pI-J$ gives
$$
   \sum_{z\ne w}|H(z,w)|^2=(p^2-2p-1)/s-p+3.
$$
Indeed the full sum is $(p^2-2p)/s+1$ and the diagonal is
$p-2+1/s$. Power means give $\sum_{z\ne w}|H(z,w)|^6\gg p$.
Consequently the Cauchy–Schwarz bound on the two full sums
cannot yield a power saving at this endpoint, even if one
could eliminate every overlap between different copies.
This is a limitation of the estimate. It supplies no lower
bound on the actual discrepancy.
