# How many projective directions can support a large Paley norm?

Fix an odd prime $p$. Write $\Omega=\mathbb P^1(\mathbb F_p)$,
choose any nonzero lifts of its elements and put
$$
 P(x,y)=\chi(\det(\widetilde x,\widetilde y)),\qquad
 D(X,Y)=\frac{\|(P(x,y))_{X\times Y}\|_{\rm op}}{\sqrt{|X||Y|}} .
$$
For finite labels use the lifts $(x,1)$, giving $\chi(x-y)$.
The norm permits arbitrary complex weights. Applying one
projectivity to both sets changes entries only by row and
column signs.

A direction here means a projective line $L$ through $[I]$
in the space of two-by-two matrices up to scalar. Its
invertible points form a subgroup $G_L$ of $\mathrm{PGL}_2$.
Indeed their representatives belong to the span of $I$ and
one nonscalar matrix, a subalgebra closed under adjugates by
Cayley–Hamilton. Distinct such groups intersect just in the
identity. Examples include the translations, the dilations
about each finite center and the nonsplit tori.

## A bound summed over directions

Fix $\beta,\epsilon>0$. Suppose the **arbitrary** row set $X$
has size $M$ and the positive integer $r$ satisfies
$$
          p^{1/3+\epsilon}\le M\le\sqrt p,\qquad
                          r^2 M^7\ge p^{4+\epsilon}.                \tag{1}
$$
There exists $\delta>0$ depending only on $\beta,\epsilon$
with the following property. In each direction let $D_L$ be
the maximum of $D(X,Y)$ over sets $Y$ of size $n\ge p^\beta$
for which some $r$ distinct elements $J\subseteq G_L$ satisfy
$$
               \left|\bigcup_{j\in J} jY\right|\le p^\delta n.
$$
Use zero for an empty maximum. Then
$$
    \boxed{\qquad \sum_{L:\ D_L\ge p^{-\delta}} D_L^2
                                 \le 1+O_{\beta,\epsilon}(p^{-2\delta}).\qquad} \tag{2}
$$
In particular at most $(1+O(p^{-2\delta}))t^{-2}$ directions
can have $D_L\ge t$ for $t\ge p^{-\delta}$. Each direction may
choose its own set, size, transformations and optimizing
weights after seeing $X$.

For example take $M=\lfloor\sqrt p\rfloor$ and
$r=\lceil p^{1/4+\eta}\rceil$ for fixed $\eta>0$.
For each finite center $b$ allow every column set $b+Y_0$
with $Y_0\subseteq\mathbb F_p^\times$, $|Y_0|\ge r$ and
$|Y_0Y_0|\le p^\delta|Y_0|$. Indeed dilations about $b$
by any $r$ elements of $Y_0$ work. Thus (2) bounds the sum
over exceptional **centers**, even with a different
multiplicative set at every center. An individual center
can still take the whole budget. The [two-direction
estimate](paley-direction-mixing.md) below the square-root
length improves the sufficient condition to
$r^2M^3\ge p^{2+\epsilon}$ for polynomial $M$. Near the
square-root length it also permits any fixed positive
exponent for $r$.

This is a written proof. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyResponseImages.lean)
proves the concentration inequalities below, including
fractional incidences. The complete character estimate and
the incidence application are separate inputs.
The [finite probe](../../../scripts/probes/probe_paley_response_images.py)
checks 6,561 fractional incidence patterns, quotient
injectivity and point multiplicities on 2,139 pairs of
directions, and 2,204,160 conditional affine products.
The field tests use $p=3,5,7$.

## Images of large responses

We first work with arbitrary projectivities $J$ of cardinality
$r$ sending $Y$ inside one set $I$ of size $N\le Kn$, $n=|Y|$.
No group structure is needed for this step. For some unit
column vector $v$ suppose
$$
             \left|n^{-1/2}\sum_{y\in Y} P(x,y)v_y\right|\ge t
                   \quad(x\in E),\qquad |E|=h>0 .
$$
Let $k\ge1$ be an integer with $n^{2k}\ge p$.
For any $0<\rho<1$ there exists $S\subseteq\Omega$ such that
$$
 \boxed{\quad
 |S|\ll_k \frac{p K^{4k}}{h\rho^2 t^{8k}},\qquad
       \#\{(j,x)\in J\times E:jx\notin S\}\le \rho rh .
 \quad}                                                            \tag{3}
$$
This conclusion controls the images of the rows even when
the large responses have unrelated phases.

Indeed the unit vector transports to $jY$ and extends by
zero to $I$, accounting for the column signs. Every row at
$jE$, normalized by $\sqrt N$, now has response at least
$\alpha=t/\sqrt K$. For $z,w\in\Omega$ let
$$
          H(z,w)=N^{-1}\sum_{i\in I}P(z,i)P(w,i),
                 \qquad A(z,w)=H(z,w)^{2k}.
$$
Then $B=\sum_{z,w} A(z,w)^2\ll_k p$ by the
[complete projective moment](paley-projective-surfaces.md#from-signed-bias-to-a-walk)
calculation in equation (3) of that note. In detail, expand
in $4k$ independent columns. Tuples with all multiplicities
even have probability $O_k(N^{-2k})$ and cost $(p+1)^2$.
Every other tuple costs $O_k(p)$ by squaring the complete
square-root estimate. The projective point at infinity
causes only a bounded correction.

For **any** subsets $Z_j\subseteq jE$ the normalized rows
restricted to $Z_j$ have Gram matrix of operator norm at
least $\alpha^2 |Z_j|$. Its squared Frobenius norm is at
least $\alpha^4 |Z_j|^2$. Power means now give
$$
           \sum_{z,w\in Z_j} A(z,w)\ge a |Z_j|^2,
                               \qquad a=\alpha^{4k}.
$$
If no label belongs to more than $d$ of the $Z_j$, then
$$
        a^2\sum_j |Z_j|^2\le Bd,\qquad
             a^2\left(\sum_j |Z_j|\right)^2\le rBd .               \tag{4}
$$
Indeed the number $\lambda(z,w)$ of copies containing both
labels satisfies $\lambda^2\le d\lambda$. Its total mass
is $T=\sum_j|Z_j|^2$. Thus $a^2 T^2\le B d T$ by
Cauchy–Schwarz, and another application proves (4).

Take $S$ to be the labels in more than
$d=\rho^2 r h^2 a^2/B$ of the original images $jE$. Then
$|S|\le rh/d$, and the copies $Z_j=jE\setminus S$ satisfy
(4). This proves (3).

## Comparing two directions

Take $k=\lceil1/(2\beta)\rceil$, $c=20k+10$ and
$0<\delta<\min(1,\epsilon)/(100c)$. For a direction
contributing to (2), choose a maximizing set $Y$, maps $J$
and a unit vector attaining the operator norm. The mean
squared response on $X$ is $D_L^2$, each square at most one.
Take the rows with response at least $t=p^{-2\delta}$ in
absolute value. Their set $E$ has size
$$
                h\ge M(D_L^2-p^{-4\delta})\ge M p^{-2\delta}/2.
$$
Apply (3) with $\rho=p^{-4\delta}$ and $K=p^\delta$.
Delete the rows for which fewer than half the maps land in
$S$. At most $2\rho h$ are deleted. This gives sets
$U_L\subseteq X$ and $S_L\subseteq\Omega$ satisfying
$$
 \begin{aligned}
 |U_L|/M &\ge D_L^2-3p^{-4\delta},&
       |S_L| &\ll_k p^{1+c\delta}/M,\\
 \#\{j\in J:jx\in S_L\}&\ge r/2 &&(x\in U_L).
 \end{aligned}                                                      \tag{5}
$$

Consider two distinct directions $L,L'$ with their own
choices. All $r^2$ projectivities $j'j^{-1}$ are distinct.
An equality would put $j_2'^{-1}j_1'=j_2^{-1}j_1$ in the
intersection of the two groups. Each common row in
$U_L\cap U_{L'}$ gives at least $r^2/4$ incidences on
$S_L\times S_{L'}$ with these graphs. There is no overcount,
since the graph determines $j,j'$ and the input determines
the original row.

Put $Q=|S_L||S_{L'}|$. The incidence bound is
$$
 \frac{r^2}4 |U_L\cap U_{L'}|
             \ll (Qr^2)^{2/3}+Q+r^2+Qr^2/p .                        \tag{6}
$$
To see this, parametrize each projective line by two affine
charts. In each of the four chart pairs write the matrix
$j'\operatorname{adj}(j)$ as $(A,B;C,D)$ in row order.
Its entries are bilinear in the homogeneous parameters.
The graph equation $z(Cy+D)-Ay-B=0$ has bounded total degree
including the two parameters. Every invertible specialization
gives a geometrically irreducible graph, since $Cy+D$ and
$Ay+B$ have no common root. Thus
[Le Quang-Ham, Theorem 1.2](https://arxiv.org/pdf/2609.33327#page=3)
applies to the distinct graphs in the finite chart. Each
graph loses at most two incidences at infinity.

After dividing by $r^2M$ the four terms on the right are
bounded up to constants by
$$
 p^{4c\delta/3}\left(\frac{p^4}{r^2 M^7}\right)^{1/3},
 \qquad p^{2c\delta}\frac{p^2}{r^2 M^3},
 \qquad M^{-1},\qquad p^{2c\delta}\frac p{M^3}.
$$
In the second term use $M^4\le p^2$. All four are
$O_{\beta,\epsilon}(p^{-6\delta})$ by (1).
Hence any $s$ contributing directions satisfy
$$
 \sum_{L\ {\rm selected}}D_L^2
       \le 1+3s p^{-4\delta}+O_{\beta,\epsilon}(s^2 p^{-6\delta})
$$
by the first two terms of inclusion-exclusion on the $U_L$.
Taking $s=\lceil2p^{2\delta}\rceil$ would contradict the
lower threshold, so there are fewer directions than this.
Using all of them proves (2).

## Why small images cannot be assumed for arbitrary columns

There exist sets $Y$ of size $n=\lfloor\sqrt p\rfloor$
for which **every** family $J$ of $r$ distinct projectivities
satisfies
$$
                 \left|\bigcup_{j\in J}jY\right|
                    \ge \frac{rn^2}{n+O((r-1)\log p)} .             \tag{7}
$$
Indeed choose $Y$ uniformly at that size. With probability
tending to one, $|Y\cap gY|\ll\log p$ simultaneously for
all nonidentity $g$. Such a $g$ has at most two fixed points.
If $3l$ other directed edges $x\mapsto gx$ have both ends in
$Y$, greedily choose $l$ disjoint edges, since each choice
removes at most three. The probability is at most
$$
             \binom{p+1}{l}\left(\frac n{p+1}\right)^{2l}
                         \le 1/l! .
$$
Take $l=\lceil 10\log p\rceil$ and union over fewer than
$p^3$ nonidentity maps. Now apply Cauchy–Schwarz to the
multiplicities of the image sets, using the intersection
bound for every pair of distinct maps. This proves (7).

Thus at $M$ near $\sqrt p$ the many transformations required
by (1) cannot always be supplied while keeping the template
small. This example concerns the method only. It gives no
lower bound for the actual Paley norm. Even on sets with
small images, (2) allows a large norm in one prescribed
direction.
