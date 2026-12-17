# Why substituting a short power for the second generator loses independence

This is a limitation of a specific set of inequalities. The example below has symmetric pair kernels and all their translation and pivot identities. It is not a Paley matrix. In particular it is not a counterexample to Paley discrepancy. The model identifies a missing source of information about pairs with a common endpoint.

## The numerical loss

Use additive exponent coordinates on a cyclic group of order $m=p-1$. A generator is a unit $g$ modulo $m$. A short stride $k$ along the arc of $g$ gives the pair $(g,kg)$ in this notation. For $k\le D$ coprime to $m$, these pairs have density $D m^{-1+o(1)}$ among independent generator pairs when $D$ is polynomial. Applying only the unrestricted total bound $\sum_{g,h}S(g,h)\ll m^{2+o(1)}H^2$ from the [two-direction proof](paley-two-directions.md) to these pairs can cost $m^{1+o(1)}/D$ in the mean. Two strides $a,b\le D$ still give at most $mD^2$ pairs, even before handling repeats.

For an arc of length $N$ we restrict to the sufficient short-stride regime $HD\lesssim N$, where the box expands the arc by a bounded factor. In the two-stride test the available comparison at a large row norm on $M$ rows would then need $MN D^2\gg m^{1+o(1)}H^2$. Near $MN=m^{1/4}$ even $MN^3\le m^{3/4}$. One could hope that the geometry of common pivots or an improved count of shifts repairs this. The following simultaneous example rules out such a repair using just the stated moment estimates.

## Model theorem

Fix $\beta>0$, $M,N\ge m^\beta$, $MN\le m^{1/4}$ and let $H_0=\lfloor m^{1/4-\beta/2}\rfloor$. All asymptotics are for sufficiently large $m$. For any fixed $r\ge3$ there is a system
$$
 F_{x,y}(z)=W(x-z,y-z),\qquad x,y,z\in\mathbb Z/m,
$$
symmetric in $x,y$, zero exactly when $x=z$ or $y=z$, otherwise valued in $\{-1,1\}$ with positive nonzero diagonal. For each generator $g$ there is an $M$-set $B_g$ disjoint from the arc $\{tg:0\le t<N\}$ such that
$$
 F_{x,y}(tg)=1\quad (x,y\in B_g,\ 0\le t<N).                     \tag{1}
$$
Nevertheless, simultaneously for $1\le H\le H_0$ with $H^r\ge m^{3/2}$ and $0\le d<H$, define
$$
 K_{u,d}(x,y)=H^{-1}\sum_{i=0}^{H-1} F_{x,y}((i-d)u).
$$
The following hold, with constants depending on $r$:
$$
 \begin{aligned}
 \sum_{\mathrm{ord}(u)\ge H}\sum_{x\ne y}|K_{u,d}(x,y)|^{2r}&\ll m^{3/2}H,\\
 \max_{x\ne y}\sum_{u\ \mathrm{generator}} |K_{u,d}(x,y)|^{2r}&\ll m^{1/2}H,\\
 \sum_{u\ne0,x}|K_{u,d}(x,x+u)|^{2r}&\ll mH .                     \tag{2}
 \end{aligned}
$$
Thus the independent-base moment bound follows just as in the two-direction proof. The common-pivot identities are exact because translation preserves the kernel. The response pairs on every $B_g$ have mean one, so every short window or box inside the arc is fully biased on these pairs. The selected sets can even satisfy
$$
 k(x-y)\ne tg\quad(x\ne y\in B_g,\ 1\le k\le H_0,\ |t|\le 2N^2).  \tag{3}
$$
In particular short rational differences and local clusters of selected rows do not explain the example.

## Independent plants

For each generator $g$, choose an independent uniform ordered injection of $M$ labels, subject to the following local conditions. Require disjointness from the arc, all nonzero ordered differences of different slots distinct, and (3). The probability of meeting these conditions before conditioning tends to one, uniformly in $g$. Indeed failure of disjointness costs $O(MN/m)$. Equality of two different ordered differences costs $O(1/m)$ per choice of slots by exposing a label with coefficient $\pm1$ or, for reverse pairs, solving a doubling equation. This costs $O(M^4/m)=o(1)$. In (3) each difference before conditioning is uniform nonzero and the congruence has at most $k$ solutions. The remaining cost is
$$
 O(M^2 N^2 H_0^2/m)=O(m^{-\beta}).
$$

For each $g$ force $W(x-tg,y-tg)=1$ for all distinct $x,y$ in $B_g$ and $0\le t<N$. Call this collection of entries a plant. It is symmetric and avoids both coordinate axes. The following two properties hold for some choices of the injections.

* For each fixed nonzero difference $v$ at most $O(M^2)$ generators have $v\in B_g-B_g$. In fact the event per generator has probability $O(M^2/m)$, and the exponential tail for sums of independent indicators permits a union bound over all $v$, since $M\ge m^\beta$. Thus at most $O(M^2N)$ entries on each such difference are forced.
* Every query line $((x-(i-d)u,y-(i-d)u))_{i<H}$ for distinct $x,y$ and $H\le H_0$ meets at most 24 different plants. For a fixed line each generator has probability $O(M^2NH/m^2)$ of meeting it by a union bound over slots, arc positions and query positions. Conditioning costs at most two. The expected count is $O(M^2NH/m)=O(m^{-1/4})$. By independence the probability of at least 24 is $O(m^{-6})$ by counting subsets of 24 successful generators. There are at most $m^5$ lines with all parameters counted.

On the remaining off-diagonal, off-axis entries assign independent fair signs to unordered pairs. Set the axes to zero and the remaining diagonal to one. One may reserve three nonzero sites whose three unordered edges are all unforced and give their signs negative product. Such a triple exists since the forced density is $O(M^2N/m)=o(1)$. This guarantees failure of factorization into a single vector of signs at column zero.

## The noise and the forced contribution

For the unforced random part of each off-diagonal query with $L=\mathrm{ord}(u)$ the random coefficients of the normalized average have squared sum $O(1/\min(H,L))$. Each ordered entry occurs at most $\lceil H/L\rceil$ times and reversal can at most double this. Hoeffding's inequality and a union bound over all lines therefore give a choice with random part bounded by
$$
 O\big(\sqrt{\log m/\min(H,L)}\big)
$$
everywhere. The optional three reserved edges change this by $O(1/\min(H,L))$. Thus for $L\ge H$ the contribution of this part to the first sum of (2) is at most $O_r(m^3(\log m)^r H^{-r})$, and to the second at most $O_r(m(\log m)^r H^{-r})$. Both suffice since $H^r\ge m^{3/2}$ and, for fixed $r$, $H$ absorbs $(\log m)^r$. For the third sum, large orders cost $O_r(m^2(\log m)^r H^{-r})$. The orders $L<H$ cost at most $O_r(m(\log m)^r\sum_{L<H} L^{1-r})=O_r(mH)$, since at most $L$ elements have order $L$ and $H^r\ge m^{3/2}$.

For the first sum the forced contribution on one query is bounded by a constant depending on $r$ times the sum of its single-plant contributions to the power $2r$, by the at-most-24 property. Fix one plant and an ordered pair of rows within it. By distinctness of ordered differences this pair is the only source of its difference in that plant. The forced entries for this pair occupy a segment of $N$ translates. As $u$ of order at least $H$ and the query starting position on this difference vary, let $l$ count the hits of the segment in a query. Single hits cost at most $mNH/H^{2r}$ in total by counting positions. For $l\ge2$ use $(l/H)^{2r}\le2l(l-1)/H^2$. For each pair of distinct query indices and two distinct segment positions the equation
$$
                  (i-j)u=(t-t')g
$$
has at most $H$ solutions for $u$ and the starting position is then forced, including its center $d$. Thus the cost from these queries is $O(N^2H)$. Summing over generators and their ordered row pairs gives
$$
 O_r\left(m^2M^2N H^{1-2r}+m M^2 N^2 H\right)\ll_r m^{3/2}H.
$$

For the second sum, the center $i=d$ costs $O_r(m H^{-2r})$. For each other index the map $u\mapsto(i-d)u$ has fibers of size at most $H$. The first plant property and the bound of the $2r$th power of an indicator average by that average give $O_r(H M^2 N)\ll_r m^{1/2}H$. For the last sum a query on difference $u$ can meet each plant at most once. Repetition would give $(i-j)u=(t-t')g$ contradicting (3), using the distinctness of differences within a plant. Hence the forced average is at most $24/H$ and the claim follows. Combining the parts uses $|s+t|^{2r}\le 2^{2r-1}(|s|^{2r}+|t|^{2r})$.

## What the common pivot sees

For positive $a,b\le N/(4H)$ and every $g$, take all centers $tg$ with $N/4\le t<N/2$. For every ordered distinct $x,y\in B_g$, both centered short sums on $(x-tg,y-tg)$ at strides $ag,bg$ equal one for every $d,e$. The pairs obtained are distinct as the row difference fixes $x,y$ and then the first translated row fixes $t$. Thus $S(ag,bg)\gg M^2N$ for every such pair, even though its average on independent generators satisfies the small bound proved earlier. Indeed (1) gives full bias for the entire translated box since all of its exponents lie in the planted arc.

For genuine Paley pairs, one additionally has
$F_{x,y}(z)F_{y,w}(z)=F_{x,w}(z)$ away from column coincidences. Our construction can violate this identity. It shows why scarcity of independently sampled bad pairs, the per-pair moment bounds, rational-spacing exclusions and common shifts alone cannot prove the single-generator conclusion. It does not exclude a proof using the shared-row product identity or other arithmetic information about the specific short powers.

## Finite replay

Run `python3 -B scripts/probes/probe_paley_stride_obstruction.py`. At $p=1019,5003$ it plants all generators, checks separation, verifies centered sums and common short boxes on the selected row pairs, and exhibits an inconsistent sign triangle. The two finite parameter choices use $H=2$ and test the combinatorial mechanism only. They are not asymptotic instances of the inequalities in (2).
