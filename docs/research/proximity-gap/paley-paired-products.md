# Paired products from arbitrary Paley rectangles

The [sharp four-target row](paley-four-target-rigidity.md) gives an exact test on arbitrary sets. A biased rectangle forces a biased product statistic that survives deleting almost quadratically many product labels **separately for each pair of rows**. The estimates below use prime-field point-line incidences. The resulting cancellation problem remains open. This is a written argument.

## The rectangle and the row

Let $p$ be an odd prime, $2≤n≤√p$, and $A,B⊂𝔽_p$ disjoint of size $n$. Put
$$
 δ=\left|n^{-2}∑_{a∈A,c∈B}χ(c-a)\right|.
$$
Take an ordered uniform distinct pair $a,b∈A$ and independent uniform $c,d∈B$, with replacement. Write
$$
 M_{ab}(t)=\frac{t-a}{t-b},\qquad
 v=M_{ab}(c)M_{ab}(d),\qquad y=M_{ab}^{-1}(v).
$$
Here $M_{ab}$ permutes the projective line, so $y=∞$ at $v=1$. Else
$$
 y=\frac{cd-ab}{c+d-a-b}.
$$
Indeed $M_{ab}^{-1}(v)=(vb-a)/(v-1)$. With $σ_{ab}(∞)=1$ and $σ_{ab}(y)=χ((y-a)(y-b))$ at finite $y$, we have
$$
 σ_{ab}(y)=χ(v)=χ((c-a)(d-a)(c-b)(d-b)),\qquad
 Eσ_{ab}(y)≥\frac{nδ^4-1}{n-1}.                         \tag{1}
$$
For the inequality first allow $a=b$ in the four-sign product. The mean is
$E_{c,d}(E_aχ(c-a)χ(d-a))^2≥(E_a(E_cχ(c-a))^2)^2≥δ^4$.
The removed diagonal has value one. The event $y=∞$ has probability at most $1/n$, since $d$ is determined by $a,b,c$. The same bound holds for $c=d$.

The disjoint equal-size hypothesis costs little for a general rectangle. Given arbitrary input sets of sizes $m_1,m_2≥4$, choose a uniformly random two-coloring of their union and retain red rows and blue columns. The expected retained signed sum is one quarter the original because the diagonal is zero. The probability that either side retains fewer than one quarter of its entries is at most $4/m_1+4/m_2$ by Chebyshev. On the good event the maximum normalized absolute bias is at least the original absolute bias divided by four minus $4/m_1+4/m_2$, whenever this lower bound is positive. This follows by bounding every bad signed sum by $m_1m_2$ in absolute value. Independently subsampling each retained side uniformly down to any common $2≤n≤\min(m_1/4,m_2/4,√p)$ preserves the signed average in expectation. Thus a bias larger than every inverse power on polynomial-sized sets gives such rectangles at any sufficiently small fixed positive exponent.

## A uniform deletion bound

Let $r_{ab}(u)$ count the ordered pairs $(c,d)∈B²$ giving product $u$. For every $K>0$,
$$
 \Pr(r_{ab}(v)>K)≤16384/K,\qquad
 E_{a,b}∑_u (r_{ab}(u)/n²)^2≤65536\log_2(2n)/n².           \tag{2}
$$
Consequently for an arbitrary set $\mathcal D$ of $L$ triples $(a,b,u)$,
$$
 \Pr((a,b,v)∈\mathcal D)≤\frac{2KL}{n^4}+\frac{16384}{K}
 ≤\frac{384\sqrt L}{n²}                                      \tag{3}
$$
where the last bound uses $K=128n²/√L$ when $L>0$. The empty case is immediate. The same holds with $y$ in place of $v$, relabeling separately for each pair.

To prove (2), use the $n²$ points
$$
 P=\{(a+b,ab):a,b∈A,\ a≠b\}∪\{(c+d,cd):c,d∈B\}.
$$
The two sets are disjoint and the pair coordinates recover the unordered pair. If $(S,T)=(c+d,cd)$ then
$$
 v=\frac{a²-aS+T}{b²-bS+T}.
$$
The two affine forms in the ratio are independent and vanish simultaneously at $(a+b,ab)$. Neither vanishes on the second point set. Thus equal products for a given anchor pair are exactly points on the same line through its point, including the vertical line for $v=1$. Every line contains at most $2n$ points of $P$. A vertical line fixes a sum. For $T=hS+k$ the equation is $(c-h)(d-h)=k+h²$ and likewise for $A$. When the right side vanishes all contributing pairs contain $h$, and otherwise the second entry is determined by the first.

For occupancy $k_ℓ=|P∩ℓ|$ and real $t≥2$ the number $R$ of lines with $k_ℓ≥t$ satisfies
$$
 R≤512 n^4/t³.
$$
For $t<4$ use the count of point pairs. For $t≥4$ use
[Lewko's Theorem 1](https://arxiv.org/pdf/2609.27023#page=2)
over the prime field to get
$tR≤3(n²R)^{2/3}+n²+R+n²R/p$.
If $R≥n$, then $n²≤(n²R)^{2/3}$ and $tR/2≤4(n²R)^{2/3}$. If $0<R<n$, use $t≤2n$.

Let $i_ℓ,j_ℓ$ count the anchor and partner points of a line. This line carries at most $4i_ℓj_ℓ≤k_ℓ²$ ordered draws. Each product on it has multiplicity at most $2j_ℓ$. Thus multiplicity greater than $K$ can occur only on lines of occupancy greater than $K/2$. For $K≥4$, sum the bound on $k_ℓ²$ over intervals $[t,2t)$ starting at $t=K/2$ and doubling. The result is at most
$∑_t 2048n^4/t=8192n^4/K$.
Divide by $n³(n−1)≥n^4/2$. For $K<4$ the stated probability bound is trivial. Each line contributes at most $8k_ℓ³$ to $∑_{a≠b,u}r_{ab}(u)^2$. Only occupancies at least two contribute. Each interval starting at $t=2,4,8,\ldots≤2n$ costs at most $32768n^4$. Dividing by $n(n−1)n^4$ proves the second inequality. Finally split the $L$ triples according to whether multiplicity exceeds $K$. This proves (3).

## What survives deleting the labels

Fix any masks $E_{ab}$ of at most $T$ product labels each. They can depend on the entire rectangle, on the anchor pair and on all signs. Put
$$
 Z=χ(v)\mathbf1_{v∉E_{ab}}\mathbf1_{r_{ab}(v)≤H}.
$$
Equations (1)–(3) give, for every $H>0$,
$$
 EZ≥\frac{nδ^4-1}{n-1}-384\frac{√T}{n}-\frac{16384}{H}.    \tag{4}
$$
Excluding $c=d$ and $y=∞$ as well costs at most $2/n$. The same argument applies to a combined budget $∑|E_{ab}|≤n²T$. The mass bound also holds for arbitrary bounded weights, since removing a draw changes its weighted contribution by at most one.

For fixed $0<γ<1$ take $T=n^{2-γ}$ and $H=n^γ$. If $δ=n^{-o(1)}$, the remaining normalized signed sum is at least $(1-o(1))δ^4$. A power-saving upper bound for this sum for **one choice** of masks per input would suffice for rectangle discrepancy at that scale. No such bound is proved here. Compared with [deleting shifted products](paley-root-products.md), the larger budget uses paired anchors and a fourth power of the bias. It does not improve the single-anchor estimate for the same original products.

There is also an inverse statement after revealing $a,y$. For any lists $L_{a,y}⊆A$ of size at most $R$,
$$
 \Pr(b∈L_{a,y})≤384\sqrt{(p+1)R/n³}.                    \tag{5}
$$
Indeed there are at most $n(p+1)R$ relevant triples. In particular if $n≥p^{1/3+ε}$, a list of size $n³p^{-1-ε}$ chosen after seeing $a,y$ captures only $O(p^{-ε/2})$ mass. Even deleting these lists leaves the lower bound in (4) up to this error. This measures the average success of list prediction, without claiming uniformity at each observation.

## Cancellation against independent partners after revealing both anchors

Suppose $n≥p^{1/4+ε}$ and $β>0$ is fixed. For each $a,b$ choose any $W_{ab}⊆𝔽_p$ of size $s≥p^β$ (possibly varying with the pair) and arbitrary complex coefficients of modulus at most one. Put
$$
 F_{ab}(z)=s^{-1}∑_{w∈W_{ab}}d_{ab,w}χ(z-w)
$$
for finite $z$ and set $F_{ab}(∞)=0$. Then
$$
 E|F_{ab}(y)|\ll_{β}p^{-ε/2}+p^{-ε/(2r)},\qquad
 r=\lceil1/(2β)\rceil.                                   \tag{6}
$$
Indeed the complete $2r$-moment summed over $z$ is $O_r(p/s^r+√p)=O_r(√p)$. Expand the power with conjugates. Tuples in which each label occurs evenly number at most $(2r-1)!!s^r$. For all other tuples the [complete quadratic character bound of Weil](https://arxiv.org/pdf/2610.27510#page=7) on the squarefree odd part gives $O_r(√p)$ after correcting at most $2r$ roots. Hence each anchor pair has at most $O_r(p^{1/2+ε})$ labels above the threshold $p^{-ε/(2r)}$ in absolute value. Apply (3) to these sets and use $n≥p^{1/4+ε}$. This proves (6) even after multiplying the integrand by any weight of modulus at most one. Markov's inequality applied to the maximizing choices also gives the result with smaller positive exponent uniformly for all partners at all but a power-saving proportion of anchor pairs.

The obstruction in (1) tests exactly the two labels already fixed by conditioning. Estimate (6) requires a polynomial-sized partner. Although (5) limits concentration of the second anchor when only $a,y$ are revealed, its conditional law depends on $y$ itself. Substituting this law for the independent partner in (6) would be unjustified.

## Finite checks

Run `python3 -B scripts/probes/probe_paley_paired_products.py` with assertions enabled. The [probe](../../../scripts/probes/probe_paley_paired_products.py) checks the exact box sum, the projective point at infinity, the equivalence of products and lines, the conditional collision count computed two ways, the tail inequalities, and the largest possible deletion mass for each total budget. The deterministic sample covers 2,274 rectangles and 361,272 ordered draws, including 4,670 points at infinity. It does not certify the general incidence theorem or the asymptotic character estimate.

## After revealing the output

[Adaptive partner estimates](paley-dictionary.md) allow the generated
label to select among finitely many partner laws. The quantitative
condition depends on approximation in total variation.
[Typical common sets](paley-common-posteriors.md) show why such
approximation needs additional structure.
