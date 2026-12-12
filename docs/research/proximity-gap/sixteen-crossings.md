# Sixteen crossings for cubics with few triple intersections

Suppose there are 22 distinct six-element marked sets on sixteen
sites, with pairwise intersections of size at most three. Suppose
each block meets at most four others in three sites. Then there
are two **disjoint** blocks for which at least **sixteen** of the
remaining twenty blocks have at least four marks on their union.

For cubic messages each of these sixteen is therefore determined by
its marked values on the two anchors. The four exterior ordinates
are still unknown. This lemma constrains the low-degree branch of
[the six-agreement problem](cubic-neighbors.md). It does not rule
that branch out.

## Two counts of pairs

Write $o,s,e$ for the numbers of unordered block pairs meeting in
zero, one, and three sites. Thus $e\le44$ and $231-o-s-e$ pairs
meet in two. Let $h=e-s-2o$. Let $r_x$ count marks at $x$ and
$d_{xy}$ count blocks containing both $x$ and $y$. By counting
common marks and common pairs of marks,
$$
\begin{aligned}
 \sum r_x&=132,&\sum r_x^2&=1056+2h,\\
 \sum_{x<y}d_{xy}&=330,&\sum_{x<y}d_{xy}^2&=792+4e-2s-2o.
\end{aligned}
$$
All unordered site pairs, including the unused ones, occur in the
last row. Hence
$$
 W=\sum_{x<y}(d_{xy}-3)_+
 \le\sum_{x<y}(d_{xy}-2)(d_{xy}-3)/2=2e-s-o-69 .
$$
The inequality is pointwise on nonnegative integers.

For a second constraint set $R_{xy}=14d_{xy}+44-5(r_x+r_y)$.
Expand the square using $\sum_{y\ne x}d_{xy}=5r_x$ to get
$$
 \sum_{x<y}R_{xy}^2=28\delta,\qquad
 \delta=3e+11s+36o-396\ge0 .
$$
It follows that $s+o\le19$ and $11s+36o\ge264$, so $o\ge3$,
$s+o\ge8$ and $W\le11$.

Let $a,b$ be the numbers of sites of populations eight and nine.
Since $\sum_x(r_x-8)(r_x-9)=2h-36$, each other site costs at least
two and $a+b\ge34-h$. The squared residual is at least 36 on pairs
of eights, 16 on pairs of nines, and one on mixed pairs, by reduction
modulo 14. Thus
$$
           28\delta\ge18a(a-1)+8b(b-1)+ab .               \tag{1}
$$

## Counting the exterior sites

Make disjointness the edge relation on the 22 blocks. Fix an edge
$AB$ and let $E$ be the four sites outside $A\cup B$. Let $n_i$
count other blocks with exactly $i$ sites in $E$, and put
$F=n_0+n_1+n_2$. A block counted by $n_0$ meets each anchor three
times. A block counted by $n_1$ meets at least one anchor three times.
Hence $2n_0+n_1\le8$ and
$$
 \sum_{\{x,y\}\subset E} d_{xy}
 \ \ge\ n_2+3(20-F)\ \ge\ 52-2F .
$$
Suppose every edge has $F\le15$. Each of these six-pair exteriors
then uses at least four units of $W$. For edges $AB,AC$ the exteriors
intersect in $16-18+|B\cap C|\le1$ sites, so their internal pairs
are disjoint. The maximum disjointness degree $l$ therefore satisfies
$4l\le W$, giving $l=1$ or $2$.

Write $o_A,s_A$ for the numbers of blocks meeting $A$ in zero or one
sites. Every noncrossing meets some anchor in at most one site. Exclude
the two incidences of the anchors with each other to get
$7\le22-F\le o_A+s_A+o_B+s_B$. Summation over all $o$ edges gives
$7o\le \sum_A o_A(o_A+s_A)\le 2l(o+s)$.

Use $4l+s+o\le19$, $(7-2l)o\le2ls$, and $11s+36o\ge264$.
For $l=1$ they force $o=4,s=11$. For $l=2$ they force $o=6,s=5$.
Both require $e=44$, and in both cases $h\le27$ and $\delta\le7$.
But $a+b\ge7$ makes the right side of (1) at least 206, attained at
$a=2,b=5$, while the left side is at most 196. This contradiction
proves the claim.

The Lean theorem
[FifteenCrossings.sixteen_crossings](../../../ArkLib/Research/ProximityGap/Frontier/FifteenCrossings.lean)
proves the contradiction from the explicit census hypotheses.
The derivation of those hypotheses from the marked sets above remains
a written argument.
