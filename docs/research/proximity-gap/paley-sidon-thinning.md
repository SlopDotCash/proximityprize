# Three scales of simultaneous Sidon thinning

Consider any two disjoint $N$-sets $A,B$ in the projective line over $𝔽_p$, $N≥p^α$ for fixed $α>0$. Set $X=A∪B$. Any bounded real matrix on the rectangle is allowed, in particular the signed projective Paley kernel. We select $U⊂A,V⊂B$ of the same prescribed size $m$. The signed average changes by at most $m^{-1/4}$. The same choice of $U,V$ works in **every** chart below.

A chart identifies all but at most two points of the projective line with a finite abelian group, written additively. Use ordinary additive, split multiplicative and nonsplit torus charts after all projective changes of coordinates. In the last case the nonsplit torus $𝔽_{p^2}^×/𝔽_p^×$ acts regularly on the one-dimensional subspaces of $𝔽_{p^2}$ over $𝔽_p$. More generally any family of at most $p^C$ such charts works, even chosen from knowledge of the rectangle before sampling, provided multiplication by two in each group has kernel of bounded size. For the stated charts one projective-coordinate family per type suffices, since changing group coordinates by an automorphism and translation preserves two-term sum coincidences.

For a set $Y$ in group coordinates let $E(Y)$ count ordered solutions of $x+y=z+w$ in $Y$, including repetitions. Write $X^*$ for the chart part of $X$ and assume in every chart
$$
                           E(X^*)≤C_0N^{2+κ},\qquad 0≤κ≤1.
$$
One may take $κ=1$ unconditionally. Individual energy bounds for $A,B$ suffice by Cauchy on difference counts and the triangle inequality on sums. Write $s=2-κ$. Fix $ε>0$ and take $m≥N^ε$ for the statements below. Constants may depend on the fixed parameters. The conclusions hold for sufficiently large $N$.

| Upper bound on $m$ | Conclusion on $Y=(U∪V)^*$ in every chart |
|---|---|
| $N^{s/2-ε}$ | $E(Y)=2|Y|^2-|Y|+O(m^2N^{-ε/2})$ |
| $N^{s/3-ε}$ | Deleting $O(1+mN^{-ε/2})$ sites makes $Y$ Sidon |
| $N^{s/4-ε}$ | Deleting $O(1)$ sites makes $Y$ Sidon |

Sidon means that two summands, even allowing a repeated summand, are determined as a multiset by their sum. The deletions may depend on the chart. At either of the last two scales, deleting also the missing chart points and balancing the two sides by removing arbitrary additional sites costs $O(m^{-1}+N^{-ε/2})$ more in the mean. Thus a bias $p^{-o(1)}$ survives all the stated losses. For energy $N^{2+o(1)}$ the exponents before an arbitrarily small slack are $1,2/3,1/2$. Compared with [generic restriction](paley-generic-restriction.md), this gives explicit larger sizes for this particular set of relations. It does not impose uniqueness of all short algebraic expressions.

## Proof

Sample $U,V$ independently and uniformly without replacement. A particular set of $j$ sites is included with probability at most $(m/N)^j$. The average of the matrix has the prescribed expectation and variance $O(1/m)$, by conditioning on the sampled rows and applying the variance formula for sampling a bounded population without replacement twice. Thus the mean requirement holds with probability $1-O(m^{-1/2})$.

In a fixed chart let $Z$ count nontrivial ordered coincidences among the sampled sites. There are $O(N^{2+κ})$ candidate coincidences on four distinct sites. A three-site coincidence has shape $2x=y+z$ after permutation, since equality with a common summand cancels. By Cauchy the number of candidates of this kind is $O(N^{(3+κ)/2})$: the representation function of $y+z$ has squared norm $E(X^*)$ and the multiplicity function of $2x$ has squared norm $O(N)$. A two-site coincidence requires $2x=2y$ and has $O(N)$ candidates. Consequently a bound for the first moment is a constant times
$$
           μ=\frac{m^4}{N^{s}}+\frac{m^3}{N^{(1+s)/2}}+\frac{m^2}{N}.
$$

For any fixed positive integer $h$,
$$
                  E[Z^h]\ll_h(1+μ+m^3/N)^h.                  \tag{1}
$$
Indeed order the $h$ coincidences in the expansion and sum their weights $(m/N)^{\#\text{distinct sites}}$, which upper bound their probabilities. At each step a coincidence disjoint from previous sites costs $O(μ)$. If it meets previous sites and introduces $j≥1$ fresh sites, then $j≤3$ and, fixing the pattern and previous sites, all but one of its new sites determine the last up to bounded ambiguity. This uses coefficients $±1,±2$ after cancellation and the kernel hypothesis. There are $O_h(N^{j-1})$ choices and the extra weight is $(m/N)^j$. A coincidence using only previous sites has $O_h(1)$ choices. This proves (1).

At the first scale the parenthesis in (1) is $O(m^2 N^{-ε})$ since $s≤2$. Markov with $h$ sufficiently large in terms of $C,α,ε$ and a union bound over the charts prove the first line. The trivial ordered coincidences number exactly $2|Y|^2-|Y|$.

Let $J$ be the maximum number of coincidences with pairwise disjoint supports. Counting such unordered families gives, for any integer $r≥1$,
$$
              \Pr(J≥r)≤(C_1 μ)^r/r!≤(e C_1 μ/r)^r.          \tag{2}
$$
The support of a maximal family meets every coincidence, so $4J$ deletions suffice. At the second scale $μ\ll m N^{-ε}$, using $2s/3≤(1+s)/2$. Take $r=\lceil m N^{-ε/2}\rceil$. At the third scale $μ\ll N^{-ε}$, since $3s/4≤(1+s)/2$ and $s≤2$. Take $r$ a sufficiently large constant. In both cases (2) survives the same union bound. Intersect these events with the mean requirement to finish.

## Projective overlaps and the limitation of nonzero shifts

There is a further simultaneous conclusion at all three scales. For every nonidentity projectivity $T$,
$$
 |(U∪V)∩T(U∪V)|\ll 1+m^2/N+mN^{-ε/2}.
$$
At the third scale this improves to $O(1)$. Indeed remove at most two fixed points. The graph of $x↦T(x)$ within $X$ has bounded degree and at most $2N$ directed edges. A greedy matching keeps at least one fourth of the directed edges on the sample. Apply (2) with $μ$ replaced by $m^2/N$, taking $r=\lceil C_2 m^2/N + mN^{-ε/2}\rceil$ for large $C_2$, or a large constant at the third scale. There are fewer than $p^3$ projectivities.

At $m≤√p$, a Sidon union gives $|V∩gU|≤1$ for every translation $g$ of its chart, hence $E(U,V)=m^2$. But every row participation $e_U$ in the [mixed estimate](paley-mixed-participation.md) is then $(2m-1)/m^2$, so that estimate does not save. Likewise the [all-shifts bound](paley-all-shifts.md) applies to near-minimal-energy samples only if their size lies in its strip near $√p$. In that range it bounds all nonzero shifts, whereas the shift zero has normalized operator norm exactly one. Thus thinning preserves the unresolved original average.
