# Which information about four sampled labels determines the Paley sign?

Let $0<\theta<1/2$ be fixed, $n=\lfloor p^\theta\rfloor$ and
$\epsilon=\sqrt{\log p/n}$. For every sufficiently large odd prime
there are disjoint $n$-sets $U,V\subset\mathbb F_p$ with the following
property. Let $\mu$ choose a uniform ordered distinct pair $a,b$ in
$U$ and independently two uniform elements $c,d$ of $V$ with replacement.
Write $P_{ac}=\chi(a-c)$ and
$$
 \eta=P_{ac}P_{ad}P_{bc}P_{bd}=\chi(-\det h)
$$
for the [involution](paley-paired-involutions.md) exchanging both
pairs. The average of $\eta$ under $\mu$ is $O(1/n)$. There is also
a law $\nu=w(h)\mu$ on exactly the same sample space such that

* $0\le w(h)\le 2+O_\theta(\epsilon)$ and $\mathbb E_\nu\eta=1$.
* The joint distribution of **any three coordinates** under $\nu$
  is exactly the original distribution.
* Under either law any $K$ maps have total mass $O_\theta(K/n^4)$.
  On $S=U\cup V$ we have, even for maps outside the sample,
  $$
    \sup_{g\in{\rm PGL}_2(\mathbb F_p)}
       \|(\chi(\det[\widetilde x,g\widetilde y]))_{x,y\in S}\|_{\rm op}
       \ll\sqrt{n\log p},\qquad \widetilde x=(x,1)^\top .
  $$
* For any product $G$ of factors of modulus at most one that all
  miss a common cross edge,
  $|\mathbb E_\nu G-\mathbb E_\mu G|\ll_\theta n^{-1/2}$.
  Missing $ac$, for instance, means that no factor uses both $a$ and
  $c$. Factors using $a,b,d$ and others using $b,c,d$ can be combined.

The last estimate leads to a sharp cost for representing $\eta$ by
such tests. The [fixed-mask estimates](paley-masked-surface.md) for
expectations of nonnegative quantities carry over to $\nu$ with
the loss $\|w\|_\infty$. Even including exact marginal consistency
in those estimates leaves an obstruction. Under $\mu$ one has
$$
 \mathbb E_\mu[\eta\mid a,b]=
      \left(n^{-1}\sum_{v\in V} P_{av}P_{bv}\right)^2 .
$$
Under $\nu$ the two factors in this expectation have unchanged
individual laws but agree almost surely. The construction changes
conditional independence. It gives no counterexample to Paley
discrepancy.

The asymptotic result is a written proof. The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPairedMarginals.lean)
checks a finite example at $p=17$ using nonnegative representatives
and eighth powers mod $17$.

## Selecting the labels

Sample $2n$ independent uniform labels. With probability $1-o(1)$
they are distinct. We first collect estimates valid simultaneously
with probability bounded away from zero.

For distinct columns $c,d$ every pair of prescribed signs occurs on
$n/4+O(n\epsilon)$ rows, and likewise for rows on columns. Indeed the
complete character product sum is $-1$ by the change of variable
$x\mapsto(x-c)/(x-d)$. Condition on the two labels, apply the
bounded independent sample tail bound and sum over all pairs.
The expected squared normalized inner product of two rows is
$O(1/n)$ by the same computation, including a probability $1/p$
of sampling equal labels. The same holds for columns. By Markov
we may require that both averages of squares over distinct indices
are $O(1/n)$. This already proves the bound on $\mathbb E_\mu\eta$.

For disjoint blocks of indices of size at most $r$, condition on
distinct row labels. For each fixed $g$, an independent random column
$v$ in the displayed projective matrix satisfies
$\|v\|_2^2\le r$, $\mathbb E vv^\top\preceq I$. The full projective
matrix has row Gram matrix $pI$ by the same sum with the contribution
at infinity included. Applying $g$ permutes its columns up to signs
and dropping one column decreases the Gram matrix. By
[Tropp, Corollary 5.2](https://arxiv.org/pdf/1004.4389#page=20)
the sum of the column outer products has norm at most $C r\log p$
except with probability $O(p^{-10})$. Here each summand has norm at
most $r$ and the expectation of the sum has norm at most $r$.
Recursively bisect the $2n$ indices as evenly as possible and apply
this to both off-diagonal blocks at each split. At one depth the
blocks have disjoint row and column supports so their combined norm
is the maximum. The sum over depths is $O(\sqrt{n\log p})$, with an
additional diagonal of norm at most one. A union bound over $O(np^3)$
choices suffices, counting failure together with distinctness.

We also need the sharper estimate
$\max_{s,t\in\{\pm1\}^n}s^\top Pt\ll n^{3/2}$ without the logarithm
for just the original rectangle. Conditional on distinct rows, let
$v_j$ denote independent columns, $\sigma_j$ independent uniform signs.
By Cauchy–Schwarz $\mathbb E|\langle s,v_j\rangle|\le\sqrt n$. Thus
$$
 \begin{aligned}
 \mathbb E\max_s\sum_j|\langle s,v_j\rangle|
 &\le n^{3/2}+2\mathbb E\max_s\sum_j\sigma_j|\langle s,v_j\rangle|\\
 &\le n^{3/2}+2\mathbb E\|\sum_j\sigma_jv_j\|_1
 \le 3n^{3/2}.
 \end{aligned}
$$
The first line subtracts an independent copy inside the maximum,
randomly swaps each pair and uses the triangle inequality. For the
second, condition on all signs except one. Averaging that sign gives
half the maximum over $s,t$ of the two remaining sums plus
$|u_s|-|u_t|$ for $u_s=\langle s,v_j\rangle$. Replace the difference
by $|u_s-u_t|$ and exchange $s,t$ if necessary to get the average
with the linear term. Repeat, then use Cauchy–Schwarz coordinatewise.
Choose large absolute constants in the three Markov bounds so their
total failure probability is less than $1/2$.

## Multiplicities and unambiguous samples

Every nonidentity projectivity has $O_\theta(1)$ hits from $S$ to
$S$ with high probability. Apart from at most two fixed points, the
partial permutation has a matching of $k$ disjoint directed edges if
there are $3k$ nonfixed hits, by greedy selection. The probability
of this for any map is at most $p^3(2n)^{2k}p^{-k}$.
Choose $k>3/(1-2\theta)$. This proves the mass bound for any bounded
density.

Call an off-diagonal sample ($c\ne d$) unambiguous if the only hits
are the two displayed transpositions. In each fiber fixing three
distinct indices, all but $o(n)$ completions are unambiguous and
only $O_\theta(1)$ admit a fixed point in $S$, uniformly with high
probability. Here is a proof accounting for dependence of the map
on the missing label.

Choose one witness per bad completion, either an extra transposition
or a fixed point, treating the two types separately. On distinct
labels these witnesses use indices outside the displayed four.
Color all indices outside the original three independently red or
blue. Of $K$ bad completions, at least $K/16$ have a red completion
and blue witness with probability at least $1/16$ by the first
moment and the bound $K$. Condition on the colors, original three
labels and blue labels. A specified witness and the complete pair
among the original three determine the map by three images, hence
also the missing value. For $j=2$ witness indices or $j=1$, the
probability of at least $r$ separated completions with distinct
labels is therefore at most
$$
               \binom{2n}{r}\left(\frac{(2n)^j}{p}\right)^r .
$$
For $j=2$ take $r=\lceil n/\sqrt{\log p}\rceil$ and for $j=1$
take a sufficiently large constant depending on $\theta$. Both
bounds absorb the coloring loss and a union over $O(n^3)$ fibers.
Fix labels meeting all these requirements.

## Correcting the three-coordinate marginals

Give any map fixing a point of $S$ preliminary density one. Give the
other maps density $1+\eta$. The first case implies $\eta=1$ by the
eigenvalue equation of a trace-zero matrix. It includes every repeat
$c=d$, whose density we leave unchanged. Denote this density by $w_0$.

On the remaining draws work with unordered pairs on both sides,
$\Omega=\binom U2\times\binom V2$, restoring the orientations at the
end. Put $F=w_0-1$. Every average on a fiber fixing three labels is
$O_\theta(\epsilon)$ by the pair balance and the fixed point bound.
The mean absolute value of these averages in each direction is
$O_\theta(n^{-1/2})$ by the average of squares estimate.

For a function $f$ on unordered pairs put
$$
 m_i=\frac1{n-1}\sum_{j\ne i} f_{ij},\qquad
 \bar m=n^{-1}\sum_i m_i,\qquad
 (Qf)_{ij}=\frac{(n-1)(m_i+m_j)-n\bar m}{n-2}.
$$
Summation shows $Qf$ has the same vertex averages as $f$.
Consequently
$$
                 R=Q_U F+Q_V F-Q_U Q_V F
$$
has the same fiber sums as $F$ since $(I-Q_U)(I-Q_V)F$ has zero
fiber sums. The formula and the bounds on the vertex averages give
$\|R\|_\infty\ll_\theta\epsilon$ and $\|R\|_1\ll_\theta n^{-1/2}$
using uniform probability. Indeed $Q$ has bounded norm on both
spaces. We want to subtract $R$, but some entries of $w_0$ are zero.

### Moving each correction to positive cells

There is a linear operator $T$ on signed masses on $\Omega$ that
preserves the fiber sums, uses only unambiguous positive cells for
its output and has bounded norms on both spaces. To see this, fix
an input cell $ab,cd$. Choose two new representatives $i',i''$
for each of its four labels, on the same side, all distinct and
fresh. Require that the resulting six-by-six sign matrix is the
original two-by-two matrix with each row and column triplicated.

Write $e_{xy}$ for the mass at an unordered pair and set
$$
 q_i=(e_{ii'}+e_{ii''}-e_{i'i''})/2,\qquad
 A=e_{ab},\quad A'=q_a+q_b,\qquad B=e_{cd},\quad B'=q_c+q_d .
$$
Replace the mass $A\otimes B$ by
$$
                 A'\otimes B+A\otimes B'-A'\otimes B'.             \tag{1}
$$
The difference $(A-A')\otimes(B-B')$ has zero degrees on each
side, since $q_i$ has degree one at $i$ and zero elsewhere.
Each of the 48 output cells is positive because at least one pair
consists of copies of the same sign row or column. Require all
these cells to be unambiguous as well.

There are $\gg n^8$ valid choices for every input. Indeed each
fresh index has at least $n/5$ choices matching the opposite two
original labels. In the resulting product count replace each of
the 16 fresh cross-edge indicators $(1\pm P_{xy})/2$ by $1/2$ in
turn. Fix the other six fresh indices. All other factors separate
between $x,y$, so the cut estimate bounds each replacement error
by $O(n^6 n^{3/2})$. The final product count is at least
$2^{-16}(n/5)^8$. Repetitions cost $O(n^7)$. Each output cell
contains a fresh index, so the uniform fiber estimate removes
$o(n^8)$ choices for ambiguity, even after summing over the 48 cells.

Average (1) over valid choices for each input. The sum of absolute
coefficients is at most $15$, giving the first norm bound. To bound
the absolute row sums, fix an output cell and a term using $j$ fresh
indices. Up to a bounded number of orderings the other $4-j$ labels
are specified original labels. There are $O(n^j)$ possible inputs,
each producing that output in the indicated term with probability
$O(n^{-j})$. This proves the second norm bound.

### Restoring the original sample space

Use $w=w_0-TR$ on $\Omega$. The correction is $O_\theta(\epsilon)$
pointwise and confined to entries of density two. Each changed map
specifies its unique cell because its only hits on $S$ are the two
transpositions. In particular it never also occurs on a repeat.
Thus the weight depends only on $h$ and is nonnegative for large $p$.
After restoring order and repeated columns, every three-coordinate
marginal is exactly right. In particular the density integrates to
one. The fixed point and repeat exceptions have mass $O_\theta(1/n)$,
so
$$
              \|w-1-\eta\|_{L^1(\mu)}\ll_\theta n^{-1/2}.           \tag{2}
$$

## The sharp cost of avoiding a cross edge

For a product $G$ missing $ac$, fix $b,d$. In $\eta G$ everything
except $P_{ac}$ separates between $a$ and $c$. The restriction
$a\ne b$ is a row weight. The cut estimate bounds the conditional
mean by $O(n^{-1/2})$, also for complex weights by separating real and
imaginary parts. The other edges work identically. Apply (2) to
obtain the asserted discrepancy for $G$.

Suppose one writes $\eta$ as a sum of arbitrary functions each
omitting one coordinate, plus $\sum_j\lambda_jG_j$ using products
as above, plus an error of mean absolute value $o(1)$ under $\mu$.
Subtracting the two expectations cancels all the first terms.
The bounded density controls the error. Thus
$\sum_j|\lambda_j|\gg_\theta\sqrt n$ even when different products
miss different edges.

Conversely, take independent uniform signs $r_v$ and
$f_r(a)=\operatorname{sgn}(\sum_v r_vP_{av})$, using zero at zero.
By symmetry
$$
 \mathbb E_r f_r(a)r_c=\kappa_n P_{ac},\qquad
 \kappa_n=n^{-1}\mathbb E|\sum_v r_v|\asymp n^{-1/2}.
$$
For the order estimate interpolate the second moment $n$ between
the first absolute and fourth moments, the latter at most $3n^2$.
Consequently
$$
           \eta=\kappa_n^{-1}\mathbb E_r
                 f_r(a)r_cP_{ad}P_{bc}P_{bd}.
$$
This exact reconstruction of cost $O(\sqrt n)$ works for every sign
matrix. The obstruction concerns the cost of combining estimates.

## Finite checks

For $p=17$ take $U=\{0,1,2,3\}$ and $V=\{4,8,12,16\}$.
Give repeats weight one, positive off-diagonal cells weight three
and negative cells zero. The rule is also to use weight one if
the map fixes any column, and otherwise three or zero according
to its sign. For each ordered distinct row pair exactly eight of
the sixteen draws are positive before reweighting. The four sums
over a missing label are $3,3,4,4$ on admissible triples.
Lean checks these claims by reduction.

The [exact probe](../../../scripts/probes/probe_paley_paired_marginals.py)
checks three examples with projective normalization, every marginal,
the 48-term replacement for all sixteen sign patterns, and the
reconstruction identity for sign vectors up to length nine.

| Prime | Ordered draws | Distinct involutions | Original mean | New mean |
|---:|---:|---:|---:|---:|
| 17 | 192 | 49 | 0 | 1 |
| 8191 | 3,584 | 1,006 | 0 | 1 |
| 2,147,483,647 | 123,462 | 32,490 | $1/361$ | 1 |
