# A single exceptional projectivity can coexist with complete cancellation

The [all-map bound](paley-all-map-gain.md) permits the identity to be exceptional. Here we test whether the inputs to that argument suffice to exclude it. We construct a **different ternary kernel**, on every large prime field, with an exact positive rectangle, power cancellation at every other projectivity of that rectangle, and complete correlations within $o(\sqrt p)$ of the true character for every fixed order of distinct shifts. Even its nonconstant additive Fourier magnitudes are $(1+o(1))\sqrt p$. This is an obstruction to a proof method. The constructed function need not be multiplicative and is not the quadratic character.

## Statement

Fix $0<\epsilon<1/4$ and $p^\epsilon\le N\le p^{1/2-\epsilon}$. Write $\chi$ for the quadratic character modulo $p$. There exist disjoint $A,B\subset\mathbb F_p$ with $|A|,|B|\asymp_\epsilon N$ and a function $f:\mathbb F_p\to\{0,1,-1\}$ with the following properties.

* $f(0)=0$, $|f(x)|=1$ off zero, $f(-x)=\chi(-1)f(x)$, and $\sum_x f(x)=0$. At most $O(N^2)$ entries differ from $\chi$.
* All entries $f(a-b)$ on $A\times B$ are one. For **every** nonidentity $T\in{\rm PGL}_2(\mathbb F_p)$,
$$
  \frac{\|(f(a-T(b)))_{a\in A,b\in B}\|_{\rm op}}{\sqrt{|A||B|}}
   \ll_\epsilon (\log p)^{3/2}\left(N^{-1/2}+N/\sqrt p\right).             \tag{1}
$$
At an infinite output use any entry bounded by one. The same estimate holds for the true character on these sets at **all** maps, including the identity.
* For every fixed $h\ge1$, uniformly in the distinct shifts $x_1,\ldots,x_h$,
$$
 \sum_t\prod_i f(x_i-t)=\sum_t\prod_i\chi(x_i-t)+O_{\epsilon,h}(Np^{\epsilon/2}). \tag{2}
$$
The same holds for repeated shifts by deleting even powers away from their zeros. Also, uniformly in $\ell\in\mathbb F_p$,
$$
             \left|\sum_t(f(t)-\chi(t))e^{2\pi i\ell t/p}\right|
                       \ll_\epsilon Np^{\epsilon/2}.                     \tag{3}
$$
Thus all nonzero additive frequencies have magnitude $\sqrt p+O_\epsilon(Np^{\epsilon/2})$ by the usual Gauss sum identity.
* More generally, for any fixed list length $h$ and any nonconstant fractional linear functions $R_i$ on this field, omitting their poles, one has
$$
   \sum_t\prod_i f(R_i(t))
       =\big(1+O_{\epsilon,h}(N^2/p)\big)\sum_t\prod_i\chi(R_i(t))
                                    +O_{\epsilon,h}(Np^{\epsilon/2}).     \tag{4}
$$
In particular the complete bound remains $O_{\epsilon,h}(\sqrt p)$ whenever the original rational product is not a constant times a square. One may require all assertions up to any prescribed fixed maximum order simultaneously, and choose a sequence with maximum order tending to infinity sufficiently slowly.

For the usual projective lift convention the altered matrix is still exactly translation invariant on finite inputs and has the correct sign on transposition. It need not transform by row and column signs under all projectivities. Nor do we claim the exact two-point identity or the exact arithmetic constraints on elliptic traces. These are genuine extra inputs available in the Paley problem.

## Random lists and three elementary bounds

Draw two independent lists $a_i,b_j$, each of $N$ independent uniform field elements. With high probability all $2N$ values are distinct by $N^2/p=o(1)$. We use three more events of probability tending to one.

1. The maximum number of edges $(i,j)$ at any unoriented nonzero difference $\{\pm(a_i-b_j)\}$ is at most $C_\epsilon$. In fact the maximum has bounded moments of every fixed order (the bound may depend on the order). For a prescribed difference expose a sequence of witnesses, each using at least one new index. At each step with one or two new indices, the choices of indices cost $O_r(N^2)$ for a sequence of fixed length $r$, and one fresh uniform value is forced up to two choices. A union bound over the $p$ differences gives $O_r(p(N^2/p)^r)$. If no such sequence exists, every witness uses the at most $2r$ indices of a maximal sequence, so their count is bounded by $4r^2$. Taking $r$ large gives failure below any fixed inverse power, and the moment statement follows from the trivial $N^2$ bound. These claims apply also to arbitrary sublists.
2. Each list has at most $C_\epsilon$ hits with its image by any nonidentity projectivity. For a fixed projectivity, among distinct list values at most two hits are fixed sites. The other directed edges have indegree and outdegree at most one. Greedy selection of one edge at a time and removal of all edges meeting it selects at least a quarter of these edges with mutually distinct endpoints. The probability that some map admits $r$ such disjoint edges is $O(p^3(N^2/p)^r)$ by independence on disjoint indices. Take $r$ large.
3. For every $z\in\mathbb F_p$ there are $O((\log p)^3(1+N^3/p))$ solutions to
$$
                       a_i-z=\pm(a_k-b_j),                              \tag{5}
$$
excluding $i=k$ for the plus sign. Indeed the $r$-th moment for $r=\lceil\log p\rceil$ counts sequences of triples. Each slot is old or fresh. All-old choices cost $O(r^3)$ per step, and if any new variable occurs it can be exposed last with probability $1/p$ of its forced value. In the minus case $i=k$ gives coefficient two, still invertible. Thus the moment is bounded by $(C r^3(1+N^3/p))^r$. Apply Markov with a sufficiently large constant and sum over $z$.

The true Paley matrix on the two lists has normalized norm $O(\sqrt{\log p/N})$ simultaneously for all $T$. To see this, condition on distinct row labels. The $N$ columns, evaluated independently at $T(b_j)$, have second moment matrix of norm $O(1)$ by the complete projective identity, since the image is uniform off one projective site. Each column has squared norm at most $N$. Apply [matrix Chernoff, Corollary 5.2](https://arxiv.org/pdf/1004.4389#page=20) to the sum of their outer products at threshold $C N\log p$, with a constant large enough to sum over fewer than $p^3$ maps. A lift sign on a whole column changes no outer product.

## Planting a rectangle

Call each unoriented nonzero difference a class and choose one representative $d$ of each. Take disjoint intervals $I,J$ of sizes $\asymp p$ whose difference set misses its own negative, for instance the integer points of $[0,p/10]$ and $[p/4,7p/20]$. Choose all differences in $I-J$ as representatives.

Put $K=C_\epsilon$ from event 1. Independently give each index in each list a mark equal to $1$ with probability $\alpha$ and $-\alpha/(1-\alpha)$ otherwise. Choose $\alpha>0$ sufficiently small that $(1+\alpha/(1-\alpha))^K\le2$. Write $F_i$ for the mark times $\mathbf1_{a_i\in I}$ and $G_j$ for the mark times $\mathbf1_{b_j\in J}$. The sets of sites in those intervals with mark $1$ are $A,B$. They have sizes $\asymp_\epsilon N$ with high probability.

For a class $d$ let $E_d$ be its incident edges, so $a_i-b_j=\pm d$. If $E_d$ is empty keep $\chi(d)$. Otherwise give $f(d)$ a random sign with mean
$$
                           1-\prod_{(i,j)\in E_d}(1-F_iG_j).             \tag{6}
$$
By the choice of $\alpha$ the mean is in $[-1,1]$ on event 1. Use independent coins over classes and impose $f(-d)=\chi(-1)f(d)$. In defining the sampling scheme off event 1 one may use an arbitrary fallback. Every desired difference is a representative and at least one factor in (6) vanishes, forcing $f(a-b)=1$.

For any nonidentity $T$, the number of altered entries on the full two lists is at most
$$
                     O_\epsilon\big(N+N(\log p)^3(1+N^3/p)\big).
$$
Indeed apply (5) to each $z=T(b_j)$, allowing one infinite column separately. The excluded plus case costs at most $N$ entries per column where $z$ belongs to the original second list. There are $O_\epsilon(1)$ such columns by event 2. Bound the perturbation in operator norm by its Frobenius norm, and restrict to the positive-density marked subsets. This gives (1) before balancing.

## Preserving complete products

We prove a slightly more precise form of (4) before the final balancing. Discard poles, zeros and coincidences $R_i(t)=\pm R_j(t)$ between functions not identically equal up to sign. Only $O_h(1)$ arguments are discarded. Group functions identical up to sign, using the same sign rule for $f$ and $\chi$, and remove even powers. The empty case is immediate. We can thus assume all surviving classes are different at every retained argument. The proof allows a fixed bounded coefficient $w(t)$ in the sum, and works simultaneously for any prescribed polynomial number of these weights, including the additive phases in (3).

First condition on the lists and marks. The expectation over the independent coins is obtained by taking the product of the class means with the orientation signs. Changing one coin affects at most $2h$ summands of magnitude at most one, and only $N^2$ coins are used. Bounded differences, applied separately to real and imaginary parts, gives error $O_h(N\log p)$ with failure probability smaller than any fixed inverse power. This covers all $O_h(p^{3h})$ choices of the functions.

Expand the conditional means on event 1. For a class with representative $d$ its mean is
$$
 \chi(d)\prod_{i,j}(1-\mathbf1_{(i,j)\in E_d})
       +1-\prod_{i,j}(1-F_iG_j\mathbf1_{(i,j)\in E_d}).
$$
The expansion truncates after $K$ edges per class, since larger products vanish. Each nonempty selection of edges can be counted as ordered distinct edges divided by its factorial. Expanding their incidence indicators specifies an orientation for each selected difference. Thus each resulting term is a bounded coefficient times a sum over edge slots with constraints
$$
                     a_i-b_j=\sigma R_l(t),\qquad \sigma\in\{\pm1\}.
$$
Each edge slot either carries the factor $F_iG_j$ or carries no mark. Coefficients depend only on $t$, the fixed functions, orientation conventions and which terms were chosen. In the part using no marks the coefficient is always a constant multiple of $w(t)\prod_l\chi(R_l(t))$.

We may ignore terms in which slots share a row or column index at cost $O_{h,\epsilon}(N)$ in the complete sum. To see this, fix the common row $a_i$ and two different columns. The two displayed constraints imply that one column value is a projectivity of the other, by solving the first equation for $t$ and substituting in the second. If the projectivity is the identity there is no pair of distinct column values. Otherwise event 2 gives $O_\epsilon(1)$ possibilities and each determines $t$. The same holds with rows and columns exchanged. The same edge cannot occur twice since the classes are distinct and within each class we selected distinct edges. Thus only $O_{h,\epsilon}(N)$ arguments have such collisions, and there are only $O_{h,\epsilon}(1)$ choices per argument by event 1.

It remains to control each term summed over disjoint edges. Below we take moments on the **original independent sample**, without conditioning on any of the three events. If the term has $s$ edge slots, color the row indices and the column indices independently and uniformly with $s$ colors. Retain just the assignments using color $l$ in both endpoints of slot $l$. Averaging over the coloring and multiplying by $s^{2s}$ recovers the disjoint sum exactly. For a fixed coloring the sum is
$$
                      \sum_t W(t)\prod_{l=1}^s D_l(t),
$$
where $W$ is the deterministic bounded coefficient. The $D_l$ are independent processes. Each counts the pairs from its two color groups satisfying its difference equation, possibly weighted by $F_iG_j$. Its mean $\mu_l$ is zero when marked by centering of the marks conditional on the positions, and otherwise is the product of the two color-group sizes divided by $p$. In particular $|\mu_l|\le N^2/p$. All fixed moments of $\sup_t|D_l(t)|$ are bounded uniformly in the coloring by the argument of event 1, since only nonzero differences are used.

Telescope the difference between the product of the $D_l$ and the product of their means. In each term condition on all factors except the one centered factor. The sum is then
$$
                  \sum_{i,j} Z(\mathbf a_i,\mathbf b_j),
$$
over one color pair, with $\mathbf a_i,\mathbf b_j$ the site and its mark. For a deterministic function $U$ of the difference, extended by zero outside the retained range, the kernel is either
$$
       U(a_i-b_j)-p^{-1}\sum_d U(d)
                   \quad\text{or}\quad F_i G_j U(a_i-b_j).
$$
Indeed the fractional linear argument in that slot is injective on the retained range. The supremum of $U$ is bounded by a constant times the product of the suprema of the other factors or means. Both kernels have conditional mean zero given either endpoint alone, by uniformity in the first case and by independence of the marks in the second.

For any fixed positive integer $k$, expanding the $2k$-th absolute moment leaves only tuples with no singleton row or column index. There are $O_k(N^{2k})$ of them because each side uses at most $k$ indices. Thus the conditional moment is $O_k(N^{2k}\|U\|_\infty^{2k})$. Integrating over the other color groups, summing the bounded number of terms, then applying Jensen to the coloring average gives $O_{h,\epsilon,k}(N^{2k})$ for the centered disjoint sum. Importantly the comparison term for a given coloring is $(\prod_l\mu_l)\sum_t W(t)$, and one averages these comparison terms over colorings as well.

Take $k$ sufficiently large depending on $\epsilon,h$ and the number of weight choices. Markov and a union bound show that every term differs from its comparison by $O_{h,\epsilon}(Np^{\epsilon/2})$ simultaneously. The comparison vanishes if there is a marked edge, and otherwise is a constant times the original weighted complete sum. The empty selection gives coefficient one. Every nonempty unmarked selection costs $O_{h,\epsilon}(N^2/p)$ in the coefficient. This proves (4). In (2) the unmodified distinct-shift sum is $O_h(\sqrt p)$ by the split character bound, and in (3) it is at most $\sqrt p$ by the Gauss sum identity. Thus the multiplicative errors are absorbed by the asserted additive errors.

## Balancing and scope

For $p\equiv3\bmod4$ balance is automatic. Otherwise (2) for one shift bounds the imbalance by $O_\epsilon(Np^{\epsilon/2})$. It is divisible by four since equal signs occur in pairs and $p-1$ is divisible by four. Flip the required number of previously untouched classes of the majority sign, of which there are $\gg p$. Choose these classes uniformly without replacement. For any fixed $z$ and $a_i$ there is at most one class of $a_i-z$ to hit. Each class covers at most two indices $i$ at this $z$. The probability of hitting at least $r$ different such classes is at most
$$
                  O_{\epsilon,r}\big((N^2p^{\epsilon/2}/p)^r\big)
$$
by a union bound over their choices. For fixed sufficiently large $r$ this summably excludes all $z$ as $p$ grows. Thus one can balance at cost $O_\epsilon(N)$ further entries in each transformed rectangle and $O_{\epsilon,h}(Np^{\epsilon/2})$ in each complete test. No prescribed difference is flipped.

The example leaves the identity as the only exceptional placement of this rectangle at any sufficiently small fixed power threshold. In particular no deduction from rarity of exceptional maps, the shift correlation estimates at Weil scale, translation invariance and asymptotic Fourier flatness alone can exclude the identity. Exact multiplicativity or another condition not stable under this modification is needed to distinguish the genuine Paley kernel.
