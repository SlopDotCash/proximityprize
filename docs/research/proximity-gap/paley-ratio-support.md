# An unweighted cross-ratio criterion for Paley discrepancy

Can we discard both the field labels of a proposed domain and the **multiplicities** of its cross-ratios? For a general set this discards much of the information in the fourth trace. One can nevertheless make this reduction for the uniform discrepancy problem. The price is passing to a smaller polynomial size. The resulting test is a single quadratic character sum on a set with a prescribed multiplication table and a symmetry under subtraction from one.

Let $p$ be an odd prime and $H$ a nonempty subset of $\mathbb F_p\setminus\{0,1\}$. Impose the following purely finite conditions for some $k\ge6$.

1. $H$ is closed under $x\mapsto1/x$ and $x\mapsto1-x$.
2. Join distinct $x,y\in H$ when $x/y\in H$. The map $x\mapsto1-x$ preserves edges.
3. In this graph the neighborhood of **each** vertex induces four disjoint complete graphs of size $k-4$, with no edges between them.

**Criterion.** The prime-field quadratic Paley discrepancy conjecture is equivalent to the following statement. For every $\epsilon>0$ there is $\delta>0$ such that, for all sufficiently large primes and all such $H$ with $k\ge p^\epsilon$,
$$
                      \left|\sum_{x\in H}\chi(x)\right|
                          \le |H|p^{-\delta}.                       \tag{1}
$$
It is still equivalent if attention is restricted to $|H|=6\binom{k}{4}$. The $\epsilon,\delta$ in the different formulations need not agree. Establishing (1) remains open.

The proof has two parts. Any $H$ satisfying the three tests produces an exact **average over genuine domains** of size $k$. Conversely a biased rectangle gives, after selecting some of its sites, a set $H$ satisfying all the tests. In particular the uniformity in (1) is essential. The third test cannot be replaced by a large cardinality alone, even if one requires logarithmically growing complete graphs in the neighborhoods.

## Turning a ratio support into actual domains

Put $r=k-3$. Each vertex of the graph belongs to exactly four maximal cliques, all of size $r$. Indeed a maximal clique through $x$ consists of $x$ together with one component of its neighborhood. Let $\mathcal C$ be this family of maximal cliques. For each $C\in\mathcal C$ put
$$
                   X_C=\{\infty,0,1\}\cup C .
$$
Choose $C$ uniformly. We claim that the ordered cross-ratio of a uniform ordered distinct quadruple of $X_C$ is uniform in $H$ after averaging over $C$.

To see this, order the $r$ elements of $C$ uniformly and consider the resulting normalized tuple $(\infty,0,1,x_1,\ldots,x_r)$. The distribution is unchanged by **any** permutation of the slots followed by the unique projectivity sending the new first three entries to $\infty,0,1$ in that order. It is enough to check the adjacent transpositions, since normalization commutes with changing the initial projective chart.

* Swapping the first two slots inverts every entry of $C$. This is a graph automorphism by the first condition.
* Swapping the next two replaces $C$ by $1-C$, by the second condition.
* Swapping $1$ with $x=x_1$ and dividing all finite entries by $x$ replaces $C$ by
  $$
             C'=\{1/x\}\cup\{y/x:y\in C,\ y\ne x\}.
  $$
  All these entries lie in $H$ and their pairwise ratios lie in $H$. This is a clique of size $r$, hence maximal. The operation on the marked cliques $(C,x)\mapsto(C',1/x)$ reverses itself.
* The other swaps just permute the ordering of $C$.

Thus every operation is a bijection of the uniform finite sample space. [Lean verifies the marked scaling, reflection and inversion involutions](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRatioReanchor.lean). The counting argument here is a written proof.

An ordered cross-ratio means the image of the fourth entry after sending the first three to $\infty,0,1$. By the invariance just proved we can read it off as $x_1$. Each element of $H$ occurs in four cliques, proving the claim. With $e=\chi(-1)$ and $N(X_C)$ the singular four-site count this gives
$$
  \frac1{|H|}\sum_{x\in H}\chi(x)
       =\mathbb E_C \frac{e}{3}\left(\frac{4 N(X_C)}{\binom k4}-1\right).   \tag{2}
$$
This uses the [four-site identity](paley-four-site-rank.md#exact-normalization-and-the-four-site-determinant) averaged over all orderings. Discrepancy implies the required rank law for these projective sets. For a proper projective subset move a missing site to infinity. Alternatively, in computing the fourth trace split the two free vertices by the signs of the two fixed edges. The signed sums on the resulting rectangles have the discrepancy bound for both sizes at least $p^{\epsilon/2}$ and cost $O(kp^{\epsilon/2})$ for smaller sides. Tuples containing infinity cost $O(k^3)$. This proves (1) from unrestricted discrepancy uniformly even when $k$ varies.

There is also a spectral identity. Let $A$ be the adjacency matrix and $M$ the vertex by maximal clique incidence matrix. An edge is in exactly one maximal clique, so
$$
         A+4I=MM^\mathsf{T},\qquad
         \operatorname{rank}(A+4I)\le 4|H|/(k-3).
$$
For any multiplicative character $\psi$, sending the ordered edge $(x,y)$ to $(x/y,1/y)$ permutes the ordered edges by involution. Thus
$$
  \sum_{C\in\mathcal C}\left|\sum_{x\in C}\psi(x)\right|^2
            =4|H|+4(k-4)\sum_{x\in H}\psi(x).                          \tag{3}
$$
In particular the negative direction in (1) is automatic up to $1/(k-4)$. The missing upper bound is an upper bound on this particular sum of squares.

### What happens at each value of the signed sum

For $C\in\mathcal C$ put $D=\{1\}\cup C$, $n=r+1$ and $s_D=\sum_{x\in D}\chi(x)$. For every integer weight function $w$,
$$
      \sum_D w(s_D^2)s_D^2=n\sum_D w(s_D^2)s_D .
$$
Indeed for each marked $x\in D$ the change $(D,x)\mapsto(D/x,1/x)$ multiplies $s_D$ by $\chi(x)$ and preserves its square. Sum over both coordinates of the involution. The [Lean weighted balance theorem](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRatioBalance.lean) needs only closure of the family under this change, a common size, and $1\in D$, $0\notin D$. In particular for $t>0$ the respective counts $a_t,a_{-t}$ of the scores $t,-t$ obey
$$
                     (n-t)a_t=(n+t)a_{-t}.
$$
The constraint controls the ratio of counts within each absolute value. It leaves the total population of high absolute scores undetermined, including the extreme $t=n$.

## Why a general rectangle can be tested on these supports

Take $k$ distinct affine sites $X$ with no nonzero polynomial of degree at most six, in at most twelve distinct sites and of coefficient height at most $128$, vanishing on them. The [selection lemma](paley-generic-restriction.md#finite-selection-with-a-loss-independent-of-the-sample-size) produces such unions of $k=2m$ sites from arbitrary prescribed rectangles. At $t$ sites the excluded set has size $O((1+t)^{11})$ by the univariate argument in (2) of that note, with fixed coefficient height. Hence for starting sizes at least $p^\alpha$ and $m=\lceil p^{\alpha/12}\rceil$ the loss in mean bias is $O_\alpha(p^{-\alpha/12})$. Only sufficiently large primes are needed.

Let $H$ consist of all cross-ratios of $X$. The absence of short relations means that identities between two ratios, or of the form $x/y=z$ among ratios, are true as rational functions of independent indeterminates over $\mathbb Q$. Indeed write each ratio as
$$
             g_{abc}(t)=\frac{(t-b)(c-a)}{(t-a)(c-b)} .
$$
After clearing denominators a difference uses at most twelve variables and each term is a product of at most six differences. Its coefficient height is at most $2\cdot 2^6$. We may therefore establish exactly which ratios meet the test by working symbolically.

A four-set contributes the six distinct functions in the orbit of a single ratio under inversion and subtraction from one. Its 24 orderings give each function four times. Different four-sets give disjoint orbits, since a variable belonging to just one support occurs nontrivially. Thus $|H|=6\binom k4$ and the observed cross-ratio distribution is uniform on $H$.

### Which quotients can themselves be cross-ratios?

For two distinct values $x,y$ in $H$ we have $x/y\in H$ **exactly when** they can be written $x=g_{abc}(t)$, $y=g_{abc}(u)$ with the same ordered base and distinct $t,u$ outside it. Sufficiency follows by direct division. For necessity use unique factorization in the polynomial ring on the sites. Each ratio has four nonassociate linear factors, two in the numerator and two in the denominator. Regard them as edges between variables, signed by numerator or denominator. They form an alternating four-cycle.

First, distinct values on the same support cannot have quotient in $H$. After taking $x$ as variable the other possibilities are $1/x,1-x,1/(1-x),x/(x-1),(x-1)/x$. None of the resulting five quotients is one of the six cross-ratios as a rational function of $x$. A different support is impossible by variable dependence.

On distinct supports exactly two pairs of equal factors must cancel in $x/y$ to leave four factors. The two supports must meet in three sites. The two shared edges must agree in sign and they meet at a vertex, with opposite signs there. Name the meeting vertex $c$, the numerator neighbor $a$ and the denominator neighbor $b$. The remaining site on each cycle then has exactly the incidences in $g_{abc}$. To check the scalar sign, for any chosen fourth site on a four-set the six orders of the other three sites give the six distinct functions, and the two signed edges among the three determine that order. This proves necessity. In particular subtraction from one preserves edges by exchanging the base slots $b,c$.

### Neighborhoods

Fix $x$ on four sites $T$. For each choice of the omitted site $t\in T$ there is a unique ordered base as above. Each of the four choices contributes a clique of $k-4$ neighbors, the images of the remaining sites $u\notin T$. Their supports distinguish the cliques. There are no other neighbors by the quotient characterization.

Neighbors from different choices with different outside sites have supports meeting in just two sites. If they have the same outside site $u$, they are two fractional linear functions of $u$ with coefficients depending only on $T$. The two maps carry $T$ to $\{\infty,0,1,x\}$ in two different orders realizing the same cross-ratio. The permutations between such orders are the identity and the three double transpositions, since these preserve the ratio and the multiplicity is four. Distinct orders therefore have different preimages of zero **and** different preimages of infinity. The quotient has degree two in $u$, with no cancellation of a zero with a pole. A cross-ratio is constant or of degree one in $u$. This excludes the last possible cross edge and proves the third condition.

Finally, if (1) holds for these $H$, averaging over the orderings of $X$ gives the required rank law on $X$ directly, by the same formula as in (2) with no outer average. The fourth trace controls the selected rectangle and the selection loss is a power saving. This proves the converse.

## A logarithmic-size obstruction

The following weaker proposal fails. Require both symmetries, graph automorphism, the exact cardinality $6\binom{k}{4}$ with $k$ polynomial in $p$, and four equal complete components in each vertex neighborhood, but only demand that the component sizes grow at least logarithmically. Even all these requirements allow a fully biased support when $p\equiv1\bmod4$.

For definiteness take $t=\lfloor(\log_2 p)/4\rfloor$ and let $k$ be the smallest multiple of $24\binom t4$ above $p^{1/100}$. Thus $k\sim p^{1/100}$ and $L=\binom k4/\binom t4$ is an integer. Construct $L$ disjoint blocks of $t$ sites with every block a clique, imposing the short polynomial exclusions above on the whole collection. At a step within a block there are $j<t$ prescribed positive signs. Expanding their indicators and applying the squarefree Weil bound gives at least $p/2^j-O((j+1)\sqrt p)$ choices, after discarding the assigned sites of that block. The [general-degree character estimate](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean) suffices. The polynomial exclusions and all previously chosen sites cost $O((1+Lt)^{11})=O(k^{44})=o(p^{3/4})$, so the construction succeeds.

Take only the union of the **within-block** cross-ratios. All values have character one. Orbits are disjoint and no edge joins different blocks because their supports have no common base. Each neighborhood is thus exactly four disjoint complete components of size $t-4$, and the union has the requested cardinality. This refutes replacing the polynomial component scale by a logarithmic one, and does not contradict (1).

## Reproducibility

The [finite verifier](../../../scripts/probes/probe_paley_ratio_reanchor.py) constructs the graph using only support membership. It recovers every normalized chart on eight examples across both prime classes, tests the marked swaps and computes ternary determinants directly to verify (2) and (3). It also constructs a completely biased union of fourteen six-site examples with the correct cardinality for ten sites. These examples test the combinatorial identities directly without enumerating the full family of forbidden polynomials.

~~~sh
python3 -B scripts/probes/probe_paley_ratio_reanchor.py
~~~

For comparison, reconstruction of configurations from distributions of projective invariants is a broader subject. [Boutin and Kemper](https://arxiv.org/abs/math/0405313) treat five-site invariants in the projective plane. The criterion here concerns four-site invariants on the projective line and a uniform discrepancy problem.
