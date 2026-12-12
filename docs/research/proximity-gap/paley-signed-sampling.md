# Sampling tests that miss a large Paley moment

A high moment has two uses here. It detects a small number of nearly constant columns, and its expansion lets us use a complete character sum. The hope is that combining exact sampling identities, positivity of the individual terms and joint information about many named columns will remove the square-root remainder. There is an obstruction even when the underlying matrix is the **actual prime-field Paley matrix**.

The construction uses signed weights on genuine subsets of prescribed size. Every small observation has a probability distribution. Summing over all columns detects the problem with the weights. In fact one explicit polynomial has negative expected square. This is a limitation on a set of tests, **not** a counterexample to Paley discrepancy.

## Statement

For an odd prime $p$ write $c_y(x)=\chi(x-y)$ with $\chi(0)=0$. For $|A|=m$ put
$$
 B_y(A)=\frac1m\sum_{x\in A} c_y(x),\qquad S_r(A)=\sum_{y\in\mathbb F_p} B_y(A)^{2r}.
$$
If a partner of size $b$ has relative discrepancy $\rho$, then $S_r(A)\ge b\rho^{2r}$ by convexity. Thus for each $\epsilon>0$, a uniform bound $S_r(A)\ll p^{\epsilon/2}$ at $m\ge p^\epsilon$ for some fixed $r=r(\epsilon)$ would suffice.

Fix $\beta,\kappa,\alpha>0$ with $\alpha+\beta+\kappa<1/2$. Put
$$
 m=\lfloor p^\beta\rfloor,\qquad q=\lfloor\kappa\log_2 p\rfloor,\qquad w=p^\alpha.
$$
For all sufficiently large $p$ there is a single normalized signed measure $\mu$ on the $m$-subsets with the following properties.

1. Name at most $q$ field elements $T$. Inspect $A\cap T$ and the **entire histogram** on $A$ of the vectors $(c_y(x))_{y\in T}$, including zeros. Every possible observation has nonnegative mass. One can use only some labels as columns and the others solely for membership queries. All these laws are consistent under restriction.
2. Sampling any fixed number of sites independently and uniformly from $A$ and then averaging over $\mu$ gives a genuine joint law, with exactly the multiplicity probabilities for an $m$-set. This includes arbitrary fixed groups of overlapping tuples. Every identity valid separately on each $m$-set still holds upon linear averaging.
3. For fixed $D,s\ge1$ and every polynomial $H\in\mathbb F_p[X]$ of degree at most $D$,
   $$
    \mathbb E_\mu\left(\frac1m\sum_{x\in A}\chi(H(x))\right)^{2s}\ge0.      \tag{1}
   $$
   Thus mixed sign positivity as used in the [four-trace calculation](paley-four-traces.md) is preserved at every fixed order. The threshold on $p$ can depend on the orders.
4. Nonetheless, for each fixed $r$ with $r\beta>1$,
   $$
      \mathbb E_\mu S_r=(1+o(1))w,\qquad
      \mathbb E_\mu S_r^2=(1+o(1))w.                                  \tag{2}
   $$
   The variance is negative. In particular even a bound of order $p^{\beta/2}$ cannot follow from the local positivity tests when $\alpha>\beta/2$.

## Construction

Write $U$ for the uniform law on all $m$-subsets. To sample $Q$, take $y$ uniformly in the field and $\sigma$ independently uniform in $\{-1,1\}$. Then take a uniform $m$-subset of
$$
 C=C(y,\sigma)=\{x:c_y(x)=\sigma\},\qquad K=|C|=(p-1)/2 .
$$
Define $\mu=(1-w)U+wQ$. The weight of $U$ is negative. To see positivity of an observation it suffices to show that its likelihood under $Q$ is at least $1-o(1/w)$ times its likelihood under $U$. The fact that the comparison is **relative**, even for extremely rare histograms, matters.

### Full histograms on named columns

Let $t=|T|\le q$ and $R=A\cap T$. Outside $T$, partition the field into cells indexed by $v\in\{-1,1\}^T$ with sizes $N_v$. Write $M_v$ for their sizes inside $C$. Uniformly for $y\notin T$,
$$
 N_v=p2^{-t}+O((t+1)\sqrt p),\qquad
 M_v=\tfrac12 N_v+O((t+1)\sqrt p).
$$
Indeed expand the cell indicator outside $T$ as $2^{-t}\prod_{z\in T}(1+v_z c_z(x))$. Every nonconstant term is bounded by the [split character estimate](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean). Including $c_y$ leaves an odd factor at $y$. Removing the named sites and the exceptional point $y$ costs $O(t+1)$.

Specify all the outside counts $n_v$, with $\sum n_v=m-|R|$. The sites in $R$ contribute known vectors. The ratio of the conditional and unconditional probabilities for these data is exactly
$$
 \mathbf1_{R\subseteq C}\frac{(p)_m}{(K)_m}
               \prod_v\frac{(M_v)_{n_v}}{(N_v)_{n_v}},                  \tag{3}
$$
where $(a)_b=a(a-1)\cdots(a-b+1)$. For $y\notin T$ this equals
$$
 \mathbf1_{R\subseteq C}\,2^{|R|}
     \left(1+O\left(\frac{m(t+1)2^t}{\sqrt p}
                         +\frac{m^2 2^t}{p}\right)\right).
$$
In fact $N_v,M_v\gg p2^{-t}$, so replacing falling factorials by powers in the ratio costs a relative $O(m^2 2^t/p)$ using $\sum n_v^2\le m^2$. Each factor $2M_v/N_v$ differs from one by $O((t+1)2^t/\sqrt p)$ and the exponents sum to at most $m$. Both error bounds are $o(1/w)$.

For fixed $\sigma$, the number of $y\notin T$ with $R\subseteq C$ is $p2^{-|R|}+O((t+1)\sqrt p)$ by the same expansion in $y$. Thus the average of (3) over the allowed choices, with denominator $2p$, is $1+o(1/w)$. Discarding the nonnegative contributions from $y\in T$ proves property 1. Restricting an observation just sums its masses. For a given ordered tuple with distinct support $R$ and length $k$, its mass is $\mu(R\subseteq A)/m^k$. This proves property 2 since the multiplicity law does not depend on the chosen $m$-set.

### Positivity for polynomial tests

Here is a useful estimate for sampling without replacement. Let a population of size $N\asymp p$ carry values in $\{-1,0,1\}$ with $O_D(1)$ zeros and sum $O_D(\sqrt p)$. For a uniform sample of size $m$ let $B$ be the sample mean. Then for each fixed $s\ge1$,
$$
        \mathbb E B^{2s}=L_s(m)+O_{D,s}\left(m^{-s}\frac mp\right),       \tag{4}
$$
where $L_s(m)\asymp_s m^{-s}$ is the same moment for $m$ independent fair signs.

To prove (4), randomly order the sample and expand the power over the $m$ indices. A tuple with $e$ indices of odd multiplicity has at most $s+e/2$ distinct indices. For $e=0$ the expected product is $1+O_{D,s}(1/p)$. These tuples give exactly $L_s(m)$ in the fair sign model. For $e>0$ the expected product is $O_{D,s}(p^{-e/2})$. Indeed, exclude equalities among the distinct draws by inclusion-exclusion. In each term a block of $j$ merged draws costs $O(p^{1-j})$ after normalization, with another factor $p^{-1/2}$ for odd total multiplicity. If $j\ge2$ then $j-1\ge j/2$. The singleton blocks also save half a power for each odd index. The denominator for $l$ draws is $(N)_l\asymp_s p^l$. Summing the resulting bounds for even $e\ge2$ gives (4).

If $H$ is nonzero and is a constant times a square, its signs are constant except at $O_D(1)$ sites. Its moment under either law is $1+O_{D,s}(1/p)$ since both have uniform one-point inclusion and changing one value costs $O_s(1/m)$. The zero polynomial is immediate. Otherwise the complete sum of $\chi(H)$ is $O_D(\sqrt p)$ by the [Weil bound](https://www.math.tau.ac.il/~rudnick/papers/acta2010.pdf#page=1), after removing even factors. The same holds on $C$ except for at most $D$ values of $y$. Indeed the additional sum has polynomial $(X-y)H$, which still has an odd factor if $H(y)\ne0$. Apply (4) on the whole field and on all nonexceptional classes, discarding the other nonnegative moments under $Q$. The lower bound on (1) is $L_s(m)(1-O_{D,s}(wm/p))>0$. This proves property 3.

### A square that detects the signed weights

Under $U$, equation (4) gives $\mathbb E_U S_r\ll_r pm^{-r}=o(1)$. By Cauchy–Schwarz,
$$
 \mathbb E_U S_r^2\le p\sum_z\mathbb E_U B_z^{4r}\ll_r p^2m^{-2r}=o(1).
$$
Under $Q$ the planted term $B_y^{2r}$ is exactly one. For $z\ne y$, the restriction of $c_z$ to $C$ has sum of magnitude at most one by the two-point character identity. The same estimates applied to $S_r-1$ conditional on $C$ give $\mathbb E_Q S_r=1+o(1)$ and $\mathbb E_Q S_r^2=1+o(1)$. This proves (2).

Consequently $\mathbb E_\mu(S_r-\mathbb E_\mu S_r)^2=-(1+o(1))w^2$. Although each small observation has a genuine law, no joint probability on subsets can represent even these moments together. In fact $S_r^2$ uses only **two named columns per summand**. Each summand has a legal expectation. The contradiction requires positivity for a square involving all the columns at once.

This gives a test for further approaches. A proof using a nonnegative combination of local inequalities and identities valid on each $m$-set would hold for $\mu$ too. A global positive semidefinite constraint, or the nonlinear factorization of expectations for independent groups sampled from a single fixed set, can distinguish the model. Showing that such constraints imply the required saving is open.

A [second signed law](paley-joint-positivity.md) retains positivity on global squares of bounded degree in the site indicators and the indicators of columns that are constantly positive. The obstruction then appears at a higher degree.

## An exact two-column witness

Take $p=1019$, $m=16$, $w=2$ and $r=24$. The [integer verifier](../../../scripts/probes/probe_paley_signed_sampling.py) groups the $2p$ classes by their populations on columns $0,1$, giving 114 profiles. It checks **all 3,281 histograms** with strictly positive mass and total probability one. This covers every ordered pair of distinct columns. The affine group acts transitively on such pairs and preserves $U,Q$, with at most a simultaneous change of sign on the entries. The zero cells record membership of the named labels.

The same histogram yields the first and second moments by evaluating $p B_0^{2r}$ and $p B_0^{4r}+p(p-1)B_0^{2r}B_1^{2r}$. Exact rational arithmetic gives
$$
 -1.967<\mathbb E_\mu S_r^2-(\mathbb E_\mu S_r)^2<-1.966 .
$$
This finite witness checks two-column positivity and the variance violation. The asymptotic statements above are written proofs.
