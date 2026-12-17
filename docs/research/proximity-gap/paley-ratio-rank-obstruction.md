# Good Paley rectangles can require many product components

The two [signed](paley-signed-ratio-transfer.md) and [auxiliary](paley-auxiliary-ratio.md) tests use approximations by mixtures of product distributions. Here is an unconditional obstruction using their actual parameter laws. It persists for a fixed positive error in total variation. We give a separate argument for full-field scaling at the end.

## Sparse five-site laws

Fix $\epsilon>0$ and integers $p^\epsilon\le N\le M\le\sqrt p$ with
$$
                         W=N^4 M\le p^{2-\epsilon}.
$$
Take uniform disjoint sets $A,B,S$ of sizes $N,N,M$ in the projective line over $\mathbb F_p$. Draw distinct $a,c\in A$, distinct $b,d\in B$, and $e\in S$, uniformly. Write $g$ for the projectivity taking $a,b,e$ to $\infty,0,1$, and $P$ for the probability matrix of $(u,v)=(g(c),g(d))$.

**Claim.** With probability tending to one, the normalized Paley operator norm on $A\times B$ is at most $N^{-1/8}$, but any approximation of $P$ within total variation $c_\epsilon>0$ by a mixture of $k$ product distributions satisfies
$$
                        k\gg_\epsilon
             \frac{\min(p,N^2 M)}{(\log p)^9}.                         \tag{1}
$$
For an exact approximation the same bound with log exponent seven holds for **ordinary real rank**, including signed decompositions without positivity. At $M=\lfloor\sqrt p\rfloor$, $N\ge p^{1/4}$ and $N\le p^{3/8-\epsilon}$ this is nearly maximal rank. The same proof applies to five ordered distinct sites in a single uniform set $A$ of size $N$, taking $M=N$. Consequently for $N\le p^{2/5-\epsilon}$ it applies to the marginal of the signed test with the sign forgotten, hence to the signed law for **every** choice of vertex signs. In the one-set formulation the good rectangle may use a random disjoint partner of size $N$.

For comparison, a product decomposition by conditioning on $(a,b,e)$ has at most $N^2 M$ components in the three-set case. Conditioning on $u$ always gives at most $p$ components. Thus (1) is sharp up to logarithms. It obstructs a uniform low-rank upper bound, without precluding a different use of the phases of the signed pairing.

### Two counting estimates

Use lists of site slots with at most $C N$ possibilities for each of $a,b,c,d$ and at most $C M$ for $e$, for a fixed absolute constant $C$. The lists may overlap. Place all the slots by a uniformly random injection into the projective line. A counted tuple always uses distinct slots. Put $V_I$ equal to the product of the nominal sizes $N$ or $M$ of the roles in $I$, and $V_\varnothing=1$.

First, with probability $1-o(1)$, for every prescribed $(u,v)$ the number of five-tuples giving it is at most a constant $C_\epsilon$. To see this, expose a sequence of $r$ witnesses each using at least one slot not seen earlier. At a given step with $j$ fresh slots, fix their roles $I$ and the old slots, at cost $O_r(1)$ possibilities for those old slots. There are at most $O_r(V_I)$ choices of fresh slots. Given all previously exposed values, the probability of matching $(u,v)$ is
$$
                              O_r(p^{-\min(j,2)}).
$$
Indeed any three sites of the normalized configuration determine the projectivity to the actual configuration. If $j>2$ expose $j-2$ additional sites first. The other one or two must hit prescribed values in a uniform sample without replacement. Thus every step costs $O_r(p^{-\min(\epsilon,1/2)})$ after summation. Choose $r$ sufficiently large depending only on $\epsilon$ and union bound over at most $p^2$ pairs. If no sequence of length $r$ exists, a maximal sequence uses fewer than $5r$ slots containing all witnesses, proving the assertion. The initial supply of unused sites is always $p-O_r(1)$ in this exposure argument.

Second, consider four roles giving one normalized coordinate, either $(a,b,e,c)$ for $u$ or $(a,b,e,d)$ for $v$. Prescribe any subset of their slots and the value of that coordinate. If $I$ is the set of remaining roles, then simultaneously the number of completions is
$$
                        O\big(\log p(1+V_I/p)\big).                \tag{2}
$$
Here we only need (2) for disjoint role lists. Simultaneous random bounds hold with probability tending to one. For a fixed prescription condition on its slot values. First prove the weaker version with $(\log p)^4$ instead of $\log p$. The $r$-th moment of the number of completions counts sequences of $r=\lceil\log p\rceil$ tuples. At each step each role is fresh or takes one of $O(r)$ old slots. If any fresh slot occurs, expose one of them last. Its value is forced by the other three and the prescribed cross-ratio, at cost $O(1/p)$. Counting the slots gives at most $C' r^4(1+V_I/p)$ per step including the all-old case. Markov's inequality with a sufficiently large constant in (2) beats any prescribed fixed inverse power, so we can union bound over the polynomially many prescriptions. The same bound holds if prescribed values are arbitrary fixed field points rather than the values of slots, by the identical argument and a union bound. For $V_I/p\le p^{-\epsilon/2}$ the bound is $O_\epsilon(1)$ by the first argument with one forced value per step.

To improve the logarithm, assume $I$ nonempty and leave one role $i\in I$ unexposed, sampling all other roles first. Write $n_i$ for its nominal size. For each available field value $z$ of this role, let $w_z$ count completions on the exposed lists at that value. Then $\sum_z w_z\ll V_I/n_i$ by uniqueness. Simultaneously, the preceding bounds with $z$ prescribed give $w_z\le B$, where $B=O_\epsilon(1)$ when $V_I/p\le p^{\epsilon/2}$, and otherwise $B=O((\log p)^4(1+V_I/(n_i p)))$. The unexposed list samples without replacement from at least $p-O(\sqrt p)$ points. The $r$-th moment of the sum of sampled weights is at most
$$
                             (C V_I/p + rB)^r.
$$
Indeed on expanding, an already exposed index of this list costs at most $rB$ at each step. Summing over a new index and its conditional uniform value costs $O(V_I/p)$. For $r=\lceil\log p\rceil$ the root of the bound is $O_\epsilon(\log p+V_I/p)$ in both cases, using $n_i\ge p^\epsilon$ in the second. Markov and a union bound prove (2). The case $I=\varnothing$ is immediate.

### A bounded signed matrix

Introduce two candidate slots for each selected site, assign all candidates by one uniform injection, then independently select one of each pair by a fair sign. Call its companion the unused candidate. The selected sets have the required joint law. Before drawing the signs, reserve disjoint groups of pairs for the five roles. In the three-set case split the pairs of $A$ between $a,c$ and those of $B$ between $b,d$, and use all pairs of $S$ for $e$. In the one-set case split the pairs into five nearly equal groups. These restrictions retain an absolute positive fraction $\gamma$ of the possible ordered selected tuples for all sufficiently large $N$.

On a candidate slot give weight $+1$ if selected and $-1$ otherwise. Let $T(u,v)$ sum products of the five weights over candidate tuples in the reserved roles giving $(u,v)$. By the first count,
$$
             \|T\|_\infty\le C_\epsilon,\qquad \|P\|_F\ll_\epsilon W^{-1/2},
$$
where the first norm is entrywise. Moreover
$$
                             \langle P,T\rangle\ge\gamma-o(1).          \tag{3}
$$
Indeed the restricted selected tuples themselves contribute at least $\gamma$, and all other selected-only contributions are nonnegative. Conditional on the sign choices and the values of a single original selected tuple, a matching tuple using any unused candidate has at least one fresh slot relative to this original tuple. The first counting argument with the original tuple as the old slots bounds the expected number of such matches by $O_\epsilon(p^{-\min(\epsilon,1/2)})$. Here only the five original values have been exposed, so other selected slots can also count as fresh. Average over the selected tuples and apply Markov. No sign independence after conditioning on the matrix $P$ is needed.

### Operator norm by grouping the indices

We claim
$$
                  \|T\|_{\rm op}\ll (\log p)^{7/2}
                                \left(N+\sqrt{W/p}\right).              \tag{4}
$$
First consider the zero-one tensor indexed by $u,v$ and the five individual candidate slots, with entry one exactly at the appropriate normalized pair. For each partition $L,R$ of the roles regard it as a matrix with rows $(u,\text{slots in }L)$ and columns $(v,\text{slots in }R)$. Its maximum row sum is at most
$$
                    C\log p\big(N^{\mathbf1_{d\in R}}+V_R/p\big).
$$
Indeed $u$ fixes the cross-ratio on the roles other than $d$, so (2) applies, and $v$ is then determined by the full tuple. The column bound is $C\log p(N^{\mathbf1_{c\in L}}+V_L/p)$. The product of the parenthesized quantities is $O(N^2+W/p)$ since $N^{\mathbf1_{d\in R}}\le V_R$ and $N^{\mathbf1_{c\in L}}\le V_L$. By the row and column sum bound, every such matrix has norm at most $O(\log p(N+\sqrt{W/p}))$.

Next replace the slot index in every role by the pair index, taking the difference of the two candidate slices. Each resulting matrix has norm at most $2^{5/2}$ times the earlier bound since taking differences on one side has norm $\sqrt2$. Contracting the five pair indices against independent sign vectors produces exactly $T$. The following elementary estimate costs $O(\sqrt{\log p})$ per contraction.

For real rectangular matrices $B_i$ of size $d_1$ by $d_2$ and independent fair signs $\varepsilon_i$, set
$$
 V=\max\left(\left\|\sum_i B_i B_i^\top\right\|,
             \left\|\sum_i B_i^\top B_i\right\|\right).
$$
For every integer $r\ge1$,
$$
       \mathbb E\left\|\sum_i\varepsilon_i B_i\right\|^{2r}
                        \le (d_1+d_2)(C r)^r V^r .                      \tag{5}
$$
To prove this, replace the signs by standard Gaussians at a cost $(\mathbb E|g|)^{-2r}$ by Jensen conditional on their signs. Use self-adjoint dilations $D_i$ with off-diagonal blocks $B_i,B_i^\top$ and zero diagonal. For $Z=\sum_i g_iD_i$, Gaussian integration by parts gives
$$
 \mathbb E\operatorname{tr} Z^{2r}
   =\sum_{j=0}^{2r-2}\mathbb E\sum_i
              \operatorname{tr}(D_i Z^j D_i Z^{2r-2-j}).
$$
In a basis diagonalizing $Z$, bound each product of powers of two eigenvalues in absolute value by their weighted arithmetic mean at exponent $2r-2$. Symmetry of $D_i$ bounds each inner sum by $\operatorname{tr}((\sum_iD_i^2)Z^{2r-2})\le V\operatorname{tr} Z^{2r-2}$. For $r=1$ the same bound is immediate. Iterate and use the trace to dominate the operator moment. This proves (5).

Condition successively on the other four, then three, then fewer sign vectors. In (5) the two choices in $V$ are the squared norms of stacking the uncontracted index on the column or row side. Bound the maximum of the two powers by the sum, and iterate. All dimensions are polynomial in $p$, and there are only $2^5$ final matrices. With $r=\lceil\log p\rceil$, taking the $2r$-th root costs a bounded factor from all dimension factors. Markov's inequality proves (4).


### Rank consequences

Normalize the test by a constant depending only on $\epsilon$ to have entries bounded by one. By (3) the pairing is bounded below by a positive constant. If $P$ has real rank $k$, then
$$
                1\ll_\epsilon \|T\|_{\rm op}\sqrt k\,\|P\|_F.
$$
This proves the rank bound with logarithm exponent seven. If $P$ is within total variation $\eta$ of a mixture of $k$ product laws, [dyadic block trimming](paley-signed-ratio-transfer.md#stability-for-approximations-in-total-variation) yields
$$
          1\ll_\epsilon \eta+p^{-3}+\|T\|_{\rm op}\sqrt k\log p\,\|P\|_F .
$$
Choosing $\eta$ small proves (1). Although the witness uses auxiliary randomness, existence of a witness is a property of the selected sets, hence the probability assertion descends to the uniform law on those sets.

Finally, the expected normalized fourth trace of the Paley rectangle is at most $2/N$. Repeated row or column indices cost at most $2/N$. The remaining four-cycle sign is $\chi(1-r)$ for a uniform ratio $r\in\mathbb F_p^\times\setminus\{1\}$ by projective symmetry, so has mean $-1/(p-2)$. The fourth power of the normalized operator norm is at most this nonnegative trace. Markov proves the assertion of small discrepancy.

## Full-field auxiliary scaling

For $N\le p^{1/4-\epsilon}$ with $N\ge p^\epsilon$, the near-maximal rank conclusion extends to the whole projective line as auxiliary set. Start with a chart taking $a,b$ to $\infty,0$ and choose a uniform nonzero scaling. The pair law is $P(u,v)=t(v/u)/((p-1)W_4)$ on nonzero labels, where $t(r)$ counts ordered distinct $a,c\in A$, $b,d\in B$ of ratio $r$ and $W_4=(N)_2^2$. Excluding scalings with $u=1$ or $v=1$ gives the distinct fifth-site law, within $2/(p-1)$ in total variation. Its Frobenius norm is at most $(p-1)/(p-3)$ times the displayed law's norm.

The first counting argument with four sites, one forced value and $N^4/p\le p^{-4\epsilon}$ shows $\max_r t(r)=O_\epsilon(1)$ with high probability. Thus $\|P\|_F\ll_\epsilon 1/(N^2\sqrt p)$. For each nonprincipal multiplicative character $\psi$,
$$
                   \left|\sum_r t(r)\psi(r)\right|\ll N^2(\log p)^4
$$
simultaneously with high probability. Indeed sample all $2N$ labels independently with replacement, conditioning on distinctness at the end, an event of probability $1-o(1)$. In each summand use the kernel $\psi(r)+1/(p-2)$ on distinct sites and zero otherwise. Given any three of the four site values its conditional mean over the fourth is zero by the uniform cross-ratio law. In its $2s$-th absolute moment any term with a singleton slot therefore vanishes, since all four slots in a summand are distinct indices. Thus at most $4s$ different slots occur among $8s$ positions. Their choices and equality patterns cost at most $(C s)^{8s}N^{4s}$, including the bounded summands. Take $s=\lceil\log p\rceil$ and use Markov and a union bound. The centering costs $O(N^4/p)$.

Consequently the test matrix $T(u,v)=t(v/u)-W_4/(p-1)$ has operator norm $O(N^2(\log p)^4)$ by multiplicative Fourier diagonalization. Its entries are bounded by $O_\epsilon(1)$ and its pairing with either joint law is at least $1-W_4/(p-1)$ by integrality. The same rank argument yields real rank $\gg_\epsilon p/(\log p)^8$ and, even with fixed sufficiently small total variation error, mixture size $\gg_\epsilon p/(\log p)^{10}$.

## Finite checks

The [independent check](../../../scripts/probes/probe_paley_ratio_rank_obstruction.py)
compares the paired differences to the signed count, checks all 32 matrix
arrangements and verifies the normalization including infinity. The calculations
at primes 257, 2053 and 8191 test identities used in the proof. They give
no uniform control on the limiting probabilities.
