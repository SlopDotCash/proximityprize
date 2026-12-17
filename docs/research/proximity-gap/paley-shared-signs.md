# Shared-row signs rule out independently chosen plants

Work in the split exponent model of [the short-stride obstruction](paley-stride-obstruction.md), writing $m=p-1$ and $G=(\mathbb Z/m)^\times$ for the generator indices. Suppose $M,N\ge m^\beta$, $MN\le m^{1/4}$, and take the independently sampled $M$-sets $B_g$ from that construction, including its local conditioning. Then with probability tending to one, **no single shared-sign realization satisfying the short Gram budget can give large norm on even a subpower fraction of the planted rectangles**. This holds for arbitrary vertex weights. It rules out the independent planting method even after modifying all previously unforced entries.

Here are precise parameters. Put $H=\lfloor m^{\beta/2}\rfloor$ and fix $r=\lceil5/\beta\rceil$. Let $W$ have the prescribed zeros on the axes, positive nonzero diagonal and sign values elsewhere. Impose the genuine shared-row identity
$$
 W(x,y)W(y,w)=W(x,w) \qquad (x,y,w\ne0).
$$
For any one nonzero reference $v$, taking $f(x)=W(x,v)$ gives $f(0)=0$ and
$W(x,y)=f(x)f(y)$, including zero labels. Hence $F_{x,y}(z)=f(x-z)f(y-z)$. For the actual affine Paley kernel at a fixed primitive root $a$, this representation holds with $f(x)=\chi(a^x-1)$ because the column factor $\chi(a^z)$ squares out. In particular a single word determines all generator rectangles at once.

For $L\ge1$ write
$$
 K_{g,L}(x,y)=L^{-1}\sum_{j=0}^{L-1} f(x-jg)f(y-jg),\qquad
 T_g(B)=|B|^{-2}\sum_{x,y\in B}K_{g,N}(x,y)^2.
$$
The normalized operator norm of the $B$ by $N$ sign matrix is at most $T_g(B)^{1/4}$ by the fourth trace. Assume only the first short Gram budget,
$$
 \sum_{g\in G}\sum_{x\ne y}|K_{g,H}(x,y)|^{2r}\le C_r m^{3/2}H.      \tag{1}
$$
Then for the simultaneous random choice of row sets, uniformly for **every** word obeying (1), the normalized operator norm on $B_g$ is $O_r(m^{-\beta/32})$ outside a fraction
$$
 O_r(m^{-\beta/4+o(1)})
$$
of generators. The signed net four-cycle is likewise small, by the fourth trace with the repeated-label terms removed. The randomness here is in the independent plants, not in the word.

## The bulk trace

Let $U=\mathbb Z/m$. Apart from at most $C_r m^{1/2}H$ generators, the off-diagonal $2r$th moment of $K_{g,H}$ divided by $m^2$ is at most $m^{-1}$, by (1). Include the diagonal at cost $1/m$. For each such generator, averaging all length-$H$ translates with starting indices $0\le s<N$ perturbs $K_{g,N}$ by at most $2H/N$. Indeed the inner offset just shifts the length-$N$ interval. Simultaneously translating $x,y$ by $-sg$ permutes $U^2$. Jensen and power means therefore give
$$
 T_g(U) \le 2(2/m)^{1/r}+8(H/N)^2.                                \tag{2}
$$
Since $\beta\le1/8$ the exceptional fraction in this step is $O_r(m^{-1/2+\beta/2+o(1)})$, smaller than the displayed allowance. As $r\le6/\beta$, the right side of (2) is $O_r(m^{-\beta/6})$.

## Uniformity over sign words

For a fixed word and generator, replace the row set first by an ordered independent sample of $M$ labels from $U$, allowing repetitions and computing $T_g$ on the labeled rows. Its expectation is at most $T_g(U)+1/M$, since distinct sample indices are independent. Changing one label affects at most $2M$ summands in $[0,1]$, hence changes $T_g$ by at most $2/M$. Exposing successive labels, the differences of the conditional expectations therefore have conditional ranges of length at most $2/M$. The bounded-differences inequality gives
$$
 \Pr[T_g(B_g)>T_g(U)+1/M+t]\le 2\exp(-Mt^2/2).                    \tag{3}
$$
The factor two includes conditioning on distinct labels and all local restrictions in the independent plant construction. Their joint probability is $1-o(1)$ uniformly in $g$. Conditioning separately at each generator preserves independence.

Take $t=m^{-\beta/8}$ and $q=\lceil m^{1-\beta/4}\rceil$. For any fixed word, violations on $q$ specified generators have probability at most the right side of (3) to the power $q$. There are at most $2^m$ possible words and $2^m$ possible subsets of generators. The probability of any such event is at most
$$
 4^m\,2^q\exp(-qMt^2/2)\le\exp(-c m^{1+\beta/2})
$$
for large $m$. Thus simultaneously for all words fewer than $q$ generators violate the trace comparison. For those remaining after (2) and (3), $T_g(B_g)\ll_r m^{-\beta/6}+1/M+t\ll_r m^{-\beta/8}$. Taking fourth roots and using $|G|=m^{1-o(1)}$ proves the statement.

## Where the obstruction remains

The earlier independent-plant construction satisfies its moment bounds with high probability over the same row choices. The auxiliary choice of random signs on unforced pairs can be made afterward. Consequently one can take the very same row table for the two assertions. Without the shared-row identity all selected rows agree on all short arcs. With it, no single choice of the word permits even one subpower fraction of generators with subpower operator bias on that table.

The quantitative distinction is a count of independent parameters. The word costs at most $m$ bits, while the independent deviations on $q$ rows of the table cost order $qMt^2$ in the exponent, strictly larger. At the pair-kernel level there can instead be order $m^2$ independent bits. In the actual Paley problem the adverse row sets may be selected jointly after the entire word is known. A single highly atypical row table could encode that selection. This argument bounds the measure of such tables, not their existence, so it does not prove the adaptive single-generator conjecture.

## Adaptive starts and menus

The same bound permits choosing any starting point of the arc after all data are known. A common shift of all columns just shifts the row labels in the opposite direction, preserving the all-row trace. Before the union bound use (3) separately for each shifted test. The local conditioning event is still imposed on the original sample. Thus the cost on $q$ specified generators increases by $m^q$, which is absorbed by $\exp(-qMt^2/2)$. The same conclusion holds if each row set is selected after inspection from at most $\exp(Mt^2/8)$ pre-sampled alternatives per generator, drawn with the stated law independently across different generators. Multiply the failure bound by another $\exp(qMt^2/8)$. For starts giving overlap with selected rows use the fourth trace directly, since any repeated-label term has absolute value at most one. The exact net formula subtracting one for every repeat is only for disjoint sets.

Run `python3 -B scripts/probes/probe_paley_shared_signs.py` for 2,640 exhaustive sign-word and generator pairs over cyclic groups of orders 4, 6, 8 and 10. These checks cover the factorization, the shift smoothing, the two-row sample mean, and the bounded-difference step. They do not check the probabilistic asymptotics.
