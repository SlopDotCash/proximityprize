# A relative singular gap on an actual subrectangle

Start from the [spectral inverse theorem](paley-spectral-core.md). Let
$K$ be any $m$ by $n$ real matrix with entries bounded by one in absolute
value and absolute mean $\delta>0$. Fix odd $N\ge3$ and put
$M=m\delta^{N+1}$, $L=n\delta^{N+1}$. Assume $M,L\ge8$.
There exist actual row and column subsets $U,V$ with
$$
 ||U|-M|\le\sqrt{2M},\qquad ||V|-L|\le\sqrt{2L}.
$$
Write $s_i$ for singular values of $K_{U,V}/\sqrt{|U||V|}$ in decreasing
order, padded with zeros. With $E=2\sqrt{2/M}+2\sqrt{2/L}$ one has
$$
 s_1^2\ge\delta^2-E,\qquad
 s_2^2\le s_1^2/N^2+(1+N^{-2})E.
$$
The variational and finite rounding estimates have Lean proofs.
The operator argument assembling them below is written mathematics.

For arbitrary Paley sets of sizes at least $p^\beta$ and absolute
bias $p^{-o(1)}$, take odd $N$ tending to infinity sufficiently slowly
that $(N+1)\log(1/\delta)=o(\log p)$. Then the selected rectangle has
sizes $m p^{-o(1)}$ and $n p^{-o(1)}$, normalized leading singular value
at least $(1-o(1))\delta$, and second singular value $o(s_1)$.
This is a statement about singular values. The signs of the maximizing
weights need not be constant on the selected rectangle.

## The sampling probabilities

Use the real vectors $x,y$ and value $D$ from the inverse theorem.
Set $a_i=|x_i|^{N-1}$, $b_j=|y_j|^{N-1}$, $A=\sum a_i$, $B=\sum b_j$.
Hölder gives $A\le m^{2/(N+1)}$ and $B\le n^{2/(N+1)}$. Also
$1=\sum_i a_i x_i^2\le A\max_i|x_i|^2$. Consequently
$$
 r_i=a_i/A\le\max_k|x_k|^{N+1}\le1/M,\qquad
 c_j=b_j/B\le1/L.
$$
The kernel $T=\operatorname{diag}(\sqrt r)K\operatorname{diag}(\sqrt c)$
has top singular value $D/\sqrt{AB}\ge\delta$ and second singular value
at most $1/N$ times the first. This follows by removing row and column
signs from the normalized signed joint matrix in the inverse theorem
and dividing by $\sqrt{AB}$. Coordinates of zero probability give zero
rows or columns. A global sign change leaves all singular values intact.

## Deterministic rounding

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCovarianceRounding.lean)
proves the following for any inclusion probabilities $q_i$ and any
probability vector $c$ on the columns. Some subset $U$ satisfies
$$
 (|U|-\textstyle\sum_i q_i)^2+
 \sum_{j,k}c_jc_k\left(\sum_{i\in U}K_{ij}K_{ik}-
                          \sum_i q_iK_{ij}K_{ik}\right)^2\le2\sum_i q_i.
$$
The proof rounds one coordinate at a time. The two possible decisions
have a weighted mean squared cost increment at most $2q_i(1-q_i)$,
so the cheaper decision always meets that bound.

Apply this with $q_i=M r_i$. The second term is the squared Frobenius norm
of the difference between the column Gram matrix formed with the selected
rows and weights $c$, and $M T^\top T$. After dividing the selected Gram
matrix by $M$, the operator error is at most $\sqrt{2/M}$. Changing the
divisor to $|U|$ costs at most another $\sqrt{2/M}$ since the Gram matrix
divided by $|U|$ has trace at most one. Thus every ordered squared singular
value changes by at most $2\sqrt{2/M}$ by the min-max principle.

Apply the transposed estimate to the selected rows, now with the uniform
probability vector on $U$ and inclusion probabilities $L c_j$. The two
errors add. The resulting matrix uses uniform probabilities on $U,V$,
giving the stated inequalities.
