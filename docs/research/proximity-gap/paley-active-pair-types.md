# Many inequivalent projective representations must contribute to a biased rectangle

The [ordered-pair comparison](paley-pair-representations.md) spreads a correlation on common support. Here the vectors have **disjoint** supports, and the measured operator is the actual Paley four-cycle matrix. The diagonal contributes nothing.

Take disjoint finite sets $A,B$ of sizes $m,n\ge2$ with $2mn\le p$, where $p$ is an odd prime. Let $D$ be the normalized operator norm of their quadratic character rectangle. Suppose
$$
              D\ge\delta,\qquad \delta^4\ge2(1/m+1/n).
$$
This includes any fixed polynomial sizes and subpower bias for all sufficiently large primes in the specified range. Every such rectangle needs
$$
                   \boxed{\ \gg\delta^8 mn\ }
$$
**inequivalent irreducible types** contributing positively to the four-cycle test. Each counted contribution is at least $\delta^4mn/(16p)$ with the normalization below, and each corresponding eigenvalue has magnitude at least $\delta^4mn/16$. Removing any $o(\delta^8mn)$ types costs $o(\delta^4mn)$ in the signed test, even when the types are selected after seeing both sets. For balanced $N=p^{\beta+o(1)}$ with any $0<\beta<1/2$, subpower bias therefore requires at least $p^{2\beta-o(1)}$ contributing types.

The proof is written. The [orbit probe](../../../scripts/probes/probe_paley_active_pair_types.py) verifies the spectral identity by an equivalent orbit count on small fields. The lower bound counts necessary summands. It does not rule out coherent addition across them.

## An exact identity for the coefficients

Let $G=\mathrm{PGL}_2(\mathbb F_p)$ act on unordered distinct pairs $E$ from the projective line. Its commutant consists of symmetric matrices: any two pairs can be exchanged by a projectivity. For intersecting pairs fix their common point and exchange their two other points. For disjoint pairs use the double transposition preserving cross-ratio. Since products in the commutant are again symmetric, the algebra is commutative. Thus the permutation representation is multiplicity-free. Write $P_j$ for its real orthogonal irreducible projections, of ranks $d_j\le p+1$ by the [dimension argument](paley-pair-representations.md#counting-irreducible-summands-without-a-character-table). In fact the projections from the complex decomposition are real since they are both Hermitian and symmetric. There are $(p+3)/2$ of them: the orbits of two unordered pairs are the diagonal, the intersecting type, and cross-ratios $\lambda\in\mathbb F_p\setminus\{0,1\}$ modulo inversion.

Let $v_A,v_B$ be unit indicators of the unordered pairs inside $A,B$ respectively. Put
$$
         t_j=v_A^* P_j v_B,\qquad L=(m)_2(n)_2.
$$
For ordered distinct $a,a'\in A$ and $b,b'\in B$ use the ratio
$$
              \lambda=\frac{(a-b)(a'-b')}{(a-b')(a'-b)}.
$$
Let $R_\lambda$ count these quadruples and $E_4=\sum_\lambda R_\lambda^2$. We have
$$
                  \sum_j \frac{t_j^2}{d_j}=\frac{E_4}{|G| L}.          \tag{1}
$$
Indeed the average of all simultaneous translates of $v_Av_B^*$ lies in the commutant and has trace $t_j$ on the $j$th projection. Its squared Frobenius norm is the left side. For a cross-ratio class of $h\in\{1,2\}$ distinct values under inversion, the orbit of two unordered pairs has size $h|G|/4$ by sharp triple transitivity. The support hits it $hR_\lambda/4$ times since the two inverse populations agree. Each original nonzero entry is $2/\sqrt L$. Taking the squared norm of the orbit averages proves (1), including the exceptional ratio $-1$.

The [crossed-grid argument](paley-pair-representations.md#counting-orbits-of-two-pairs) gives $E_4\ll(mn)^3$. Specifically, swapping the two row sites with the two column sites of the second quadruple is a double transposition preserving this ratio. Thus every coincidence gives a projectivity with four distinct hits in $(A\times B)\cup(B\times A)$, with the input order prescribed. This is the same rich-projectivity sum irrespective of the chosen cross-ratio convention.

## Positive spectral contributions

Let $K_{\{a,a'\},\{b,b'\}}$ be the product of the four determinant signs joining the pairs, with arbitrary fixed lifts and zero on intersecting pairs. It is projectively invariant, so $K=\sum_j\lambda_j P_j$ with real eigenvalues; here $\lambda_j$ denotes an eigenvalue, not a cross-ratio. The [complementary quadratic identity](paley-pair-energy.md#the-two-families) gives $|\lambda_j|\le p$. Write $C_j=\lambda_j t_j$. Then
$$
 \begin{aligned}
 S:=\sum_j C_j
  &=\frac{\sum_\lambda R_\lambda\chi(\lambda)}{2\sqrt L}
    =\frac{m^2 n^2 T-mn(m+n-1)}{2\sqrt L},\\
 \sum_j C_j^2 &\le \frac{p}{p-1}\frac{E_4}{L}\ll mn,                 \tag{2}
 \end{aligned}
$$
where $T$ is the fourth trace normalized by $m^2n^2$. The first line counts the four orientations and removes exactly the equal-row and equal-column terms of the full trace. The second uses (1), $d_j\le p+1$ and $|G|=p(p-1)(p+1)$. Hence the absolute contribution from any $k$ types is $O(\sqrt{kmn})$.

Since $T\ge D^4$, we have $S\ge\delta^4 mn/4$. Also $\sum_j|t_j|\le1$ by Cauchy on the two orthogonal decompositions. Discard the types with $|\lambda_j|<S/4$, at cost at most $S/4$. Next discard the remaining terms with $C_j<S/(4p)$, losing at most another $S/4$ since there are at most $p$ types. The retained set $J$ therefore satisfies
$$
        |J|\ge\frac{(p-1)L S^2}{4p E_4},\qquad
        \sum_{j\in J}\lambda_j^2\ge\frac{p(p-1)L S^2}{4E_4}.
$$
These follow by Cauchy using (2) and (1) respectively. The first proves the assertion. The second imposes a total squared eigenvalue requirement of order at least $\delta^8 p^2 mn$ on the retained types. For very small sets the ambient representation has far more than $mn$ types. The gap between necessary participation and a signed upper bound remains open.

## Formal scope

[PaleyActiveTypes](../../../ArkLib/Research/ProximityGap/Frontier/PaleyActiveTypes.lean)
proves the selection of positive contributions and the lower bound on
their number. Use threshold $\eta=S/(4p)$ and supply the energy estimate
with $D_{\rm energy}=(p-1)L$ and $E=pE_4$. The conclusion is
$(p-1)LS^2\le 4|J|pE_4$. The group decomposition, orbit count
and incidence estimates are written inputs.
