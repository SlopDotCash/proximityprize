# Extremality of the Paley colors under polynomial twists

Use the [paired-product pencil](paley-pencil-variance.md) on disjoint sets $A,B$ of equal size $2≤N≤√p$ in an odd prime field. Choose $a,b$ uniformly distinct in $A$, independently $c,d$ uniformly distinct in $B$, all ordered. The line $ℓ$ joins $P_{ab}=(a+b,ab)$ to $P_{cd}=(c+d,cd)$. For $R=(s,t)$ write $L_a(R)=a^2-as+t$ and let $χ$ denote the quadratic character, zero at zero.

For real functions $h_a$ on the plane put
$$
 T(h)=E_{a,b,c,d}\left(E_{R∈ℓ}h_a(R)h_b(R)-E_{R∈𝔽_p^2}h_a(R)h_b(R)\right).
$$
The subtraction centers the incidence graph and removes tests independent of the center. Define
$$
 K_{ab}=\big(E_{c∈B}χ((c-a)(c-b))\big)^2,\qquad
 \mathcal B=N^{-2}∑_{a,b∈A}K_{ab}.
$$
This is the full box mean, at least the fourth power of the absolute rectangle bias by two applications of Cauchy. For $v_a=χ(L_a)$ one has $T(v)=\mathcal B+O(1/N)$. Indeed the plane mean vanishes for $a≠b$ by independence of the two linear forms, and the line mean is $(1-1/p)χ(L_a(P_{cd})L_b(P_{cd}))$ by parametrizing from $P_{ab}$. Restoring the repeated draws costs $O(1/N)$.

## Statement

Allow arbitrary finite expansions depending on the whole instance
$$
 h_a=∑_i c_{ai}χ(U_{ai}),\qquad ∑_i |c_{ai}|≤H\quad\text{for each }a,
$$
with real coefficients and nonzero polynomials in two variables over $𝔽_p$ of total degree at most $1≤D≤N$. Normalize irreducibles by leading coefficient in a fixed monomial order. Write each polynomial as $u V^2 S$, with $u$ a nonzero scalar and $S$ the product of distinct normalized irreducibles. Use the order with $t$ leading in every $L_a$. Define the real vector $α_a$, indexed by squarefree monic products $G$, by
$$
 α_a(G)=∑_{i:S_{ai}=L_a G} c_{ai}χ(u_{ai}).
$$
In particular an expansion term contributes only if the multiplicity of $L_a$ is odd. Then
$$
 T(h)=N^{-2}∑_{a,b} K_{ab}⟨α_a,α_b⟩+O(DH^2/N).                 \tag{1}
$$
For $E_R h_a^2≤1$ at each vertex,
$$
 -O(DH^2/N)≤T(h)≤\mathcal B+O(DH^2/N),                        \tag{2}
$$
and more precisely
$$
 \mathcal B-T(h)=N^{-2}∑_{a,b}K_{ab}
 \left(1-\|α_a\|^2+\tfrac12\|α_a-α_b\|^2\right)+O(DH^2/N).   \tag{3}
$$
The possible negative part of $1-\|α_a\|^2$ is $O(DH^2/√p)$. Thus high scores require alignment on pairs weighted by actual squared correlations. If no single residual index occurs at more than $m$ vertices, (1) gives $|T(h)|≤H^2m/N+O(DH^2/N)$ by summing absolute values.

[The Lean energy proof](../../../ArkLib/Research/ProximityGap/Frontier/PaleyTwistEnergy.lean) verifies the sum of squares, the pointwise deficit and the comparison for unit coefficient vectors. The character expansion and the exceptional line count below are written arguments.

## Proof

First take one nonzero polynomial $U_a$ per vertex with coefficients bounded by one. Work over the algebraic closure for geometric factors. Squarefree products over the prime field remain squarefree there by separability of finite fields, and distinct normalized irreducibles have disjoint sets of geometric factors.

Discard ordered pairs for which any geometric factor of $U_a$ other than $L_a$ vanishes at $P_{ab}$, or the symmetric condition holds for $U_b$. For fixed $a$ the product after deleting all copies of $L_a$ restricts nontrivially to its line, of degree at most $D$. The points $P_{ab}$ on it are distinct as $b$ varies. Thus the cost is $O(D/N)$, also covering the exceptional possibility that $L_b$ divides $U_a$.

For a remaining pair put $P=P_{ab}$. If the residual products obtained by deleting the own line from each $S$ differ, some odd geometric factor $J$ of $U_aU_b$ satisfies $J(P)≠0$. All but $O(D^2)$ lines through $P$ retain an odd root on restriction. Indeed exclude directions killing the top homogeneous part of $J$, lines meeting an intersection with any other distinct factor, and lines through the intersection of $J=0$ with
$$
 (s-P_1)J_s+(t-P_2)J_t=0 .
$$
This derivative is nonzero since $0<\deg J<p$, and cannot be divisible by $J$ by degree and evaluation at $P$. Bézout gives the asserted count, since every intersection point differs from $P$. Each remaining restriction of $J$ has a simple root away from the other factors. The [univariate Weil estimate, Theorem A.1](https://link.springer.com/article/10.1007/s40879-021-00521-5) applied after removing even powers and correcting for zeros bounds the absolute line mean by $O(D/√p)$.

The exceptional directions have total draw probability $O(D/N)$ by the [paired-products deletion estimate (3)](paley-paired-products.md), since there are $O(N^2 D^2)$ forbidden anchor-pair and line triples. Conditioning also on $c≠d$ costs at most a factor two. For the plane mean average over the $p+1$ lines through $P$, with error $O(1/p)$ for overcounting $P$. The exceptional fraction $O(D^2/p)$ is $O(D/√p)$. Thus these unequal residuals contribute only the error in (1).

When residuals agree, the product character away from zeros is the constant $χ(u_au_b)$ times $χ(L_a)^{e_a}χ(L_b)^{e_b}$, where the exponents are the own parities. No sampled line is contained in the zero locus of either polynomial. Every factor through $P$ is one of the own lines, and $P_{cd}$ lies on neither. Ignoring zeros costs $O(D/p)$ on each line and on the plane. With both parities zero the constant cancels. With exactly one odd parity a nonconstant linear character has mean zero on the plane and on the line. With both odd parities the earlier computation for $v$ applies. Averaging over $c,d$ and restoring diagonals gives (1) for one term per vertex, with error uniform in the coefficients.

For general expansions choose terms independently per vertex with probabilities $|c_{ai}|/H$, use coefficient $\operatorname{sgn}(c_{ai})$, and fill missing probability with a zero coefficient. The case $H=0$ is immediate. Multiply the one-term formula by $H^2$ and average. Distinct vertices factor by independence, and the diagonal replacement costs $O(H^2/N)$ since each sampled vector has norm at most one.

For a fixed vertex, grouping all terms by $S$ gives
$$
 E_R h_a^2=∑_S\left(∑_{i:S_{ai}=S} c_{ai}χ(u_{ai})\right)^2 + O(DH^2/√p).
$$
For unequal products use the same radial derivative argument about any point off a chosen odd factor, which exists since its degree is less than $p$. Equal products cost only the fraction of zeros. Hence $\|α_a\|^2≤1+O(DH^2/√p)$ under the stated normalization. Finally $K$ is entrywise nonnegative and positive semidefinite as the Gram matrix of the tensors $[χ(c-a)χ(d-a)/N]_{c,d∈B}$. Equation (1) now gives (2), and polarization gives (3).

## Arbitrary functions of almost half a field element of sign bits

Suppose at each vertex $h_a$ is an arbitrary function into $[-1,1]$ of at most $k≥1$ polynomial character values, with input degrees at most $D_0≥1$, $D=kD_0≤N$. Remove identically zero inputs by fixing the corresponding argument. Take the Walsh expansion of the function on the nonzero sign cube and formally substitute the polynomial characters, multiplying the corresponding polynomials in each monomial. Define $α_a$ from this expansion as before. Equations (1)–(3) then hold for the **actual** functions with the improved error
$$
 O\left(\frac{kD_0}{N}+\frac{2^k kD_0}{√p}\right),\qquad \|α_a\|≤1.   \tag{4}
$$
The $H^2$ loss is absent from the exceptional-line term.

Indeed, discard the bad anchor pairs in the proof using the product of *all* input polynomials at each vertex. Next make a common exceptional list for all geometric factors other than the own lines, taking their individual derivative intersections, leading directions and pairwise intersections with all other distinct factors. The total still costs $O(D^2)$ directions per pair by summing products of degrees, hence $O(D/N)$ draw probability. The selected endpoint product is bounded by one, so on bad draws simply compare its centered score with the predicted $⟨α_a,α_b⟩χ(L_a(P_{cd})L_b(P_{cd}))$. On good draws, the input zeros cost $O(D/p)$ since the Walsh extension on $[-1,1]^k$ is bounded by one by multilinear interpolation. For each pair of Walsh terms the line and plane estimates in the proof apply simultaneously, with error $O(D/√p)$ relative to the predicted term. Each Walsh coefficient vector has norm at most one by Parseval and absolute sum at most $2^{k/2}$ by Cauchy. This proves the error in (4) upon restoring the diagonals.

For the norm assertion substitute an independent formal sign for each normalized prime-field irreducible factor, retaining the scalar character of each input polynomial and the parity of each factor. This still gives a function bounded by one on the formal sign cube. The coefficients after grouping by $S$ are precisely its Walsh coefficients, and $α_a$ retains a subset of them. This proves the claimed norm even on the discarded draws.

In particular at polynomial $N$ and $D_0=p^{o(1)}$ this gives power-saving error for $k≤(1/2-ε)\log_2 p$ with any fixed $0<ε<1/2$. If none of the input polynomials at $a$ contains $L_a$, then $α_a=0$. Thus a test avoiding the own factor everywhere has power-saving centered signed score throughout that range. Even allowing the own factors, the original colors attain the upper bound to the accuracy in (4). This obstruction to polynomial twists provides neither an upper bound on $\mathcal B$ itself nor a bound with absolute values inside the center average.
