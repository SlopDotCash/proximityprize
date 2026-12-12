# How widely a positive cubic score must be distributed

Let $U⊆\mathbb F_p$, $4≤n=|U|≤\sqrt p$, with $p$ an odd prime. Take the ordered distinct-triple score $Z$ and $D(U)$ from [the one-set reduction](paley-one-set.md). The arithmetic input below is [Lewko, Theorem 1](https://arxiv.org/pdf/2609.27023#page=2), a point-line incidence bound. This is a written argument. Lean proves [the affine collision identity](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRatioAffine.lean) in `energy_eq_affine` and [the conditional dispersion bound](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRatioDispersion.lean) in `many_good`. The incidence estimate remains a separate input.

See also [independent affine interpolation](paley-affine-mixing.md), [limits of exact rational sign transport](paley-four-target-rigidity.md), and [finite identity checks](../../../scripts/probes/probe_paley_ratio_dispersion.py).

## Uniform dispersion on triple ratios

Partition the ordered distinct triples by $λ=(x-y)/(x-z)$ and write $r_λ$ for the population in a class, $d_λ$ for the sum of $Z$ in that class. Then
$$
                ∑_λ r_λ^2 ≤ C_n n^4,\qquad C_n=192(3+\log n).          \tag{1}
$$
In particular for **every** set $H$ of labels, even chosen after the cubic sums,
$$
       ∑_{λ∉H}d_λ≥D(U)-n²\sqrt{C_n|H|}.
$$
This uses just the upper bound $Z≤1$, so negative values as low as $-3$ cause no loss in the one-sided test. If $D(U)≥δ(n)_3$ with $δ>0$, deleting any $|H|≤δ²(n)_3²/(4C_n n^4)$ leaves at least half this lower bound. Moreover
$$
        |\{λ:d_λ>δr_λ/2\}|≥δ²(n)_3²/(4 C_n n^4).                       \tag{2}
$$
Indeed $∑_λ(d_λ-δr_λ/2)≥δ(n)_3/2$. On the classes where the summand is positive, it is at most $r_λ$. Apply Cauchy. The same estimate holds for triples in any subset of the ordered distinct triples, with its population in place of $(n)_3$. Because the score uses genuine cubic residues, this describes the actual positive bit on a prescribed one-set witness.

To prove (1), pairs of triples of the same ratio correspond bijectively to ordered triples of points on a line $y=ax+b$, $a≠0$, in $U×U$. Indeed the unique affine map matching the first and third coordinates matches the second exactly when the ratios agree. Thus $∑ r_λ²=∑_L(k_L)_3$, with $k_L$ the occupancy of this line. If $M_j$ lines have $k_L≥j≥3$, apply Lewko in the prime field with $m=n²≤p$ to obtain
$$
    (j-2)M_j≤3(m M_j)^{2/3}+m .
$$
For $M_j≥\sqrt m$, absorb $m$ to get $M_j≤64 m²/(j-2)^3$. For $M_j<\sqrt m$ the same holds because $j≤n$. Hence
$$
 ∑_L(k_L)_3=∑_{j=3}^n 3(j-1)(j-2)M_j
    ≤192 n^4 ∑_{i=1}^{n-2}(1/i+1/i²)≤C_n n^4.
$$

The scale in (2) is close to sharp for this collision method. On an interval of $n$ consecutive residues with $n≤\sqrt p$, both differences have integer lifts in $[-n+1,n-1]$, so fewer than $4n²$ ratios occur regardless of bias. Over a square field the subfield of size $n=\sqrt q$ has all graph scores positive and only $n-2$ ratio labels. Thus (2) isolates a genuine obstruction to transplanting that example to prime fields.

## Consequences for the quadratic character and the other characters

For tournament primes the identity from [the tournament sum](../../../ArkLib/Research/ProximityGap/Frontier/PaleyTournamentSum.lean) gives exactly
$$
                         D(U)=3∑_λ r_λχ(λ).
$$
Consequently the positive excess of square ratios also survives arbitrary removal, with $3n²\sqrt{C_n|H|}$ replacing the error. For graph primes the score on a triple is $χ(x-z)$ times the majority of $1, χ(λ),χ(1-λ)$, so one must keep the orientation of the scale in this formula. In both cases the one-sided conclusion (2) applies.

There is a uniform operator version. For any $n$-subset of the projective line, fix nonzero lifts $v_x$, let $M_ψ=(ψ([v_x,v_y]))_{x,y∈U}$ and extend every multiplicative character by zero at the origin. Then
$$
 \frac1{p-1}∑_ψ\left(\frac{\|M_ψ\|_{2→2}}{n}\right)^8
                 ≤\frac{8+2 C_n}{n²}.                             \tag{3}
$$
This includes the principal character. The conclusion holds on all projective images simultaneously as a common projectivity only multiplies rows and columns by phases and a global phase.

Indeed let $R_λ$ count ordered distinct quadruples having determinant ratio
$$
             λ=\frac{[v_x,v_z][v_y,v_w]}{[v_x,v_w][v_y,v_z]}.
$$
Pinning $x$ and sending it to infinity gives an ordinary triple ratio $(y-w)/(y-z)$ on the other $n-1$ labels. Applying (1) in each chart and Cauchy across $n$ choices gives $∑ R_λ²≤ C_n n^6$. Expanding the fourth trace $T_ψ=\operatorname{tr}((M_ψ M_ψ^*)²)$ gives
$$
             T_ψ= n(n-1)(2n-3)+∑ R_λ ψ(λ).
$$
Terms with $x=y$ or $z=w$ and no zero determinant yield the displayed constant by inclusion–exclusion. All other nonzero terms have four distinct labels. Now $\|M_ψ\|^4≤T_ψ$, and multiplicative orthogonality gives (3) after squaring. In fact the diagonal contribution and distinct contribution are orthogonal since $R_1=0$. For $n≥p^β$ and a list of $p^{2β-ε}$ prescribed projective supports of this size, a fraction $1-O_ε(p^{-ε/2}\log p)$ of characters work on all supports with operator ratio at most $p^{-ε/16}$.

To connect this to the cubic score, put $K=(χ(i-j))_{i,j∈U}$. In the graph case
$$
             D(U)=3(n-2)∑_{i,j}K_{ij}/2-\operatorname{tr}(K³)/2 ,
$$
and $|\operatorname{tr}(K³)|≤\|K\|_{2→2} n(n-1)$. In the tournament case $D(U)≤3n\|K\|_{2→2}²$. Hence $D(U)≥δ(n)_3$ forces $\|K\|_{2→2}≥δ(n)_3/(2 n²)$ for graph primes or $\|K\|_{2→2}≥\sqrt{δ(n)_3/(3n)}$ for tournament primes. For either bound $L$ on the norm the quadratic excess $∑ R_λχ(λ)$ is at least $L^4-n(n-1)(2n-3)$ and deleting $H$ costs at most $n³\sqrt{C_n|H|}$. Thus at $δ=p^{-o(1)}$ and polynomial $n$, the prescribed quadratic character must be one of at most $p^{1+o(1)}/n²$ exceptional characters and remains biased on a ratio law resisting deletion of $n^{2-o(1)}$ labels.

This argument does not show that the quadratic character lies outside the exceptional family. The sharp dispersion statement alone cannot distinguish squares from a comparably large arbitrary set. Even a probability law uniform on nonzero squares has collision probability $2/(p-1)$ and maximal bias.
