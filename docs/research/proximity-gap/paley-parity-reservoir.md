# A lone parity obstruction under simultaneous product amplification

Long multiplicative convolutions can make the ratio labels look uniform on the support allowed by their quadratic signs. Here is a prime-field example with genuine field labels and one polynomial-sized side. The other side consists of any prescribed logarithmic set of anchors. The example persists under every bounded-dimensional projection of the anchored labels, and under all multiplicative character tests using a small power of the field size in additional sites. Consequently a proof based on such tests needs information coupling more anchors than this construction accommodates.

## Joint character statistics

Fix $0<γ<1/2$ and $0<β<1-γ$. At any sufficiently large odd prime $p$ prescribe a set $A⊂𝔽_p$ of size $k≤γ\log_2 p$ and signs $σ_a∈\{±1\}$. Let $m=⌊p^β⌋$. Fix
$$
 0<τ<\min(1/2-γ,β),\qquad
 0<η<\min(1/2-γ-τ,(β-τ)/2).
$$
There exists $B⊂𝔽_p\setminus A$ of size $m$ with $χ(c-a)=σ_a$ for **every** $c∈B,a∈A$. Simultaneously for every set $J⊂𝔽_p$ of at most $p^τ$ sites and every choice of nonprincipal multiplicative characters $ψ_j$ at those sites, extended by zero at zero,
$$
 \left| E_{c∈B}\prod_{j∈J}ψ_j(c-j)\right|≤p^{-η}               \tag{1}
$$
unless $J⊂A$ and all the characters are quadratic. In the exceptional case the mean is exactly $\prod_{j∈J}σ_j$, including the empty product.

To prove this, take the population $S$ of all sites outside $A$ matching the signs. Off $A$ its indicator is
$$
                    2^{-k}\prod_{a∈A}(1+σ_aχ(c-a)).
$$
Expand and apply the [multiplicative Weil estimate, Theorem 5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35). In a product of characters at distinct sites, write them as powers of one primitive character and reduce exponents modulo $p-1$. If any exponent remains nonzero, the resulting monic polynomial is not a $(p-1)$st power and has at most the number of sites as distinct roots. Correct the excluded sites by at most their count. Thus
$$
 |S|=p2^{-k}+O((k+1)√p).
$$
In the expansion against a test in (1) every term still has a nonzero exponent, since toggling quadratic characters on $A$ cannot cancel a nonexceptional test. The resulting sum has magnitude $O((k+|J|+1)√p)$ by the same estimate. Dividing by $|S|$ gives $o(p^{-η})$.

Sample $m$ sites without replacement from $S$, possible since $β<1-γ$. The deviation from the population mean for any fixed bounded complex test exceeds $p^{-η}/2$ with probability at most $4\exp(-c m p^{-2η})$. For instance expose the samples sequentially and apply Azuma to the real and imaginary parts of the conditional expectation of the final sum. Changing the next exposed value can alter that expectation by at most two, by a transposition coupling of the remaining choices. There are at most $\exp(O(p^τ\log p))$ tests. A union bound proves (1) with probability tending to one.

## Products without replacement and all projections

Write $G=𝔽_p^×$, $Z(c)=(c-a)_{a∈A}∈G^A$, and
$$
        H=\{z∈G^A:\ χ(z_a)=1\text{ for all }a\}.
$$
The vectors $Z(c)$ occupy a single coset $z_0 H$. Fix **any** homomorphism $π:G^A→G^d$ with $d≥1$. This includes simultaneous ratios $(c-b)/(c-a)$ for any list of ordered anchored pairs, arbitrary integer powers, and products of such coordinates. Projective changes of argument that preserve the indexed anchors via their images change these ratios only by fixed scalars in compatible charts.

Choose $r$ distinct uniform sites $c_1,\ldots,c_r$ of $B$, and any $ε_i∈\{±1\}$. The projected product
$$
                W=\prod_{i=1}^r π(Z(c_i))^{ε_i}
$$
belongs to $C=π(z_0)^{∑ ε_i}π(H)$. For fixed $r$,
$$
               \max_{w∈C}\left||C|\Pr(W=w)-1\right|
                       \ll_r p^{d-rη}.                         \tag{2}
$$
In particular any fixed number of simultaneous projections becomes pointwise uniform on its allowed coset up to a power-saving error for sufficiently many fixed factors.

Indeed fix a character of $G^d$ nontrivial on $π(H)$. Its pullback is nontrivial on $H$, so some anchored site carries a character outside $\{1,χ\}$. Each singleton factor in this character of $W$ has mean bounded by (1), even after inversion. Expand the distinctness condition on the $r$ indices by inclusion-exclusion over equality edges. Each term corresponds to a partition into $b$ blocks, $s$ of them singleton. Its normalized size after summation is at most
$$
           \frac{m^b}{(m)_r} p^{-sη}\ll_r p^{-rη}
$$
since $r-b≥(r-s)/2$ and $β>2η$. The nonsingleton blocks only used the trivial bound one. The estimate also holds directly for independent sampling with replacement. Each character of the subgroup $π(H)$ extends to $G^d$, by the elementary extension property for finite abelian groups. Applying Fourier inversion after translation of $C$ to that subgroup proves (2).

For instance with $π(Z)=(c-b)/(c-a)$ and equal numbers of positive and negative factors, $C$ is exactly the squares. The collision probability of two independent products is
$$
                       \frac{2}{p-1}\left(1+O_r(p^{2-2rη})\right)
$$
for $rη>1$, by squaring the deviations in (2). All odd-order quotient projections are uniform to the same relative accuracy, and every even-order cyclic quotient retains just the index-two constraint. At the same time, taking all $σ_a=1$ gives an all-positive rectangle. The [ratio packing estimate](paley-sidon-ratios.md) cannot obtain cancellation by making the nonquadratic part of this collision error arbitrarily small.

The quantifier here is important. The same $B$ works for every test and projection once the logarithmic set $A$ and its signs are fixed. Different anchor sets may need different $B$. This does not give a biased example with both sides of polynomial size.
