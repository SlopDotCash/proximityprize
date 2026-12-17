# Isolated product equalities forced by arbitrary Paley bias

This is an inverse statement for **any** polynomial sizes. It removes short geometric coincidences and all extra multiplicative relations of small height, even those using every factor of a product equality. It requires no hypothesis about a subgroup order near a prescribed packing scale.

Let $A,B⊂𝔽_p$ be disjoint, $m=|A|$, $n=|B|$, $N=\min(m,n)≥p^β$ for some fixed $0<β<1$. Use $χ$ for the quadratic character and write $δ=|E_{a∈A,c∈B}χ(c-a)|$. Take an integer $r≥4$ with $1/r≤β/4$. Set $ε_i=1$ for $1≤i≤r$ and $ε_i=-1$ for $r<i≤2r$. Count ordered tuples
$$
         (a_i,c_i)_{i=1}^{2r}∈(A×B)^{2r},
 \qquad z_i=(c_i-a_i)^{ε_i},\qquad \prod_i z_i=1 .                \tag{1}
$$
The conditions for retention are as follows.

* All $4r$ sites must be distinct. More generally, fix **any** list of at most $p^{β/8}$ nonzero polynomials over the field, of degrees at most $p^{β/8}$, each in the sites of at most $⌊βr/2⌋$ of the $2r$ edges. None is allowed to vanish. The list can depend on the sets.
* Every integer vector $a'∈[-H,H]^{2r}$ with $\prod_i z_i^{a'_i}=1$ must be constant, where $H=⌊p^{β/(8r)}⌋$. Thus the single imposed equality forces all relations of this height. This forbids, for instance, **every nonempty proper subproduct** equal to one. Even a second relation involving all factors is forbidden.

The number retained is at least
$$
              \frac{(mn)^{2r}}{p-1}
                \left(1+δ^{2r}-O_r(p^{-β/4})\right).             \tag{2}
$$
In fact the number is within a relative $O_r(p^{-β/4})$ of the total number satisfying (1) before either deletion. In particular if $δ=p^{-o(1)}$, a subpower relative excess over the independent uniform baseline survives all deletions.

The same estimate applies on **each individual anchor chart** $u(c)=(c-b)/(c-a)$, replacing $c_i-a_i$ by $u(c_i)$ and taking $c_i$ from any $n$-set disjoint from $a,b$, with $a≠b$. Here use $N=n$, sample space size $n^{2r}$, and $δ=|E_c χ(u(c))|$. The polynomial tests involve at most $⌊βr/2⌋$ of the sampled sites and the distinctness condition applies to all $2r$. This gives high-product tests in the setting of [Sidon ratios](paley-sidon-ratios.md) without requiring distinct low-order ratios or near-complete packing. Averaging over ordered distinct anchors in the original $A$, the term $δ^{2r}$ in this latter version is at least $(δ_{\rm original}^4-1/m)_+^r$ by the full box inequality, removing the diagonal and Jensen.

## A probability bound for conditioned products

Put $q=p-1$ and let $μ$ be the law of one un-inverted factor. In either case the maximum mass is at most $1/N$, by fixing one endpoint or by injectivity. For a multiplicative character $ψ$ put $F(ψ)=|E_{z∼μ}ψ(z)|$ and $S_j=∑_ψ F(ψ)^j$. Orthogonality gives
$$
 S_2=q∑_x μ(x)^2≤q/N,\qquad S_{2r}≥1+δ^{2r},
 \qquad \Pr\left(\prod_i z_i=1\right)=S_{2r}/q .
$$
All samples here are independent, before deletions. For $2≤j≤2r$, Hölder gives
$$
       S_j≤S_2^{(2r-j)/(2r-2)} S_{2r}^{(j-2)/(2r-2)}.          \tag{3}
$$

If an event $E$ uses only $k≤⌊βr/2⌋$ samples, expose those samples first. At least $2r-k$ independent factors remain, and their product has every atom at most $S_{2r-k}/q$ by Fourier inversion, regardless of the signs of the exponents. Thus
$$
 \Pr\left(E\mid\prod_i z_i=1\right)
 ≤\Pr(E)(q/N)^{k/(2r-2)}                                       \tag{4}
$$
using $S_{2r}≥1$. Here $k/(2r-2)≤β/3$. By the polynomial zero bound on a product set the unconditional cost per polynomial of degree $d$ is at most $d/N$. Repeated-site equalities have the same bound with $d=1$ and $k≤2$. Thus the first set of deletions costs $O_r(p^{β/4+β/3-β})=O_r(p^{-5β/12})$ relative to (1). Equation (4) also allows arbitrary rare events on this many samples, with no polynomial description.

## Forbidding a second relation, even on all factors

Fix a nonconstant coefficient vector $a'$ as in the statement. Orthogonality in two frequencies and the triangle inequality bound the conditional probability of its relation by
$$
       \frac1{q S_{2r}} ∑_{ψ,φ} \prod_i F(ψφ^{a'_i}).           \tag{5}
$$
We can subtract any one value from all coefficients by changing $ψ$ in the sum. All nonzero differences have absolute value at most $2H$.

Suppose some value occurs $2r-k$ times for $1≤k≤r$. Subtract that value. For $k=1$ the extra relation says a particular sample is a root of unity of order dividing a nonzero integer of absolute value at most $2H$. The conditional probability is at most $2H(q/N)^{1/(2r-2)}/N$ by (4). For $2≤k≤r$, hold $ψ$ fixed and use Hölder with exponent $k$ on the $k$ varying terms in $φ$. Each power map with nonzero exponent $b$ on the cyclic character group has kernel of size at most $|b|$, so the inner sum of their product is at most $2H S_k$. Summing the remaining $2r-k$ constant terms over $ψ$ bounds (5) by
$$
                       \frac{2H S_k S_{2r-k}}{q S_{2r}} .
$$

Otherwise partition the indices into $r$ pairs with unequal coefficients, by sorting them and pairing the first half with the second half in order. Apply Hölder to the $r$ pair factors over both frequencies. The map $(ψ,φ)↦(ψφ^b,ψφ^c)$ has kernel size at most $|b-c|≤2H$ in each pair. Thus (5) is at most $2H S_r^2/(q S_{2r})$.

In both moment bounds the two exponents sum to $2r$. By (3) the ratio is at most
$$
        \frac{2H}{q} S_2^{r/(r-1)} S_{2r}^{-1/(r-1)}
        ≤\frac{2H}N(q/N)^{1/(r-1)} .
$$
This also covers $k=1$. Summing over at most $(2H+1)^{2r}$ vectors costs
$$
       O_r\left(p^{(2r+1)β/(8r)-β+(1-β)/(r-1)}\right)
             =O_r(p^{-β/4})
$$
since $r≥4$ and $1/r≤β/4$. Combining the relative losses and $S_{2r}≥1+δ^{2r}$ proves (2).

## Remaining question

An upper bound of $1+O(p^{-η})$ times the independent baseline on the retained counts for even one permitted choice of deletions per input would give a power saving for the original discrepancy. The count uses every multiplicative character, so this sufficient hypothesis is stronger than cancellation for the quadratic character alone. The argument shows that short secondary relations cannot by themselves explain an excess in the high moment. It supplies no upper bound of this precision.
