# Upper bounds for isolated products and a uniform character gap

Let $A,B$ be disjoint sets of size $N≤√p$ in a prime field, and put
$$
 μ=\operatorname{law}(c-a),\quad
 F(ψ)=|E_{a∈A,c∈B}ψ(c-a)|,\quad
 S_j=∑_ψ F(ψ)^j,\qquad q=p-1 .
$$
All choices are uniform independent and all multiplicative characters occur. Write $I_r$ for the [isolated-product count](paley-isolated-products.md) divided by $N^{4r}/q$. Any further deletions are allowed for an upper bound. For every integer $r≥3$ we have
$$
 I_r-1≤ S_{2r}-1\ll \frac p{N^2}
          \left(\max_{ψ≠1}F(ψ)\right)^{2r-6}.                    \tag{1}
$$
The constant is absolute. In particular there is no logarithmic factor in the bound, and the sixth moment suffices. Moreover, for every fixed $0<ε<1$ and sufficiently large $N$, **simultaneously over all character orders**,
$$
 \operatorname{ord}ψ ≥ (1+ε)q/N^2
 \quad\Longrightarrow\quad
 F(ψ)≤1-c_ε N^4/p^2                                             \tag{2}
$$
for an absolute positive $c_ε$ depending only on $ε$. Consequently
$$
 I_r-1 ≤ \sum_{1<\operatorname{ord}ψ<(1+ε)q/N^2} F(ψ)^{2r}
           + O\left(\frac p{N^2} e^{-c_ε(2r-6)N^4/p^2}\right).       \tag{3}
$$
For $N^2≥(1+ε)p/2$ the sum is empty. In that regime even the unrestricted balanced product law approaches uniformity exponentially in $r$ in pointwise relative error. This is a uniform mixing bound, not a power bound on a specific character at fixed length. At smaller sizes the quadratic character can be among the exceptions.

## A ratio estimate with no logarithm

Let $π$ be the law of $(c-a)/(c'-a')$ for two independent draws. Then for any set $T⊂𝔽_p^×$,
$$
                              π(T)\ll \sqrt{|T|}/N .             \tag{4}
$$
Indeed for $X=A,B$ put $k_X(s,t)=\#\{(x,x')∈X^2:x=sx'+t\}$. With $s$ restricted to $T$, the first moment is $N^2|T|$. Over all $s≠0,t$ the number of lines with $k_X≥j$ is $O(N^4/j^3)$ for $j≥2$ by [Lewko's point-line estimate](https://arxiv.org/pdf/2609.27023#page=2), as in [ratio dispersion](paley-ratio-dispersion.md), with $j=2$ by point pairs. For $1≤|T|≤N^2$ split at $J=N/√{|T|}$. Below or at $J$ the squared sum costs at most $JN^2|T|$, above it dyadic summation costs $O(N^4/J)$. Since
$$
        N^4π(T)=∑_{s∈T,t} k_A(s,t) k_B(s,t),
$$
Cauchy gives (4). Larger sets are trivial.

For the decreasing rearrangement this gives $π_i≪1/(N√i)$, and also $π_i≤1/i$. Splitting the sum at $i=N^2$ yields $∑π^{3/2}≪1/N$. Since $\widehat π(ψ)=F(ψ)^2$, multiplicative orthogonality and Hölder give
$$
            S_6=q∑_{x,y}π(x)π(y)π(xy)≤q\left(∑π^{3/2}\right)^2.
$$
For the inequality split the integrand as the product of the square roots of $π(x)π(y)$, $π(x)π(xy)$ and $π(y)π(xy)$ and use exponent three on each. This proves (1), since $S_{2r}$ counts all the unrestricted equalities in the stated normalization.

The [Lean argument](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRatioSixth.lean) proves the convolution bound directly from (4) and total mass one. If $π(T)^2≤c^2|T|$, discrete summation above the cutoff $c$ on $f=√π$ gives $∑f^3≤2c$. The three-factor arithmetic-geometric mean inequality then gives the last double sum at most $4c^2$. The incidence input and the Fourier identity remain written.

## All orders, including growing orders

Write $k=\operatorname{ord}ψ$. For $k≥C p/N^2$ take the preimage of an arc of angular radius $cN^2/p$ about one. Its size is at most $q(1/k+cN^2/p)$. By (4) its $π$-mass is at most $1/2$ for an absolute large $C$ and then small $c$. Thus
$$
            1-F(ψ)^2=E_{z∼π}(1-\Re ψ(z))\gg N^4/p^2 .
$$
For $(1+ε)q/N^2≤k<Cp/N^2$ use the [finite color estimate (1)](paley-fixed-order-rectangles.md), whose constants and hypotheses are explicit for variable order. Here $d=q/k$ is between $N^2/(2C)$ and $N^2/(1+ε)$, so $N≤d+1$ for large $N$. Choose $x=⌊θN⌋$, $θ=ε/(2(1+ε))$. The normalized defect term there satisfies
$$
 \frac R{N^4}=(1-2x/N)^2+4(x/N)\frac{d+1-x}{N^2}
 ≤1-\left(\frac{ε}{1+ε}\right)^2+O(1/N).
$$
It follows that $1-F(ψ)^2\gg_ε1-\cos(2π/k)\gg1/k^2$, sufficient for (2). Summing using (1) proves (3). Fourier inversion bounds the absolute relative error at every nonzero output of the balanced product by $S_{2r}-1$.

## What the unsigned count loses

For every nonzero target $v$, let $C_r(v)$ denote $q$ times the probability that the unrestricted balanced product is $v$. Then
$$
 C_r(v)=∑_ψ F(ψ)^{2r}\overline{ψ(v)},\quad
 C_r(1)-C_r(-1)=2∑_{ψ(-1)=-1} F(ψ)^{2r}.
$$
Thus the count at one has no loss from the triangle inequality. When $p≡3\pmod4$, the quadratic term appears in the odd sum. Every other odd term occurs in an inverse pair. Pairing does not force any such pair to be large. When $p≡1\pmod4$ the quadratic term cancels in this particular difference. The identities concern counts **before** the isolated-product deletions, which need not preserve positivity of the character expansion. A [separate example](paley-lone-character.md) quantifies how much larger the quadratic term can be than all its companions.
