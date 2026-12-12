# A direct Paley bound from the rows participating in common differences

Let $G$ be an abelian group acting regularly by projectivities on an orbit $Ω⊂ℙ^1(𝔽_p)$, for $p$ odd prime. Examples are translations, dilations, and the nonsplit torus in any projective chart. Write the orbit in multiplicative group coordinates. Let $A,B⊂Ω$ have sizes $m,n$, and use the projective Paley kernel $P(x,y)=χ(\det[\widetilde x,\widetilde y])$ with any nonzero lifts. The ordinary kernel $χ(x-y)$ uses lifts $(x,1)$ on finite points. Sets need not be disjoint. Passing to an orbit omitting one or two points costs at most those rows and columns in the ordinary sum.

For $g∈G$ and $x∈A$ put
$$
 r_A(g)=|A∩gA|,\qquad
 e_A(x)=m^{-2}∑_{g:gx∈A}r_A(g),\qquad
 E(A,B)=∑_g r_A(g)r_B(g)=∑_g|B∩gA|^2.
$$
Thus $e_A(x)∈[0,1]$ is the fraction of pairs $u,v∈A$ with $xu/v∈A$, of mean $E(A,A)/m^3$. Define
$$
 d_B(x)=n^{-1/2}∑_{y∈B}P(x,y)v_y
$$
for an arbitrary complex unit vector $v$ on $B$. For every fixed integer $k≥1$ we have
$$
 \left(\frac1m∑_{x∈A}e_A(x)|d_B(x)|^2\right)^{4k}
 \ll_k \frac{(p+p^2/m^{2k})E(A,B)}{m^2 n^3}.                 \tag{1}
$$
This is a bound for the **original** matrix. No shifted test is assumed small. The proof uses the weighted overlap calculation behind the [paired-ratio energy obstruction](paley-ratio-rules.md) and the complete Gram estimate of [shifted energy](paley-shifted-energy.md#a-finite-estimate-for-the-character-matrix), retaining the full common-difference count and the contribution of each original row. In particular a dense core of rows can be treated without small doubling of the entire set.

## Proof

For each $g$ let $D_g$ be the operator norm of $P$ on $A×gB$ divided by $√{mn}$. Simultaneous projective transformation of both labels multiplies entries only by row and column signs and a common sign. Transporting the vector $v$ and retaining the rows $gx∈A$ gives
$$
 D_g^2≥m^{-1}∑_{x∈A:gx∈A}|d_B(x)|^2 .
$$
Average with weights $w_g=r_A(g)/m^2$, a probability distribution. The right side becomes the base of the power in (1).

On projective labels $z,z'$ let $K(z,z')=m^{-1}∑_{x∈A}P(x,z)P(x,z')$. Then
$$
       ∑_{z,z'}K(z,z')^{4k}\ll_k p+p^2/m^{2k}.
$$
Indeed expansion gives a mean square of a complete character sum on the projective line for $4k$ sampled sites. The all-even patterns have probability $O_k(m^{-2k})$ by pairing. Otherwise move the sites to finite coordinates, apply the complete univariate Weil estimate after deleting even powers, correct at the at most $4k$ roots and add the point at infinity. The complete sum is $O_k(√p)$, with bounded $p$ absorbed by the implicit constant.

On $gB$ the largest Gram eigenvalue is $nD_g^2$, so $∑_{z,z'∈gB}K(z,z')^{2k}≥n^2D_g^{4k}$ by the Frobenius bound and power means. Set $W(z,z')=∑_g w_g\mathbf1_{z,z'∈gB}$. Jensen and Cauchy give
$$
 n^4\left(∑_g w_g D_g^2\right)^{4k}
 ≤\left(∑_{z,z'}W(z,z')K(z,z')^{2k}\right)^2
 \ll_k (p+p^2/m^{2k})∑_{z,z'}W(z,z')^2.                         \tag{2}
$$
The exact collision count and its mixed bound are
$$
 \begin{aligned}
 m^4∑ W^2
 &=∑_{g,h} r_A(g)r_A(h)r_B(g^{-1}h)^2\\
 &≤ n∑_z\left(∑_{g:z∈gB} r_A(g)\right)^2≤n m^2 E(A,B).
 \end{aligned}
$$
The first inequality drops one of the two intersection constraints at cost $n$. The inner function is the convolution $\mathbf1_A*\mathbf1_{A^{-1}}*\mathbf1_B$ on $G$ under the orbit identification. The last inequality follows by the triangle inequality for $m$ translates of $\mathbf1_{A^{-1}}*\mathbf1_B$, whose squared norm is $E(A,B)$. This proves (1).

The [Lean proof of the overlap bound](../../../ArkLib/Research/ProximityGap/Frontier/PaleyMixedParticipation.lean) works for every weight $0≤f≤1$. With $f=\mathbf 1_B$, its unnormalized overlap is $m^2W$ by setting $g=a/b$ in abelian group coordinates. The character estimate and operator argument above remain written.

## A saving and an inverse statement

Take $m=n=N$ with $p^{1/3+ε}≤N≤√p$ and fixed $ε>0$. For $A_τ=\{x∈A:e_A(x)≥τ\}$, use $k=2$ in (1) to get
$$
 \frac{\|P_{A_τ,B}\|_{\rm op}}{N}
 \ll τ^{-1/2}\left(\frac{p E(A,B)}{N^5}\right)^{1/16}
 ≤ C τ^{-1/2}\left(\frac{p \max_g|B∩gA|}{N^3}\right)^{1/16}.  \tag{3}
$$
If all rows have $e_A(x)≥p^{-o(1)}$ and $E(A,B)≤N^5/p^{1+σ}$ for any fixed $σ>0$, this gives a power saving on the original signed operator. The condition on the second set permits it to have large energy by itself. At constant $τ$ even $\max_g|B∩gA|≤N^3/p^{1+σ}$ suffices. For small doubling, use a larger ambient set as explained below, since an individual outlying row can have very low participation.

Conversely, for arbitrary polynomial-size sets in this range suppose $|∑_{x∈A,y∈B}P(x,y)|≥δ N^2$, $δ=p^{-o(1)}$. Take $A'⊂A$ consisting of all rows with absolute mean at least $δ/2$. Then $m'=|A'|≥δ N/2$. For **every** group chart acting regularly on both sets,
$$
 E(A',B)\gg \frac{(m')^2 N^3}{p}\, (δ/2)^{16}
          \left(\frac{E(A',A')}{(m')^3}\right)^8.           \tag{4}
$$
Indeed use (1) on $A',B$ with the constant unit vector. Thus at $N=p^{1/2+o(1)}$, in any chart where these participating rows have energy $N^{3-o(1)}$, the second set must have mixed energy $N^{3-o(1)}$ with them. In particular some translate contains $Np^{-o(1)}$ points of the second set. The same subset of rows works for every chart containing the sets since changing projective lifts only changes vertex signs, which are absorbed into the test vector and absolute row means.

## Small doubling and the remaining obstruction

For completeness if $|AA|≤KN$ one can take the row set $AA$ in the Gram calculation and average uniformly over $g∈A$. Each whole copy $gA$ is now retained, so $D_g^2≥\|P_{A,B}\|_{\rm op}^2/(|AA|N)$. The left side of (2) uses $n=N$ as before and $∑W^2=N^{-2}∑_s r_A(s)r_B(s)^2≤E(A,B)/N$. Consequently
$$
       \frac{\|P_{A,B}\|_{\rm op}}N
     \ll K^{1/2}\left(\frac{p E(A,B)}{N^5}\right)^{1/16}.
$$
This works even in the same torus, provided the mixed energy is sufficiently small. For example for two subgroup cosets in the same torus of respective sizes $m,n$ comparable to $N$, the mixed energy is $mn$ times the order of the subgroup intersection. The same proof with the two sizes retained gives a power saving if that intersection has size at most $N^3/p^{1+σ}$. When both sets occupy the same subgroup the mixed energy can be maximal, and the argument gives no saving. Likewise (4) alone does not exclude low-energy counterexamples in every chart.
