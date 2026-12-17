# Fourier packing for boxes from number fields

The [dilation packing estimate](paley-dilation-packing.md) gives a power saving at $mn\ge p^{1/2+\epsilon}$ against an arbitrary partner for a progression of rank one. The same holds for **balanced boxes from a fixed number field**, and for certain varying fields and unequal side lengths. The calculation below controls the maximum multiplicity of a product of a step and a frequency. It does not require an incidence theorem.

## A criterion with explicit dependence on the side lengths

Let $P=a_0+\sum_{i=1}^R[0,N_i)v_i$ be a proper progression of fixed rank $R$ in $\mathbb F_p$. Write $m=|P|=\prod_i N_i$. Suppose a degree-$R$ number field $K$ has two $\mathbb Q$-bases $e_i$ and $\beta_j$, with integer multiplication matrices satisfying
$$
 \beta_j e_i=\sum_l C_{jil}e_l,\qquad
 \sum_l C_{jil}v_l=c_jv_i\ \text{in }\mathbb F_p
$$
for some $c_j\in\mathbb F_p$. Define
$$
           T_j=\max(1,\max_{i,l}|C_{jil}|N_i/N_l).
$$
Allow the field and bases to vary with $p$, subject to $T_j\le p^{C}$ for a fixed $C$. Then the multiplicity $M$ of the Fourier criterion satisfies
$$
                            M\le p^{o(1)}\prod_j T_j.                  \tag{1}
$$
All uniformity is for fixed $R,C$. In particular for $m,n\ge p^\beta$ and an arbitrary $n$-element partner, $mn\ge p^{1/2+\epsilon}\prod_jT_j$ suffices for a power saving in relative operator norm, with the same conclusion after restricting to any positive-density subset of $P$.

### From one modular product to a field product

Fix $t\ne0$ and consider a contributing step $d$, frequency $\xi=t/d$. Choose one representation $d=\sum_i a_i v_i$, $|a_i|<N_i$, and take signed integer lifts $k_l\equiv\xi v_l\bmod p$. The Fourier support gives $|k_l|\ll_R p/N_l$. With $e_l^*$ the trace-dual basis form
$$
                  \alpha=\sum_i a_i e_i,\qquad
                  \gamma=\sum_l k_l e_l^* .
$$
Then
$$
 \operatorname{Tr}(\beta_j\alpha\gamma)=\sum_{i,l}a_i C_{jil} k_l
       \equiv c_jt\bmod p,\qquad
 |\operatorname{Tr}(\beta_j\alpha\gamma)|\ll_R p T_j.                 \tag{2}
$$
There are $O_R(T_j)$ choices for the integer in each coordinate. By [nondegeneracy of the trace pairing](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/resources/mit18_785f21_lec4/) and the basis property of the $\beta_j$, the vector of traces determines $\alpha\gamma$. Both factors are nonzero since $d\xi\ne0$.

### Uniform divisor count

Here are the details needed when $K$ varies. Rescale the $e_i$ by $1/e_1$, taking the dual basis multiplied by $e_1$. This preserves the product and multiplication matrices. Thus we may suppose $e_1=1$. Since $N_i\le p$, all matrix entries have polynomial size. The characteristic polynomial of each integer multiplication matrix shows that $\beta_j$ is an algebraic integer with all conjugates polynomially bounded.

The rows $(C_{j1l})_l$ express the $\beta_j$ in the normalized basis. This invertible integer matrix and its adjugate have polynomial size. Hence the $e_i$ have polynomially bounded conjugates and a common denominator of polynomial size in the ring of integers. For the dual basis invert the trace Gram matrix $(\operatorname{Tr}(e_i e_l))_{il}$. Its entries have polynomial size and a common polynomial-size denominator by the preceding argument. Its determinant is a nonzero rational with polynomial-size denominator. Thus the same conclusions hold for the $e_l^*$. All these exponents depend only on $R,C$.

Clear denominators of both factors once for the entire box. The resulting product is an algebraic integer with absolute norm $D$ a positive integer of polynomial size. By [unique factorization of ideals](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/resources/mit18_785f21_lec3/) and [multiplicativity of ideal norms](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/resources/mit18_785f21_lec6/), its principal ideal has at most $\tau(D)^R=p^{o(1)}$ ideal divisors. Each rational prime has at most $R$ prime ideals above it, and each exponent in the factorization is at most its exponent in $D$.

For any one principal divisor, the possible first factors differ by units. Each conjugate has absolute value between $p^{-O(1)}$ and $p^{O(1)}$, using the nonzero integral norm for the lower bound. Partition their vectors of logarithmic absolute values into $O_{R,C}((1+\log p)^R)$ boxes of side $\log 2$. Within each box the quotient by one representative is an algebraic integer of degree at most $R$ whose conjugates all have absolute value at most two. There are boundedly many such numbers by bounding every coefficient of their monic minimal polynomials. This avoids any dependence on a regulator or a choice of fundamental units.

The first factor determines $\alpha$ and hence $d$. Multiplying the resulting $p^{o(1)}$ choices per product by the number of trace vectors proves (1).

## Examples

* In a fixed number field take both bases to be an integral basis and $v_i=\lambda\pi(e_i)$ for a unital reduction $\pi:\mathcal O_K\to\mathbb F_p$ and nonzero $\lambda$. Take $c_j=\pi(\beta_j)$. Comparable side lengths give $T_j=O_K(1)$. This includes $[0,H)+\iota[0,H)$ for $\iota^2=-1$ when the box is proper. For instance $2(H-1)^2<p$ guarantees properness by taking the Gaussian norm.
* For $P=[0,A)+\lambda[0,B)$ suppose $rX^2+sX+w$ is irreducible over $\mathbb Q$, has polynomially bounded integer coefficients and vanishes at $\lambda$ modulo $p$. For an algebraic root $\theta$ take $e=(1,\theta)$ and $\beta=(1,r\theta)$. The second matrix has rows $(0,r)$ and $(-w,-s)$, so it costs only $\max(1,|r|A/B,|s|,|w|B/A)$. Thus a subpolynomial value suffices even when the quadratic field varies.
* For equal lengths, any prescribed coefficient bound $p^{o(1)}$ in the preceding example captures only $p^{o(1)}$ directions. Count the possible triples and at most two roots per polynomial for large $p$. This count limits the direct quadratic certificate. It does not imply a lower bound on $M$ for other directions.

For a supplied multiplication matrix, [Lean proves both equalities behind (2)](../../../ArkLib/Research/ProximityGap/Frontier/PaleyFieldPacking.lean). The first uses the trace followed by the scalar embedding as an additive map. The second works over a commutative ring with the displayed eigenvector relation. The [finite probe](../../../scripts/probes/probe_paley_field_packing.py) checks (2) and recovery of the product on quadratic boxes. The number-field argument and estimate (1) are written results, separate from the [Lean Fourier inequality](../../../ArkLib/Research/ProximityGap/Frontier/PaleyDilationPacking.lean).
