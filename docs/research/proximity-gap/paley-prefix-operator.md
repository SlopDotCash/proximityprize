# What sorted Paley responses buy at the square-root scale

Let $p$ be odd prime, $d=(p-1)/2$, and $P$ the quadratic character matrix $(\chi(u+b))_{u\in A,b\in B}$ for $a=|A|\le d+1$, $b_0=|B|>0$. Negating the column sites gives the difference convention. For $a,b_0\sim\sqrt p$ we get
$$
  \frac{\|P\|_{2\to2}^2}{a b_0}\le K+o(1),\qquad
  K=\tfrac12+\tfrac14\log3=0.77465307\ldots .
$$
For $p\equiv1\bmod4$ this bounds the singular ternary four-site proportion on every set of size $n\sim\sqrt p$ by
$$
 \frac14+\frac34(K^2+(1-K)^2)+o(1)=0.73815146\ldots+o(1).
$$
The earlier [signed row argument](paley-signed-square-root.md) gave $13/16+o(1)$. At $p=65537,n=256$ the finite certificate gives at most **130,041,023** singular four-sets out of 174,792,640.

## Motivation and the finite theorem

The signed estimate bounds the energy of a vector whose nonzero entries have equal magnitude. A top singular vector may have unequal entries. Decomposing it into level sets and paying the same cost for every level loses information. Instead, measure each prefix of the sorted *output*, taking the input arbitrary, then recover the energy by summation by parts. A different determinant width can be chosen on each prefix.

For $0\le j\le a$ choose $x_j=0$ or $0<2x_j<j$. Put
$$
 D(j,x)= b_0(j-2x)^2+4x(d+j-2x).
$$
If $R_0=0$ and $R_j\ge\sqrt{D(j,x_j)}$ for $1\le j\le a$, then
$$
               \|P\|_{2\to2}^2\le\sum_{j=1}^a(R_j-R_{j-1})^2.        \tag{1}
$$
In [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPrefixOperator.lean), `response_energy_le` proves the corresponding inequality for each real vector and any injective enumeration sorted by decreasing absolute response. A real matrix has the same norm over the complex numbers by splitting into real and imaginary parts.

Indeed for any $j$ sources and signs on them, the sum over targets of squared signed column sums is bounded by $D(j,x_j)$. For zero width this is counting. For positive width discard the minority correction from the [signed theorem](../../../ArkLib/Research/ProximityGap/Frontier/PaleySignedSquareRoot.lean), and use $j-2x_j\ge1$ to drop the zero-entry indicator in the square. Given a real unit vector $v$, list the absolute entries of $Pv$ as $z_1\ge\cdots\ge z_a$. Choose the signs on the first $j$ sources to remove these absolute values. Interchanging summation and using Cauchy–Schwarz gives $\sum_{i\le j}z_i\le R_j$. Put $z_{a+1}=0$. Then
$$
 \sum_i z_i^2=\sum_j(z_j-z_{j+1})\sum_{i\le j}z_i
       \le\sum_j(z_j-z_{j+1})R_j=\sum_i z_i(R_i-R_{i-1}).
$$
This proves (1) by Cauchy–Schwarz. No monotonicity assumption on the increments of $R$ is needed.

## An explicit envelope

Put $\sigma=(d+a)/b_0$, $\tau=\sigma+2$. Use $R_j=\sqrt{b_0}\,f_\tau(j)$ with
$$
 f_\tau(s)=
 \begin{cases}
    s,&0\le s\le\tau,\\
    \sqrt{2\tau s-\tau^2},&s>\tau.
 \end{cases}
$$
For $j\le\tau$ take zero width. For $j>\tau$ take $x=\lfloor(j-\sigma)/2\rfloor$, so $0<2x<j$ and
$$
 D(j,x)/b_0\le(j-2x)^2+4x\sigma
   =2\sigma j-\sigma^2+(j-2x-\sigma)^2
   \le 2\tau j-\tau^2.
$$
Cauchy–Schwarz on each unit interval bounds the squared increments by the integrals of the squared derivative. If $a>\tau$, (1) yields
$$
             \|P\|^2\le b_0\tau\left(1+\tfrac12\log(2a/\tau-1)\right).
$$
Since $\tau/a\to1/2$ in the prescribed regime this gives $K$. When the union of the sites omits a projective point, the same argument applies to projective determinants by sending an omitted point to infinity. Changing lifts only changes vertex signs.

## Counting minors

In the principal difference case the squared singular values have sum $L=n(n-1)$. For any cap $C$ in $[L/2,L]$ on their maximum, the sum of their squares is at most $C^2+(L-C)^2$. Indeed if the maximum is at most $L/2$ the sum is at most $L^2/2$. Otherwise group all the other entries together and use that $t^2+(L-t)^2$ increases above $L/2$. Substitution into the [exact four-site identity](paley-four-site-rank.md) gives the stated proportion. The [integer verifier](../../../scripts/probes/probe_paley_prefix_operator.py) uses the least admissible $D$ for each prefix and rounds its square root up to the nearest $10^{-9}$ before taking successive differences. The finite cap is less than $50,881$. The envelope and trace calculations here are written proofs.

## Failed extension to all polynomial sizes

**Hypothesis.** Simultaneous tests on every subrectangle and every width could give a power saving by iterating (1) on smaller prefixes.

**Refutation of this inference.** For $ab_0\le d$, every matrix with entries of modulus at most one satisfies all the relaxed budgets. Indeed
$$
 D(j,x)-b_0j^2=4x(d+j-2x-b_0(j-x))\ge0.
$$
Even the unrelaxed positive-part tests with the actual zero indicator and minority correction are automatic for sign matrices with at most one zero per column. The cost per column divided by four is at most $x(j-x)$, since a zero can only lower that maximum. The degree budget at any minority count is at least $x(d-x)$, which dominates $b_0x(j-x)$ when $b_0 j\le d$ and $b_0\ge1$. Every restriction inherits the size condition. The all-positive matrix, or the principal matrix with zero diagonal and all other entries positive, witnesses the obstruction. These are examples for the inequalities alone, with no assertion that such a large Paley submatrix exists.

Thus the determinant budget needs a constraint connecting **where** the large responses occur. [Residual jets](paley-clique-residual-jets.md) supply one in an exact clique. [Anchored moment tests](paley-anchored-mellin-tests.md) demonstrate why even substantial local compatibility can be insufficient. The [rational-height argument](paley-rational-height-operator.md) uses the actual integer determinants of a structured set of sites.
