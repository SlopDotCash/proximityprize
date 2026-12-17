# Power moments with lists of allowable weights

The [selection lemma](paley-divisible-contacts.md) loses little total mass but can omit individual columns. After choosing a suitable set of columns, one can give **every** column a positive integer weight in a narrow interval. One can even prescribe a separate list at each column and impose many powers of the weights at once. The proof works for arbitrary feature vectors. In particular, this solvability does not distinguish biased Paley columns from unbiased ones.

## Sums from many bases

Let $v_i\in\mathbb F_p^r$, $1\le i\le n$, contain $K$ disjoint bases. Disjointness refers to indices. Suppose $1\le s\le h<p$, each $L_i\subseteq\mathbb F_p$ has at least $h+1$ elements, and
$$
      D=(p-1)s(s+1)/2,\qquad
      K>\frac{D}{h-s+1}\log(rD+1),\qquad r\ge1.                       \tag{1}
$$
For every choice of $u_1,\ldots,u_s\in\mathbb F_p^r$ there are $w_i\in L_i$ with
$$
                         \sum_i w_i^q v_i=u_q\qquad(1\le q\le s).     \tag{2}
$$

For $s=h=1$ this is a logarithmic basis bound in the setting of [Alon, Linial and Meshulam](https://www.cs.tau.ac.il/~nogaa/PDFS/Publications2/Additive%20bases%20of%20vector%20spaces%20over%20prime%20fields.pdf). Here the same scalar must supply all the powers. Processing each power separately would allow incompatible choices. We keep them together by giving the $q$th block degree $q$ in the group algebra.

### Initial homogeneous terms

Identify the group algebra over $\mathbb F_p$ of $G=(\mathbb F_p^r)^s$ with
$$
 R=\mathbb F_p[X_{q,j}:1\le q\le s,\ 1\le j\le r]/(X_{q,j}^p),
$$
by sending each basis generator to $1+X_{q,j}$. These elements have order $p$, generate the algebra and the two dimensions coincide. Give $X_{q,j}$ weight $q$. The largest weight is $rD$, attained by a single monomial.

For a column $v$ put $Y_q=\sum_j v_j X_{q,j}$ and define
$$
 P_a(v)=[T^a]\exp\left(\sum_{q=1}^s Y_qT^q\right)\qquad(0\le a\le h).
$$
Only factorials below $p$ occur here. The group element for the choice $x$ at this column is $\prod_{q,j}(1+X_{q,j})^{v_j x^q}$ with exponents taken modulo $p$. Its component of weight $a\le h$ is polynomial in $x$ of degree at most $a$, with leading coefficient $P_a(v)$. This follows by taking the leading coefficient in each binomial polynomial. Extracting the coefficient of $x^a$ by Vandermonde interpolation on $a+1$ allowed values gives a linear combination of allowed group elements with all weights below $a$ zero and component $P_a(v)$ at weight $a$.

### Why the local degree stops

Let $F$ be a nonzero homogeneous product already obtained in $R$. Choose $d\le h$ maximal with $F P_d(v)\ne0$, possible since $P_0=1$. If $d+s\le h$ then
$$
         F\prod_q Y_q^{e_q}=0\qquad\text{whenever }\sum_q qe_q>sd.     \tag{3}
$$

To prove this, pass to $R/\operatorname{Ann}(F)$. There $P_{d+1},\ldots,P_{d+s}$ vanish. The recurrence for the exponential coefficients gives an exact polynomial identity for $Q(T)=\sum_{j=0}^dP_j T^j$,
$$
                  Q'(T)=\left(\sum_{q=1}^s qY_q T^{q-1}\right)Q(T).
$$
Only coefficients through $T^{d+s-1}$ need checking. Split $Q=\prod_{\ell=1}^d(1-z_\ell T)$ in an injective extension by successively adjoining roots of the monic reciprocal polynomial, dividing out each linear factor. Each monic quotient is free over its coefficient ring, so this works even with zero divisors. Comparing coefficients of the formal logarithmic derivative gives
$$
       \sum_\ell z_\ell^j =
        \begin{cases}-jY_j&1\le j\le s,\\0&j>s.\end{cases}
$$

A product of these power sums of total exponent greater than $sd$ is zero. To see this, expand the product over assignments of factors to root indices. Group by the exact partition into equal indices. For a partition with at most $d$ blocks, the sum allowing further identifications is the product of the power sums indexed by the block exponents. Some block has exponent greater than $s$, so this is zero. Subtract the sums for strictly coarser partitions in increasing order of block count. This proves that each exact partition contributes zero. Partitions with more than $d$ blocks never occur. As $1,\ldots,s$ are units, (3) follows. The power-sum argument is [verified over arbitrary commutative rings](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPowerLists.lean).

### Progress through one basis

Start with $F=1$. Process the columns of each of the $K$ bases in turn, multiplying by $P_d(v)$ with $d$ maximal as above. Write $\Delta$ for the deficit below weight $rD$ at the start of a basis, and $d_i$ for the successive chosen degrees during that basis.

Make the $r$ linear forms associated with this basis the coordinates in each block. This preserves the truncation by $p$th powers since the change of basis is invertible and Frobenius is additive. At the end of the basis choose a monomial whose product with the current $F$ is nonzero of weight $rD$. Such a monomial exists by complementing the exponents of any nonzero term of $F$. No other term can contribute to the same top coefficient.

For each direction $i$ let $b_i$ be the weight of that complementary monomial in its $s$ variables. If $d_i+s\le h$, then $b_i+d_i\le sd_i$ by (3) at the moment direction $i$ was processed. Otherwise $b_i+d_i\le D$ by truncation in that direction. Hence
$$
       \Delta=\sum_i(b_i+d_i)\le
       \frac{D}{h-s+1}\sum_i d_i,
$$
since $D\ge s(h-s+1)$ and in the second case $d_i\ge h-s+1$. Thus each basis multiplies the remaining deficit by at most $1-(h-s+1)/D$. By (1) the final integer deficit is zero.

Now multiply the interpolated group-algebra combinations, taking one arbitrary allowed group element for each unused column. All higher terms vanish by weight. The product is a nonzero multiple of the top monomial, which is the sum of all group elements since $(g-1)^{p-1}=\sum_{a=0}^{p-1}g^a$ for each generator. Every target occurs, proving (2).

## Application to the restricted Paley test

Use the parameters $k,\beta,m,N,M,J$ of the [polynomial-size test](paley-divisible-contacts.md#a-restricted-test-at-polynomial-sizes). Use the column vectors of the matrix
$$
            H_{(T,j),b}=b^j\prod_{a\in T}\chi(b-a),
              \qquad |T|\le k,\quad 0\le j\le J .
$$
Let $R_0$ be the row count, $R_0=O_k(p^{(k+1)\beta})$. We can require a partner set of size $N$ with the following additional property. Put
$$
 s=\lfloor p^{\beta/4}\rfloor,\qquad h=\lfloor p^{1-3\beta}\rfloor.
$$
For **every** list of at least $h+1$ field elements at each label and every choice of targets in the column space, (2) is solvable. Furthermore, writing $C$ for the row space, the solution can satisfy
$$
                \dim\left(\sum_{q=0}^s\operatorname{diag}(w^q)C\right)
                             =(s+1)\dim C.                            \tag{4}
$$

Here is how to choose the labels. In each large column-sum class use a pool of $2N$ labels, discarding smaller classes at a cost of at most $2(m+1)N$ in the original averaging argument. Take $K=\lfloor N/(2R_0)\rfloor$. Among subspaces $U$ of the feature space maximize the number of pool columns in $U$ minus $K\dim U$. Comparison with the ambient space gives at least $2N-KR_0$ columns in $U$. These columns span $U$, and every subspace $W\subseteq U$ misses at least $K(\dim U-\dim W)$ of them. By [Edmonds' base packing theorem](https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf#page=443) there are $K$ disjoint bases. Keep them and fill to $N$ with other labels in $U$. In coordinates of $U$ the rank $r$ is positive since the constant feature is present.

Reserve $s+1$ of the bases. On these indices the determinant of the matrix with columns $(v_i,w_iv_i,\ldots,w_i^s v_i)$ is a nonzero polynomial. The monomial assigning exponent $q$ to every index of the $q$th reserved basis has coefficient up to sign equal to the product of the basis determinants. Each variable has degree at most $s$. Since each list has more than $s$ elements we may fix the reserved weights to make this determinant nonzero by successive univariate interpolation. This ensures (4). The other bases suffice for (1) since $K\gg_k p^{4\beta}$ and the right side of (1) is $O_k(p^{7\beta/2}\log p)$. Subtract the reserved contributions from the desired targets and apply (2).

In particular take lists $[M-h,M]$ and all targets zero. Every label has positive weight for large $p$. All powers from $1$ through $s$ simultaneously annihilate the original mixed moments. The loss fraction is at most $h/M\le p^{-2\beta}$. This variant replaces the optional nonlinear conditions of the earlier test. It proves no saving on the large common column sum. Indeed the choice of bases and the entire list argument work inside any sufficiently large level regardless of its sum.

The [finite verifier](../../../scripts/probes/probe_paley_power_lists.py) tests the local ideal generated by the consecutive $P_j$ by modular elimination, and enumerates targets for five systems with changing bases. Only the power-sum cutoff is formalized here. The list theorem and its reduction are written proofs.
