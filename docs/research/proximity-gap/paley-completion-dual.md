# An obstruction to all nonnegative tests of completed row signs

Let $p$ be a sufficiently large odd prime and $A$ a set of $m\le\sqrt p/64$ distinct field elements. Keep the actual $m$ columns on $A$ of the array $(\chi(x-a))_{a\in A,x\in\mathbb F_p}$, including all zeros. On **any** further $t\le\sqrt p/64$ columns prescribe arbitrary sign vectors. One can fill the remaining columns by probability laws on the sign cube so the expected complete sums $W_S$ of the product of rows indexed by $S\subseteq A$ satisfy
$$
 W_\varnothing=p,\qquad W_{\{i\}}=0,\qquad W_{\{i,j\}}=-1,
 \qquad |W_S|\le (|S|-2)\sqrt p/2\quad (|S|\ge3).                       \tag{1}
$$
This is a fractional model for a proof obstruction. It keeps the exact punctures and the true first and second complete sums. The higher sums even obey the usual squarefree Weil bounds with slack. The model need not arise from one function of the difference, nor from an integer array. Compare the [integer construction at smaller sizes](paley-integer-model.md) and the [planted ternary kernel](paley-planted-identity.md).

For example, take all prescribed sign vectors equal to a fixed target pattern. A proof that upper bounds its population by a nonnegative function on the entire sign cube, expanded in products of any orders and then using only these low-order equalities and Weil bounds, must allow at least $\lfloor\sqrt p/64\rfloor$ hits. This holds for every tiling of the rows into pairs and every combination of such tilings. More generally it applies to linear optimization using arbitrary mixtures of all-order sign tests and those moment constraints. Tests using additional algebraic restrictions on the realized columns can escape the obstruction.

## Proof by adjoining one sign

Put $N=p-m-t$. For each $i$ let $b_i$ be the negative sum of the entries of row $i$ in the $m+t$ fixed columns divided by $N$. For $i\ne j$ let $b_{ij}$ be $-1$ minus the sum of the products of the two entries in those columns, all divided by $N$. Add one index $0$ disjoint from the row labels and write $b_{0i}=b_i$. These off-diagonal targets satisfy
$$
                  |b_{ij}|\le(1+m+t)/N\le1/(30\sqrt p)
$$
for sufficiently large $p$. Form a symmetric matrix with diagonal one and off-diagonal entries $R_{ij}=\sin(\pi b_{ij}/2)$. Each has magnitude at most $1/(18\sqrt p)$, so the sum of the off-diagonal magnitudes in any row is at most $1/2$. In particular $R\succeq I/2$.

Take a centered real Gaussian vector of covariance $R$ and write $Y_i$ for its coordinate signs. Then $\mathbb E Y_iY_j=b_{ij}$. Indeed the two standardized normals are projections of a two-dimensional isotropic Gaussian onto directions at angle $\arccos R_{ij}$. Its uniform direction gives disagreement probability $\arccos(R_{ij})/\pi$. Use the random column $X_i=Y_0Y_i$ on each unassigned site. The mean and pair constraints follow exactly.

For $k=|S|\ge3$, the product of the $X_i$ on $S$ is a product of $l=k$ or $l=k+1$ distinct Gaussian signs according as $k$ is even or odd. Condition the first normal on the remaining $l-1$ normals. Its regression has variance
$$
 \tau^2=c^*R'^{-1}c\le 2(l-1)/(18^2 p),
$$
where $c$ is the vector of cross-correlations and $R'$ the covariance of the remaining normals. This follows by subtracting the linear projection, whose residual is independent by joint Gaussianity. The residual variance $1-\tau^2$ is at least $1/2$. Given the conditioning variables, the first sign has conditional mean of absolute value at most twice the absolute regression value by the bounded normal density. Thus the whole product has mean of absolute value at most $2\tau\le\sqrt{2k}/(9\sqrt p)$. Adding the prescribed columns yields
$$
            |W_S|\le\sqrt p\left(\frac1{32}+\frac{\sqrt{2k}}9\right)
                   \le(k-2)\sqrt p/2 .
$$
This proves (1), uniformly up to the full row count.

Repeated row labels bring no further constraint of this type. Even powers cancel on the sign cube, and the zero corrections on the internal columns are exactly those of the given array. In contrast, an **actual** character may be tested using congruences, correlations between different parameterizations of the same columns, or further exact complete sums. None of those is asserted in this construction.
