# A one-sided Paley row test

It suffices to show **one upper bound on one internal row** of each test set. We can drop the lower bound in the [one-row test](paley-one-row.md), even on a single prescribed interval. We can also exclude sets with short algebraic relations.

The difficulty in dropping the lower bound is that ordinary polarization subtracts two principal sums. Instead we keep only affine dilations of one quadratic class. Choose that class according to the desired sign of the original rectangle. The cross term now carries the absolute discrepancy. Averaging the within-side terms gives two kernels, with entries $\chi(v+w)$ and $\chi(v^2-w^2)$. Their spectral bounds make this error small even if the two input sets have very large negative internal sums.

## Finite bound

Put $K(x,y)=\chi(x+y)$ over $\mathbb F_p$, $p$ an odd prime. Let $U_1,U_2$ be disjoint sets of size $N\ge1$, with $U=U_1\cup U_2$ containing no pair of opposites, including zero. Call a subset of $U$ admissible according to any hereditary predicate containing the empty set. From any admissible set of size less than $n$, assume that at most $b$ **new** points in $U$ fail to extend it admissibly. The unrestricted choice has $b=0$.

For $n\ge1$ suppose that for every admissible $n$-set $W$,
$$
                  \min_{x\in W}\sum_{y\in W}\chi(x+y)\le L              \tag{1}
$$
where $L\ge0$. Put $h=(L+2)/n$, $q=n+2b$. For arbitrary nonempty $A,B\subseteq\mathbb F_p$ and $M=\min(|A|,|B|)$,
$$
       \boxed{\frac{\left|\sum_{x\in A,y\in B}\chi(x-y)\right|}{|A||B|}
          \le 4h+\frac{3\sqrt p}{N}+(4h+q+1)\frac p{MN}.}              \tag{2}
$$

**First step.** Write $S(X,Y)=\sum_{x\in X,y\in Y} K(x,y)$, $Q(T)=S(T,T)$. For every $T\subseteq U$ of size $t$,
$$
                           Q(T)\le ht^2+qt.                            \tag{3}
$$
Use the [block removal proof](paley-one-row.md#the-deterministic-exchange) with admissible blocks. If $t<n+b$, use $Q(T)\le t^2$. Otherwise a greedy extension produces an admissible $n$-set in $T$. Maximize $Q(W)$ over such sets and apply (1) at $x$. All but at most $b$ exterior points extend $W\setminus\{x\}$ admissibly. At those points the same exchange gives a row sum against $W$ of at most $L+2$. Charge at most $n$ at each remaining point. The induction therefore costs
$$
 h(t-n)^2+q(t-n)+n^2+2(t-n)(L+2)+2bn=ht^2+qt-hn^2.
$$
This uses only the upper row inequality.

**Second step.** For equal-sized sets $X,Y$ of size $M$, choose $\sigma=\pm1$ so that $\sigma S(X,Y)=|S(X,Y)|$. Sum below over all $a,t$ with $\chi(a)=\sigma$ and $t$ arbitrary. Set
$$
      X'=(aX+t)\cap U_1,\qquad Y'=(aY-t)\cap U_2,\qquad T=X'\cup Y'.
$$
These sets vary with the chart. If $R$ is the number of original pairs with $x+y\ne0$, then
$$
           2\sum_{a,t} S(X',Y')=R S(U_1,U_2)+N^2|S(X,Y)|.              \tag{4}
$$
Indeed for each such input pair and each output pair $v,w$, the unique dilation is $a=(v+w)/(x+y)$ and the required class has indicator $(1+\sigma\chi(v+w)\chi(x+y))/2$. Original opposite pairs never reach these domains.

For a set $V$ write
$$
 D(V)=\sum_{v\in V}\chi(2v),\quad
 J(V)=\sum_{v,w\in V}\chi(v-w),\quad
 H(V)=\sum_{v,w\in V}\chi(v^2-w^2).
$$
For the first side,
$$
 2\sum_{a,t} Q(X')
   = M(M-1) Q(U_1)+\sigma J(X) H(U_1)+ M(p-M) D(U_1).                  \tag{5}
$$
For distinct inputs and distinct outputs use $a=(v-w)/(x-y)$. The constant part gives $M(M-1)(Q(U_1)-D(U_1))$. The sign part uses $\chi(v+w)\chi(v-w)=\chi(v^2-w^2)$. Equal inputs contribute $M(p-1)D(U_1)$. The same calculation applies to $Y'$ with $U_2$, since the translations run over the whole field.

The two-point identity $\sum_z\chi(z-v)\chi(z-w)=p\mathbf1_{v=w}-1$ bounds the operator norms of the sum and difference kernels by $\sqrt p$. Hence $|S(U_1,U_2)|,|Q(U_i)|\le N\sqrt p$, and also $|H(U_i)|\le N\sqrt p$ since squaring is injective on $U_i$. Adding (4) and the two instances of (5) with the correct factors gives
$$
              \sum_{a,t} Q(T)
                   \ge N^2|S(X,Y)|-3M^2N\sqrt p-MpN.
$$
On the other hand $\sum_{a,t}|T|=M(p-1)N$. For the second moment use $|T|^2\le2(|X'|^2+|Y'|^2)$, then include **both** classes of dilation. The first side now contributes $(p-1)MN+M(M-1)N(N-1)$ before the factor two, and likewise the second. Thus $\sum_{a,t}|T|^2\le4(MpN+M^2N^2)$. Substitute in (3) and divide by $M^2N^2$. Reflect the second side to pass from sums to differences and average equal-sized subrectangles for unequal sizes. This proves (2).

## Consequences for the proof target

For example, take arbitrarily small fixed $0<\beta<1/4$ and set $N=\lceil p^{1-\beta}\rceil$, $n=\lceil p^\beta\rceil$. One can take $U=\{1,\ldots,2N\}$, or choose $2N$ nonopposite squares, then partition equally in any way. With $b=0$, proving (1) with $L\le n p^{-\gamma}$ for some $\gamma>0$ gives unrestricted discrepancy at every exponent $\epsilon>2\beta$. Conversely unrestricted discrepancy immediately implies (1) by averaging the internal rows. Only the upper tail appears in this equivalence.

More generally fix any positive integer $j$ before choosing $\beta$. Require that every tuple of at most $j$ distinct elements of $W$ avoid all zeros of a fixed finite list of nonzero polynomials over $\mathbb F_p$ in the corresponding arities, of fixed bounded degrees. To justify the extension bound one must also avoid degeneracies. Close the list under variable permutations and adjoining all nonzero coefficients when one variable is singled out, recursively down to constants. This costs a bounded number of tests for fixed list size and degree. On a set passing the enlarged list, every test involving a fresh point is a nonzero univariate polynomial after substituting the other points, by the coefficient tests. There are $O_j(1+n^{j-1})$ forbidden next points with the list and degree bounds fixed. By (2) it is enough to test these sets if $\epsilon>(1+\max(1,j-1))\beta$.

For $U$ inside the squares the [split polynomial formulation](paley-one-row.md#a-target-in-the-split-polynomial-algebra) now only needs the product over $-n\le i\le L$, $i\equiv n\bmod2$. This weaker vanishing condition permits a row with a large **negative** sum. Its proof for all admissible sets remains missing.

The [scalar Reed–Solomon construction](paley-folded-list.md) turns the threshold in (1) into an exact list-size question at one hit above the dimension.

This is a written argument. The [verifier](../../../scripts/probes/probe_paley_one_sided.py) checks the signed identities (4) and (5) directly, including overlapping input sets, zeros, diagonal contributions and both signs. The Lean result [`one_row`](../../../ArkLib/Research/ProximityGap/Frontier/PaleyOneRow.lean) establishes (3) when $b=0$.
