# A single abscissa for all compatible center deformations

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaForcedVandermonde.lean)
checks the forced-pair theorem, the external locator divisibility and the field-size inequality.
[The simultaneous count](../../../ArkLib/Research/ProximityGap/Frontier/McaForcedCount.lean)
also checks an additive budget for all pairs at once. The [rank refinement](../../../ArkLib/Research/ProximityGap/Frontier/McaForcedRank.lean) charges the dimensions of the difference spaces as well. The examples
and the exact gcd characterization are written arguments. The
[finite verifier](../../../scripts/probes/probe_forced_vandermonde.py)
checks both examples, including exhaustiveness of the original lists.

Let \(D\) consist of \(n\) distinct field elements over \(F=\mathbb F_q\), and let the target RS dimension be \(k\). Mark \(R\) sets \(S_i\subseteq D\), each of size at least \(t>k\). A scalar list of size \(R\) supplies such sets. An interleaved list also supplies them, using its joint hits. We seek a single pair of received words with more than \(B\) bad scalars at agreement count \(t\).

The [determinant test](mca-staircase.md) uses the same simultaneous collisions to constrain how many rows must lie on one algebraic curve, including at \(B+1\).

## Exact criterion for the supported DEEP construction

Use the vector space
\[
 W=\{(y,(f_i)):\deg f_i\le k,\quad y|_{S_i}=f_i|_{S_i}\text{ for every }i\}.
\]
The source degree bound is **inclusive**. For a punctured dimension-\(k\) list add the missing site \(a\) to every support after multiplying the original center and candidates by \(X-a\). This puts the original family in \(W\) on the full domain. There is no requirement that every element of \(W\) retain the factor \(X-a\).

For each pair put \(V_{ij}=\{f_i-f_j:(y,f)\in W\}\), a polynomial subspace. At each external \(z\) let \(i\sim_z j\) when every element of \(V_{ij}\) vanishes at \(z\). Let \(r_z\) be the number of classes. Suppose \(\binom{B+1}2\le q\). The following are equivalent.

* Some \(z\notin D\) and some compatible tuple in \(W\) have more than \(B\) distinct evaluations at \(z\).
* Some \(z\notin D\) has \(r_z>B\).

The first implication follows by definition. For the converse choose \(B+1\) representatives. Each pair defines a proper kernel in \(W\). At most \(q\) proper subspaces cannot cover a vector space over \(F\), by the cardinality bound with zero counted in every nonempty subspace. Pick one tuple outside all these kernels. Use \(U(x)=y(x)/(x-z)\), \(V(x)=1/(x-z)\) on \(D\). Its labels \(-f_i(z)\) are bad on \(S_i\), by using \((f_i(X)-f_i(z))/(X-z)\) for the folded polynomial. A representative \(b\) of degree below \(k\) for \(V\) would give \((X-z)b-1\) vanishing on more than \(k\) points and nonzero at \(z\). This gives actual MCA failure for any target width by copying the rows. This equivalence concerns the supported evaluation method. Other constructions can also yield MCA failure.

Put \(E=\prod_{z\in F\setminus D}(X-z)=(X^q-X)/Z_D\). For any basis \(w_1,\ldots,w_m\) of \(W\), define
\[
 G_{ij}=\gcd\big(E,(f_i-f_j)(w_1),\ldots,(f_i-f_j)(w_m)\big)
\]
with monic normalization. Its roots are exactly the external points where this pair is forced equal. All these factors are squarefree. In particular if \(R=B+1\), the criterion is equivalent to
\[
 E\nmid \prod_{i<j}G_{ij}.
\]
Thus one may choose a different combination of deformations for each pair when certifying absence of a covering. This is stronger than seeking one nonvanishing Vandermonde for a prescribed original center. The Lean theorem proves the necessary divisibility for any family of polynomials containing the forced roots, so Bézout certificates can be substituted without explicit gcd computation. At sponsor budgets \(B=\lfloor q/2^{128}\rfloor\), \(q<2^{256}\), even ordered unequal pairs fit the field since \(B(B+1)\le B2^{128}\le q\).

If \(R>B+1\) and the point is safe, every \(z\) has at most \(B\) classes. At least \(R-B\) forced pairs occur there. Consequently
\[
 E^{R-B}\mid \prod_{i<j}G_{ij}.
\]
In particular \(\sum_{i<j}\deg G_{ij}<(R-B)(q-n)\) suffices for failure. At \(R=B+1\), average degree at most two suffices for every sponsor field with \(B\ge n\) and \(B+1<2^{128}\), provided \(B(2^{128}-B-1)>n\). This last explicit inequality is needed for this two-root estimate. A maximum of one root per pair suffices throughout the large-field range without this qualification.

### Simultaneous degree budget

For a finite field of size $q<2^{256}$ at $B=\lfloor q/2^{128}\rfloor$,
`simultaneous_budget` gives the following necessary condition under
MCA safety. For each pair choose any nonzero polynomial $G_{ij}$
vanishing on the forced external roots of that pair, and any set
$T_{ij}$ of physical sites where that same polynomial vanishes. Then
$$
 (q-n)(R-B)_++\sum_{i<j}|T_{ij}| \le \sum_{i<j}\deg G_{ij}.
$$
At each external point orient the forced pairs by the ordering of the
labels. If fewer than $R-B$ distinct second endpoints occur, deleting
them leaves $B+1$ labels without a forced pair, contradicting safety.
Double counting and the ordinary polynomial root bound give the formula.

## A rank and resultant test on the original grid

Form a matrix \(C\) on the coordinates of \(D\). For each support \(S_i\) choose \(k+1\) basis sites \(T_i\). For every \(x\in S_i\setminus T_i\) insert the row \(e_x-\ell_i(x)\), where \(\ell_i(X)\) is the vector of the \(k+1\) Lagrange basis polynomials on \(T_i\), extended by zero on all other coordinates. Then \(W\simeq\ker C\), with \(f_i=\ell_i(X)y\). Forced equality at \(z\) is precisely
\[
 \ell_i(z)-\ell_j(z)\in\operatorname{rowspan} C.
\]
All support constraints enter this single test. For \(a_{ij}=|S_i\cap S_j|\) and \(s_{ij}=\dim V_{ij}>0\),
\[
 \deg G_{ij}\le k+1-a_{ij}-s_{ij}.
\]
Lean checks the combined inequality for positive pair ranks. The theorem `short_image` cancels the top \(s_{ij}-1\) coefficients in each image independently to find a nonzero polynomial of degree at most \(k+1-s_{ij}\). The theorem `rank_budget` applies the simultaneous count to these polynomials, giving
\[
 (q-n)(R-B)_+ + \sum_{i<j} a_{ij} + \sum_{i<j} s_{ij}
 \le (k+1)\binom{R}{2}.
\]
The [locator-dimension](mca-locator-dimension.md) and [syzygy](mca-syzygy.md) arguments give different written constraints already at \(R=B+1\).

The individual gcd estimate follows directly as well. All polynomials in the image are divisible by the common-site locator and by \(G_{ij}\). These polynomials are coprime and the resulting quotient dimension is at most \(k+1-a_{ij}-\deg G_{ij}\). If \(s_{ij}=0\), the original distinct list condition fails for this pair. An ordinary degree-below-\(k\) list gives two independent differences in \(W\), from the original family and its simultaneous multiple by \(X\). Thus the rank test recovers the ordinary pair-root bound and gains one unit for each additional independent difference. The gcd test can save much more. In particular two deformations whose differences after removing the common-site locator have nonzero resultant suffice to eliminate this pair. Their choice may vary from pair to pair.

One direct sufficient support condition is that for every pair there is a site in one of its supports and outside the other at which an arbitrary unit center perturbation belongs to \(\ker C\). At an external point every Lagrange basis value is nonzero, so the perturbation separates that pair. For example this recovers exact transfer for arbitrary distinct size-\(k+1\) supports, without a root-count loss.

## Full-fibre application

Suppose \(Y=X^h\) is constant on each of \(s\) disjoint full size-\(h\) fibres and their values are distinct. Let \(k=jh\). For each \((j+1)\)-subset of the quotient labels take the corresponding union of fibres. For an arbitrary function on the quotient, interpolate independently on each chosen subset by degree at most \(j\) and substitute \(Y=X^h\). This gives a linear subspace of compatible tuples. At any physical external \(z\), its \(h\)-th power cannot equal a quotient label, since all \(h\) roots are already in the domain. All Lagrange coefficients on the chosen subset are nonzero. Distinct subsets therefore give distinct linear forms. For \(\binom{s}{j+1}>B\) and \(\binom{B+1}{2}\le q\), every such grid admits a bad count exceeding \(B\) at \((j+1)h\) agreements. This removes the need for a DEEP collision margin for this class of unrestricted interpolation families. The stronger padded constructions can target more sites by reserving partial fibres.

## Actual finite improvement

In \(F=\mathbb F_{17}\), \(D=\{0,\ldots,13\}\), \(k=5\), \(t=7\), choose
\[
 y=(0,0,0,0,0,2,12,4,0,11,12,12,16,13).
\]
The **entire** degree-below-five closed list has five members. Its projective images have sizes
\[
 (4,3,2,3,4,4,4,3,3,4,3,3,4,4,4,4,4,4)
\]
in the order \(0,\ldots,16,\infty\). No evaluation yields five labels. Retain each exact seven-hit support. The compatible degree-at-most-five family in `probe_forced_vandermonde.py` has center
\[
 (10,9,2,0,13,5,13,2,10,8,12,10,11,2).
\]
Together the original and new tuples have no common pair collision at **any** external finite point. At \(z=14\) the new tuple alone gives five bad labels \(15,3,16,10,11\), crossing \(\lfloor17/4\rfloor=4\). The verifier enumerates all five-site interpolations to check exhaustiveness and verifies the actual folded representatives and nonrepresentability of the direction. This distinguishes the two image bounds. Other constructions may also give failure at this radius.

## Remaining limitation

The full support family could have \(W\) consisting only of common codeword translations and the two ordinary multiples \(f,Xf\). In that case the gcd condition keeps all ordinary external collisions. More generally the bound does not show that every list of budget plus one has a pairwise gcd product missing some external point. It therefore does not remove the full 256-bit transfer loss in general.

## A full-rank obstruction and how one exchange avoids it

On the same domain and at the same dimensions use the new center
\[
 y=(0,0,0,0,0,4,16,2,8,10,6,13,15,15).
\]
The whole degree-below-five list consists of **six** rows, all with exactly seven hits. In the order of `probe_forced_vandermonde.py` their supports are
\[
\begin{array}{l}
 2,4,5,8,11,12,13\\
 0,1,2,4,5,6,8\\
 1,4,6,7,8,11,13\\
 0,3,5,10,11,12,13\\
 0,2,6,7,8,9,12\\
 1,2,3,6,8,10,12 .
\end{array}
\]
The original projective image sizes, in the same order of abscissas as above, are
\[
 (4,4,3,5,4,4,3,5,2,5,5,4,3,4,5,5,5,4).
\]
Here there is **no** compatible degree-at-most-five deformation on those marks yielding six labels at any projective point. Indeed on each seven-set \(S\), degree at most five means precisely that the inner product with the row \((1/Z'_S(x))_{x\in S}\), padded by zeros, is zero. This is the leading coefficient in six-degree interpolation. The six check rows have rank six. The six monomials through degree five, together with \(y,Xy\), are independent in their kernel. Those eight vectors exhaust it. Consequently all compatible tuples have candidate polynomials
\[
 g_i(X)=b(X)+(cX+d)f_i(X),\qquad \deg b\le5,
\]
by uniqueness of interpolation at the marked sites. At a finite point the new image is an affine image of the old one. At infinity it is also an affine image, using the original coefficient at degree four and the new coefficient at degree five. The loss therefore persists after **all** compatible center changes. This obstruction concerns a fixed family of marks.

Now permit a common pivot \(a\in D\). For each row missing it, replace any one hit by \(a\). Other rows keep their marks. The new system is automatically compatible with the simultaneous tuple \(((X-a)y,((X-a)f_i)_i)\), of degree at most \(k\). Its center kernel may contain other directions. For the example set \(a=0\) and replace the least hit of each missing row, namely in rows 1, 3 and 6. The new compatible center
\[
 (4,3,10,12,3,12,15,13,16,8,0,11,6,0)
\]
lies outside the old kernel. With the new degree-at-most-five candidates in the verifier, \(z=14\) yields the six bad scalars \(9,0,15,8,14,5\). They exceed \(\lfloor17/3\rfloor=5\). The verifier checks exhaustiveness of both original lists by interpolating every five-set, the two ranks by elimination modulo 17, and folded agreement and impossibility of direction agreement by independent interpolation.

Thus a safe point must obey the product divisibility condition on the original marks **and on every common-site exchange**. The second example proves the latter family can be strictly stronger. Its field and length are auxiliary, not sponsor parameters.

See also [rigidity near the counting limit](mca-near-rigidity.md).
