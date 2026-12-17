# Multiplication relations and exact-budget transfer

This written test concerns a scalar list at one more than the MCA budget. It uses arbitrary injective sites. The locator recurrence is from [the dimension argument](mca-locator-dimension.md). All arithmetic below is reproduced by [the rank verifier](../../../scripts/probes/probe_mca_syzygy.py).

Let \(D\subset F\) have size \(n\) over a field of size \(q\), with \(k<t\le n\), \(k\ge1\). Put \(d=k-1\), \(e=n-t\), \(\ell=t-k\), \(h=t-d\). Take \(R\ge2\) distinct scalar polynomials \(f_i\) of degree at most \(d\) agreeing with the same word \(y\) on marked subsets \(S_i\) of size \(t\), allowing extra hits. The monic complementary locators \(L_i=\prod_{x\in D\setminus S_i}(X-x)\) are distinct by interpolation. Consider
\[
 A=\operatorname{span}\{L_i\},\quad
 K=\ker\big(A\otimes F[X]_{<\ell}\xrightarrow{\rm multiply}F[X]_{<n-k}\big),
 \qquad r=\dim K.
\]
Write elements of \(K\) as tuples \((g_0,\ldots,g_{\ell-1})\) with \(g_j\in A\) and \(\sum X^jg_j=0\). Write \(V\subset A\) for the span of all entries of all tuples and \(v=\dim V\).

## A large kernel even without safety

Define \(C_0=1\). For \(j\ge1\) put
\[
 C_j=\min\left\{1+\left\lceil t C_{j-1}/h\right\rceil,
 C_{j-1}+\left\lceil t C_{j-1}/(j\ell-r)\right\rceil\right\},
\]
omitting the second term for \(j\ell\le r\). Then
\[
 R\le C_{\lfloor(n-k+r)/\ell\rfloor-1}.
\]

Indeed any subfamily of affine dimension \(j\) spans a linear space of dimension \(j+1\) by monicity. If it has \(c\) common marked errors then all products of its span by polynomials of degree below \(\ell\) vanish at those errors. Thus \((j+1)\ell-r\le n-k-c\), giving both the dimension cap and \(e-c\ge j\ell-r\).

Induct on \(j\). The singleton case is immediate. Given \(M\) points, remove the \(c\) common error columns. Each remaining column has at most \(C_{j-1}\) errors by a proper hyperplane cut. Thus \(M(e-c)\le(n-c)C_{j-1}\), giving the second bound when applicable. For the first bound count pairs of hits. The sum of squared hit occupancies is at least \(M^2 t^2/(n-c)\) and at most \(M^2 d+Mh\). Hence
\[
 h(M-1)\le Mt(e-c)/(n-c)\le t C_{j-1}.
\]
Both recurrence terms are nondecreasing in the previous bound, and \(C_j\ge C_{j-1}\). The resulting final bound is nondecreasing in \(r\), permitting exact binary search.

## A support test for producing all the bad scalars

Suppose \(R<q\) and \(\binom R2<q\). For a word \(w\) define
\[
 T_w(L)_j=\sum_{x\in D} x^jw(x)L(x)/Z_D'(x),\qquad
 Z_D=\prod_{x\in D}(X-x),\qquad 0\le j<\ell.
\]
For \(L_i\), this is the usual check vector on \(S_i\) for degree below \(k\). Indeed \(Z_D'=L_i Z_{S_i}'\) on those sites, and the check rows annihilate the code by Lagrange interpolation and have full rank by Vandermonde independence.

For nonzero \(s\in F^\ell\) let \(U_s=\{\sum s_jg_j:g\in K\}\). Every linear form \(b\) on \(A\) annihilating \(U_s\) is realizable by a word \(w\) with \(T_w(L)=b(L)s\) throughout \(A\). The functional \((g_j)\mapsto\sum s_j b(g_j)\) kills the kernel of multiplication and so descends to the product image. Extend it to all polynomials of degree below \(n-k\). Evaluation on \(D\) is injective there, so a weighted sum of evaluations represents it. Absorb the factors \(Z_D'\) into the word.

If \(U_s\) meets every plane \(\operatorname{span}(L_i,L_j)\), \(i\ne j\), only in zero, choose a form \(b\) on \(A/U_s\) nonvanishing on all the locators. This excludes at most \(R\) proper hyperplanes. Choose a second form \(a\) on the same quotient making all ratios \(-a(L_i)/b(L_i)\) distinct. This excludes at most \(\binom R2\) proper hyperplanes by independence of each pair modulo \(U_s\). Realizing \(a,b\) by two words produces \(R\) bad scalars. Each combination has zero check vector on its marked sites, whereas the second word has nonzero check vector there, excluding a joint explanation.

Consequently, in the absence of such a failure, for every \(z\in F\setminus D\) take \(s=(1,z,\ldots,z^{\ell-1})\). Then \(U_s\subset V\) lies in the kernel of evaluation at \(z\) by the polynomial relation. Some plane must meet it nontrivially, and therefore
\[
 L_j(z)L_i-L_i(z)L_j\in U_s.
\]
Indeed evaluation on the plane has one-dimensional kernel. **Both coefficients are nonzero** because every root of each locator belongs to \(D\). Thus \(L_j\in V+F L_i\) and \(L_i\in V+F L_j\), even if one locator already belongs to \(V\).

Furthermore \(f_i(z)=f_j(z)\). For a polynomial interpolant \(Y\) of \(y\) let \(H(L)\) be the remainder of \(YL\) modulo \(Z_D\). Then \(H(L_i)=L_if_i\) by evaluation and degree, so \(H(A)\) has degree at most \(e+d\). For each tuple in \(K\), \(\sum X^jH(g_j)\) vanishes on \(D\) and has degree at most \(\ell-1+e+d=n-2\), hence vanishes identically. Thus \(L\mapsto H(L)(z)\) kills \(U_s\), proving the assertion.

## Counting only eligible pairs

Partition the locators by the projective class of their images in \(A/V\), with the zero image forming a separate class. Only pairs within a class can obstruct a point \(z\). Each class lies in the monic slice of \(V+F L_i\), of affine dimension at most \(v\). Its size is at most \(M_v\), where \(M_0=1\) and \(M_j=1+\lceil tM_{j-1}/h\rceil\) by the first recurrence alone.

For a class of size \(m\), every unordered pair can obstruct at most \(d-|S_i\cap S_j|\) external points by the degree bound. By Cauchy on its hit occupancies, twice the sum of these allowances is at most
\[
 (d-t^2/n)m^2+hm.
\]
Summing, a necessary condition for absence of the failure is
\[
 2n(q-n)\le R\left((dn-t^2)M_v+nh\right)
 \quad\text{when }dn\ge t^2.
\]
For negative coefficient use \(1\) in place of \(M_v\). This argument proves same-budget transfer if the displayed inequality fails. The construction allows arbitrary positive width by repeating scalar words. For an interleaved list first project to scalars preserving distinctness, avoiding at most \(\binom R2\) proper hyperplanes. All marked sites survive this projection.

## BLS tests

Use the BLS scalar field, \(n=2^{30}\), \(R=\lfloor q/2^{128}\rfloor+1\), and the same four agreements as in the dimension argument.

| Rate | \(t\) | Minimum \(r\) for a list | Minimum \(v\) if MCA safe |
|---|---:|---:|---:|
| 1/2 | 553650416 | 221257129 | 21 |
| 1/4 | 281018368 | 167491052 | 23 |
| 1/8 | 146800640 | 286888644 | 29 |
| 1/16 | 73400320 | 121763804 | 30 |

These are necessary conditions for each choice of marks. They do not bound the kernel or its support from above in the unrestricted case, and so do not settle transfer at these primes.
