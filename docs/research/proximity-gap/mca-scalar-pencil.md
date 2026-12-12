# Scalar pencils at the pair ceiling

The four-rate tests here use uniform lower bounds on hits. See [the BLS half-rate tests](mca-bls-half-pencil.md) for sharper field-specific assumptions and the distinction between failure bounds and fixed test radii.

The near-rigidity theorem applies to scalar inputs. Here is an exact dimension description in its rigid alternative and a separate numerical constraint that does not need rigidity. The [integer check](../../../scripts/probes/probe_mca_scalar_pencil.py) covers the four rates. All dimensions are over the coefficient field.

## Removing all common projective roots

Let \(f_1,\ldots,f_R\) be distinct polynomials of degree at most \(d=k-1\) with at least \(t>k\) hits apiece to \(y\), and \(R\ge2\). Define
\[
 H=\gcd_i(f_i-f_1),\qquad P_i=(f_i-f_1)/H,\qquad r=\max_i\deg P_i.
\]
The monic gcd is taken over the polynomial ring and \(P_1=0\). Since \(\gcd_i P_i=1\), the \(P_i\) are not all equal at any finite abscissa, even over an extension field. They are not all equal at infinity when homogenized to degree \(r\). The simultaneous homogeneous gcd of all original differences has degree \(d-r\), consisting of \(H\) plus \(d-r-\deg H\) copies of infinity.

Let \(T\) be the common true hits of *every* row, and \(Z\) the sites hit by no row. Set
\[
 \beta=|T|,\qquad \gamma=|Z|,\qquad u=d-r-\beta .
\]
Then \(T\) is exactly the set of zeros of \(H\) on the domain where \(y=f_1\). Thus \(u\ge0\) counts all remaining homogeneous common-root degree, including excess multiplicities, common physical roots where the center misses, roots at infinity, and nonphysical factors of any degree. Every row has at least \(t-\beta\) hits to a common center for the primitive parameters \(P_i\) on \(D\setminus(T\cup Z)\), since division by \(H\) is valid there.

Multiply those parameters and the new center by the locator \(Z_T\), assigning zero at \(T\) and arbitrary center values at \(Z\). This gives degree at most \(r+\beta=d-u\) on the full grid with at least \(t\) hits per row. Every finite external point has the same evaluation coincidences as the primitive parameters because the multiplier is nonzero there. Let
\[
 J(R,m,v)=m\binom{\lfloor Rv/m\rfloor}{2}+(Rv\bmod m)\lfloor Rv/m\rfloor.
\]
If MCA is safe then
\[
 (R-B)(q-n)\le r\binom R2-J(R,n-\beta-\gamma,t-\beta).\tag{1}
\]
Indeed the primitive differences have at most \(r\) roots, and the reduced marked sites already consume at least the indicated number, summed over all pairs. Every external point consumes at least \(R-B\) additional pair coincidences by the DEEP construction. This proof does not use a collinearity assumption.

A strengthening replaces \(q-n\) on the left by \(q+1-n+\beta+\gamma\). At sites in \(Z\) use a one-point spike on the restored degree-below-\(k\) family. At \(a\in T\) use the multiplier \(Z_{T\setminus\{a\}}\) and spike at \(a\), so all the other common hits remain free and the spike restores the last one. For either spike use the center zero at that site and direction \(-1\) there, zero elsewhere, with the negative candidate value as label. A representative of the direction on the matched support would have at least \(t-1\ge k\) zeros and a nonzero value. At infinity use the monic multiplier \(X^{k-r-\beta}Z_T\), mapping every candidate to degree at most \(k\), and subtract its degree-\(k\) coefficient times \(X^k\). The leading labels are exactly the primitive degree-\(r\) coefficients. Each pair has at most \(r\) projective coincidences. The numerical checks below use just the weaker (1).

## Exact dimension and a pivot

Take all true hits as the original marks, or any marks individually containing all of \(T\) and meeting the hit threshold. For an arbitrary collection of marks \(S'_i\) of size at least \(t\), put
\[
 T'=\{x:\exists i,j,\ x\in S'_i\cap S'_j,\quad P_i(x)\ne P_j(x)\}.
\]
Assume all compatible degree-at-most-\(k\) candidate tuples lie on an affine line with the original family, in the sense of the near-rigidity theorem. Then **all** such tuples are exactly
\[
 g_i=g_1+C P_i,\qquad \deg g_1\le k,\quad \deg C\le k-r,\quad Z_{T'}\mid C.\tag{2}
\]
To see this, collinearity first gives \(g_i-g_1=C P_i\) for a rational function \(C\). A polynomial Bézout combination of the \(P_i\) gives one and hence \(C\) is polynomial. One parameter has degree \(r\), forcing the degree bound. A simultaneous center exists precisely when marked values at each site coincide, which is exactly the stated divisibility. Conversely every such tuple has a center obtained site by site.

The dimension modulo common polynomial translations is therefore \(\max(0,k-r+1-|T'|)\). For the center space itself add \(k+1\) and the number of unmarked sites, since each individual interpolant is unique on its marks. On the original marks \(T'=T\) by primitivity. The candidate dimension modulo translations is **\(u+2\)** and on full hit supports the center dimension is **\(k+3+u+\gamma\)**.

If all marks contain the same new pivot \(a\), primitivity forces \(C(a)=0\). In a common-site exchange one has \(a\in T'\subseteq T\cup\{a\}\) since away from the pivot no new incidences were introduced. For a fresh pivot outside \(T\), if every removal avoids \(T\), the new exceptional set is exactly \(T\cup\{a\}\). Such removals are possible since \(t>k>\beta\). The candidate dimension modulo translations then falls by exactly one to **\(u+1\)**. This statement concerns candidates, since a removal could create a newly unmarked coordinate of the center.

## Joint cost of wasted roots, common hits and empty columns

Use the four rows and notation of [the rigidity theorem](mca-near-rigidity.md), at the last pair allowance \(R=B+g\), and let \(s=t_0/n\). In (1) we can replace \(t\) by \(t_0\). The slack \(\Lambda_0=d\binom R2-J(R,n,t_0)-g(q-n)\) is strictly below \(q-n\). The cost in (1) relative to this slack is
\[
 (u+\beta)\binom R2+J(R,n-\beta-\gamma,t_0-\beta)-J(R,n,t_0).
\]
Using the exact integer remainder in the balanced variance, this is at least
\[
 u\binom R2+\frac{R^2}{2}\left[\beta(1-s)^2+\gamma s^2+
 \frac{(\beta(1-s)-\gamma s)^2}{n-\beta-\gamma}\right]-\frac n8 .
\]
The bracket is simply \(\beta+(t_0-\beta)^2/(n-\beta-\gamma)-t_0^2/n\). Since \(q<4R(R-1)\), a necessary condition is
\[
 \boxed{u+\beta(1-s)^2+\gamma s^2<8.}
\]
This restricts an actual scalar list regardless of all choices of deformations. Combining with rigidity, the candidate dimension modulo translations is at most nine before a fresh pivot and at most eight afterward.

| Rate | All fields \(\beta\) cap | All fields \(\gamma\) cap | BLS \(u\) cap | BLS \(\beta\) cap | BLS \(\gamma\) cap |
|---|---:|---:|---:|---:|---:|
| 1/2 | 34 | 30 | 2 | 8 | 7 |
| 1/4 | 14 | 116 | 4 | 8 | 63 |
| 1/8 | 10 | 427 | 1 | 2 | 85 |
| 1/16 | 9 | 1711 | 3 | 3 | 704 |

Here “all fields” refers to \(2^{254}\le q<2^{256}\). The BLS columns use (1) directly. The cost cannot decrease when increasing \(\gamma\), by allowing fewer available columns for the same marks. It cannot decrease when increasing \(\beta\), since appending a column with \(R\) hits to the reduced optimum gives a feasible occupancy vector for the previous minimum at cost \(\binom R2\). Thus the one-parameter caps from the checker remain necessary with other parameters nonzero. Equality in one column need not be compatible with equality in the others.

At the last allowance one actually has no freedom to add a further word, so the entire size-\(R\) list has to satisfy these restrictions. The generic-looking case \(u=\beta=\gamma=0\) is still open. There the original candidates have exactly two degrees of freedom modulo translations, and every fresh pivot retaining all common sites leaves just the canonical multiplier up to scale.

## Excluded shells after primitive reduction

Suppose a safe point has a scalar list of the last allowed size \(R=B+g\). No center can have \(R+1\) scalar words at threshold \(t\), by the ordinary pair estimate. On \(D\setminus(T\cup Z)\) set \(y_*=(y-f_1)/H\). Then the entire primitive list at degree at most \(r\) is exactly the \(P_i\) even if its agreement requirement is reduced from \(t-\beta\) to
\[
 t-\beta-\gamma-u.
\]
Indeed, for an additional polynomial \(P\) choose up to \(u\) of its misses on the reduced domain to bring its hits up to \(t-\beta-\gamma\). This is possible since \(n\ge t\). Multiply every polynomial and the reduced center by the locator of those chosen sites times \(Z_T\). The multiplier has degree at most \(u+\beta=d-r\), retaining distinct polynomials of degree at most \(d\). Put center zero on \(T\), and on \(Z\) set it to the new value of the additional polynomial. The old candidates keep at least \(t\) hits each and the additional one reaches \(t\) too, contradicting maximality.

There is also a further integer check independent of \(u,\beta,\gamma\). Whenever
\[
 d\binom{R+1}2-J(R+1,n-1,t_0-1)<(g+1)(q+2-n),
\]
no original outsider of degree at most \(d\) can have even \(t-1\) hits. Deleting one miss would create a list of \(R+1\) at the same integer error count on the puncture, contrary to the projective puncture transfer. Equivalently the primitive conclusion above improves by one further hit. Use the same construction to produce an outsider with \(t-1\) hits while retaining all \(R\) original members at \(t\). At BLS this check passes at rates one half, one eighth and one sixteenth. At one quarter the displayed inequality does not hold.

## Keeping old roots when a single outsider is tested

There is a stronger check that also works at BLS one quarter. Write \(R=B+g\), \(N=q-n\), and
\[
 \Lambda_0=d\binom R2-J(R,n,t_0)-gN .
\]
At every external \(z\), the original evaluation image has size at most \(B\). The number of external points where it has size strictly below \(B\) is at most \(\Lambda_0\), since every such point costs one additional colliding pair. Thus at least \(N-\Lambda_0\) external points have **exactly** \(B\) original labels.

Suppose there is an outsider \(h\), degree at most \(d\), with \(t-1\) hits. Choose any of its misses \(a\in D\), and multiply the original rows, center and outsider by \(X-a\). All now reach \(t\) hits with degree at most \(k\). At every external point the original image size is unchanged. Where the original image is full, the outsider must coincide with one original value, or their simultaneous DEEP transfer violates safety. This is possible at at most \(dR\) external points in total. In particular the missing site still contributes to the root costs of the **original** differences. Equivalently, counting all \(R+1\) rows with their original hits loses just one mark in total. Writing \(b'=\lfloor((R+1)t_0-1)/n\rfloor\), the sufficient exclusion criterion is
\[
 d\binom{R+1}2-J(R+1,n,t_0)+b'<(g+1)N.
\]
This version deducts the outsider's shared hits as well.

More generally fix any nonzero affine polynomial \(A\), constant allowed, and any polynomial \(P\) of degree at most \(k\) matching the center \(Ay\) at \(t\) sites. If \(P\ne Af_i\) for all \(i\), each difference has at most \(k\) roots. All but possibly one full-image point preserve the image size under multiplication by \(A\). Consequently
\[
 N-\Lambda_0>kR+1\quad\Longrightarrow\quad
 \{P:\deg P\le k,\ \#\{x:P(x)=A(x)y(x)\}\ge t\}
 =\{Af_i:1\le i\le R\}.
\]
The checker uses the following alternative criterion.
\[
 d\binom{R+1}2-J(R+1,n,t_0)+ R + (g+1)<(g+1)N .
\]
For this latter formula count collisions outside \(D\) and the possible root of \(A\). Original pairs there are charged using \(f_i-f_j\), new pairs using \(P-Af_i\), and the physical shared marks are deducted using the original rows' marks and the new row's matches to \(Ay\). At a physical root of \(A\), a shared mark for a new pair still forces \(P-Af_i=0\) there. This proves the formula. The implication rules out all additional degree-at-most-\(k\) polynomials at the unmodified center and all additional rational approximants with a single affine denominator. Taking \(P=Ah\) at a miss of \(h\) also excludes the adjacent shell. Both sharper checks pass in every BLS row of `probe_mca_scalar_pencil.py`, so the primitive shell exclusion improves by one hit in **all four** of those rows.

Finally at BLS the stronger direct inequality \(N-\Lambda_0>kR+8\) holds in every row. On the reduced domain and center \(y_*\) above, take any nonzero polynomial \(V\) of degree at most \(u+1\). A polynomial \(P\) of degree at most \(k-\beta\) that agrees with \(V y_*\) on at least \(t-\beta-\gamma\) sites must equal \(VP_i\) for some \(i\). In fact lift the original parameters by \(Z_TV\) and the new polynomial by \(Z_T\). At the empty sites set the center to the new lifted polynomial. All rows then qualify at degree at most \(k\). On any external point where the original image was full, the new image is full too except possibly at a zero of \(V\). This follows because at an external root of \(H\) the original image has size one, strictly below \(B\) here. Since \(\deg V\le8\), an extra row would require more than \(kR\) coincidences, a contradiction. Thus this primitive statement rules out rational outsiders even with several prescribed poles whenever the unused common degree is positive.

## Counting excess hits as well
For the full true supports let \(M=\sum_i |S_i|=Rt_0+\Delta\) and define \(J_*(m,v)=m\binom{\lfloor v/m\rfloor}2+(v\bmod m)\lfloor v/m\rfloor\) for a **total** mark count \(v\). The exact joint necessary inequality strengthens (1) to
\[
 (u+\beta)\binom R2 + J_*(n-\beta-\gamma,M-R\beta)-J_*(n,Rt_0)\le\Lambda_0 .
\]
This follows by using every retained true hit. Dropping the common-root and empty-column costs can only weaken the test by the same column-appending argument. At the BLS last allowance the means \(\Delta/R\) in the four rows are at most **2.008, 8.345, 5.872, 24.097** respectively, rounding the exact maxima upward. Thus a full list at this size already forces failure if its required agreement count is at least \(t_0+3,t_0+9,t_0+6,t_0+25\), respectively. More surplus in some rows leaves less room for the others.

See [the BLS half-rate case](mca-bls-half-pencil.md) for the sharper agreement counts.
