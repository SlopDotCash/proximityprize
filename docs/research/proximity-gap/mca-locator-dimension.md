# Algebraic degree and dimension at budget plus one

This written argument applies to the first list size exceeding the budget. It needs no saturation, support balance, or splitting of the differences. It gives separate lower bounds on the complexity of a coefficient family and on that of a family of error locators. See the [dimension verifier](../../../scripts/probes/probe_mca_locator_dimension.py) for exact arithmetic. The affine pair recurrence is related to the existing shortened argument in [saturated pencils](saturated-list-pencils.md). The locator and noncollinear arguments below are for actual MCA witnesses.

## The four point sets

On any injective grid of size \(n\) let \(d=k-1\), \(t>k\), \(e=n-t\), \(h=t-d\), \(a=e/h\), \(b=t/h\). Use an algebraic closure to discuss dimensions and degrees. For a scalar list use distinct degree-at-most-\(d\) candidates \(f_i\), each with exactly \(t\) marked hits to a common center. For a received pair \(u,v\) take one witness \((\gamma_i,f_i)\) for each of its distinct bad scalars and mark exactly \(t\) hits to \(u+\gamma_i v\) retaining failure of joint explanation. Such a choice exists. A joint explanation on the hit set exists exactly when \(v\) is represented there. Interpolate \(v\) on any \(k\) hits and retain one further hit where that interpolant is wrong, before filling up to \(t\).

Let \(S_i\) denote the marked set and let \(L_i\) be the monic polynomial of degree \(e\) with roots exactly the complementary sites. These are distinct even for MCA, since two different scalars on the same marked set would give a joint pair there. We consider four affine point sets.

1. Scalar coefficients, the coefficient vector of \(f_i\).
2. Scalar locators, the coefficient vector of \(L_i\) below its leading one.
3. MCA coefficients, the scalar and the coefficients of \(f_i\) together.
4. MCA locators, again the nonleading coefficients of \(L_i\).

Each coefficient hit is an affine hyperplane condition. In the locator models each marked **error** is an affine hyperplane condition. If an irreducible coefficient variety of dimension \(j\ge1\) identically satisfies \(c\) hit conditions, then \(c\le k-j\) for scalar coefficients by Vandermonde independence. For MCA coefficients and \(j\ge2\), \(c\le k+1-j\) by the same argument. For locator varieties \(c\le e-j\) common marked errors. These bounds apply to sites constant on the entire variety. Additional sites may happen to be constant on a finite sample.

## Why lifted lines are inexpensive for locators

A collinear subfamily of two or more MCA coefficient points has \(f_i=A+\gamma_i C\). A witness must have at least one marked site outside the common locus \(u=A,v=C\), or that witness would have a joint explanation. This private hit is not a hit of any other member of the line, by comparing two distinct scalars. Therefore all locators of the line are linearly independent, since evaluation at the private sites gives a diagonal matrix with nonzero diagonal. Also, if the common locus has size \(c\), the line contains at most \((n-c)/\max(1,t-c)\le e+1\) points.

For a locator variety of dimension \(j\) and degree \(D\), any such line contributes at most \((j+1)D\) points. A direct proof avoids any nondegeneracy assumption on the variety. For an irreducible component containing such points use the private-site hyperplane of one of them. This proper cut contains all the others and has components of total degree at most \(D\) and dimension at most \(j-1\). Induction gives \(1+jD\le(j+1)D\). Dimension zero is immediate. Sum over components for a reducible cover. In particular this removes the cost of budgeting an entire \(e+1\)-label line inside a low-degree locator curve.

Three noncollinear MCA coefficient points share at most \(d\) marked hits. At their common hits, the two polynomial slopes through one of the three points equal the received word \(v\). Those slopes are different polynomials of degree at most \(d\). If a locator variety carrying these points has \(c\) common error sites, then the union of the three error sets has size at most \(3e-2c\) and at least \(n-d\). Thus \(c\le e-h/2\).

## Recurrence on irreducible components

For each model start with \(L_0=1\). The claim is that every degree-\(D\) variety of dimension at most \(j\) contains at most \(D L_j\) of the corresponding points. Count degree by summing over components of all dimensions. It suffices to prove the bound on an irreducible component of degree \(D\), dimension \(j\), carrying \(M\) points. Put \(x=M/D\), \(L=L_{j-1}\). We may assume \(M>0\).

Let \(c\) count the identically marked sites defined above. Remove them. Write \(m=n-c\). On the coefficient side the remaining number of hits per row is \(w=t-c\) with pair or noncollinear triple bound \(d'=d-c\). On the locator side it is \(w=t\) and \(d'=d\). In either case \(w-d'=h\). For MCA coefficient curves with \(c\ge k\) all points are collinear, since common interpolation at \(k\) sites determines the polynomial affinely in the scalar. The line bound covers this case.

Each remaining marked incidence cuts the variety properly by a hyperplane. Ordinary projective Bézout on its closure bounds the sum of the child degrees by \(D\), so a site contributes at most \(DL\) points. Thus
\[
 xw\le mL\quad\text{for coefficients},\qquad x(m-w)\le mL\quad\text{for locators}.
\]
The direct bounds from \(c\) are \(x\le(1+a)L\) for coefficients outside the line case, and \(x\le(1+2b)L\) for MCA locators outside the collinear case. The latter also holds in the collinear case whenever \(j+1\le(1+2b)L\), as in the recurrence below.

For scalars the remaining column occupancies have mean \(Mw/m\). Counting their squared sum by pairs gives
\[
 w^2/m\le d'+h/M .
\]
For coefficients, substitution of \(w/m\le L/x\) in \(w-w^2/m=e w/m\) gives \(x\le1+aL\). For locators use \((m-w)/m\le L/x\) and \(w=t\) to get \(x\le1+bL\). With the explicit dimension bound one may further take the minimum with \(L(n-k+j)/(t-k+j)\) for scalar coefficients and \(L(t+j)/j\) for scalar locators.

For MCA count ordered triples instead. If every coefficient line has at most \(l\) points in this subfamily, at most \(M^2+M(M-1)l\) triples are collinear or repeated: take coincident first two indices separately and otherwise choose the third on the determined line. Each such triple costs at most \(w\) hits. By convexity of the cube the result is
\[
 w^3/m^2\le d'+h(1+l)/M\le d'+hK/x ,
\]
with \(K=e+2\) for coefficients and \(K=j+2\) for locators. The two substitutions are now
\[
 x^2\le(K+aL)x+aL^2\quad\text{for MCA coefficients},
\]
since \(w-w^3/m^2=e(w/m)(1+w/m)\), and for \(x\ge L\),
\[
 x^2\le(K+2bL)x-bL^2\quad\text{for MCA locators},
\]
since \(w-w^3/m^2=t(2z-z^2)\) with \(z=(m-w)/m\le L/x\le1\). The latter quadratic is negative at \(x=L\), so its upper root also covers \(x<L\).

For the executable recurrence round each upper root upward to an integer and take the minimum with the direct bounds rounded upward. At dimension one the MCA coefficient direct bound is \(e+1\), which also covers the nonlinear case since \(1+a\le e+1\). In the MCA locator recurrence the inductive values are at least \(j+1\): both the upper root and \((1+2b)L\) exceed that number since \(b\ge1\) and the quadratic at \(K=j+2\) or at \(L\), whichever is larger, is negative. Thus the direct collinear case is included. These sequences are nondecreasing. Dropping the optional dimension refinements only weakens the bound.

## Consequences at budget plus one

Use the BLS scalar field and its budget \(B=\lfloor q/2^{128}\rfloor\), length \(2^{30}\). The agreement levels below are the ones used by the [written pole derivative construction](mca-pole-derivative.md) and the three padded lower-rate endpoints, plus one hit in each case. For the MCA test this bounds a hypothetical failure one integer step earlier. No assumption of safety is used. The following columns give necessary affine dimensions for a family of at least \(B+1\) points.

| Rate | t | Scalar coefficients | Scalar locators | MCA coefficients | MCA locators |
|---|---:|---:|---:|---:|---:|
| 1/2 | 553650416 | 26 | 26 | 21 | 22 |
| 1/4 | 281018368 | 22 | 29 | 18 | 24 |
| 1/8 | 146800640 | 21 | 36 | 17 | 29 |
| 1/16 | 73400320 | 18 | 36 | 15 | 29 |

For any dimension cap \(j\) the degree must be at least \(1+\lfloor B/L_j\rfloor\). Here are the dimension-three constants.

| Rate | Scalar coefficient \(L_3\) | Scalar locator \(L_3\) | MCA coefficient \(L_3\) | MCA locator \(L_3\) |
|---|---:|---:|---:|---:|
| 1/2 | 30780 | 37056 | 532428311151 | 287626 |
| 1/4 | 254080 | 11994 | 3246994771905 | 89917 |
| 1/8 | 407083 | 1786 | 5167799289500 | 13128 |
| 1/16 | 4045120 | 1786 | 25608734438242 | 13128 |

In particular a family of MCA locators of dimension at most three and total degree at most \(2^{108}\) is too small at all four points. The scalar claims apply to an arbitrary positive width after selecting \(B+1\) rows and projecting away the finitely many pairwise collision subspaces. The marked scalar supports survive projection, and the same locator bound applies to the original chosen marks. For the coefficient dimension claim, linear projection does not increase dimension or degree. MCA is scalar here and the scalar error equality for arbitrary positive widths can be used for the budget consequence.

## A necessary excess of locator rank over syndrome rank

This applies to actual MCA labels, not to an assumed interpolation parametrization. Put \(\ell=t-k\), let \(Z_D\) be the full domain locator, and for a word \(w\) define the linear map on degree-at-most-\(e\) polynomials by
\[
 T_w(L)_j=\sum_{x\in D}\frac{x^j w(x)L(x)}{Z_D'(x)},\qquad 0\le j<\ell .
\]
At a marked locator \(L_i\) the identity \(Z_D'=L_i Z_{S_i}'\) on \(S_i\) shows that this is precisely the check vector for degree-below-\(k\) interpolation on those sites. Hence
\[
 (T_u+\gamma_iT_v)L_i=0,\qquad T_v L_i\ne0.
\]
Let \(A\) be **any** linear space of polynomials of degree at most \(e\) containing all the marked locators. Write \(m=\dim A\) and let \(b_*\) be the generic rank of \((T_u+zT_v)|_A\). Here the symbol \(b_*\) is unrelated to the earlier ratio \(b\). For nonempty input \(b_*\ge1\). The following inequality is unconditional:
\[
 M\le b_*\big(1+L_{m-b_*}^{\rm MCA\ locator}\big).\tag{1}
\]

Indeed a nonzero maximal minor is a polynomial of degree at most \(b_*\). At most \(b_*\) labels lie outside its nonvanishing open set. If no marked label remains, (1) holds. Otherwise over this open set the projective kernel is a bundle of relative dimension \(m-b_*-1\). On the open region \(T_v L\ne0\) the locator determines the label by taking a ratio of two linear functions, so the closure of the projected family is irreducible of dimension \(j=m-b_*\).

Its projective degree is at most \(b_*\). Work over the algebraic closure and cut by \(j\) generic linear equations on the locator. The complementary-dimensional intersection avoids the boundary of the dense open image since the boundary has smaller dimension. In the remaining \(b_*\)-dimensional vector space the \(b_*\) independent rows of the selected minor give a square matrix pencil. Its determinant is not identically zero since the linear sections can in addition be made transverse to the kernel at a fixed regular label. The determinant has degree at most \(b_*\). At each intersection label its kernel is a line, since otherwise the open intersection contains infinitely many points. Equivalently each zero with kernel a line gives a projective point, and a generic slice meets the reduced irreducible image in its degree many distinct points. This proves the degree bound. Dehomogenizing by the leading coefficient of the locator preserves the affine bound. Applying the preceding locator recurrence proves (1).

In particular use \(A=\operatorname{span}\{L_i\}\). Then
\[
 b_*=\operatorname{rank}\{T_v L_i\}
\]
since at a generic parameter the columns are \((z-\gamma_i)T_vL_i\). As \(b_*\le\ell\), the four BLS tests imply the following bounds for every family of \(B+1\) witnessed labels, for **every** admissible choice of padding to \(t\) sites.

| Rate | \(\ell\) | Minimum \(\dim\operatorname{span}\{L_i\}-\operatorname{rank}\{T_v L_i\}\) |
|---|---:|---:|
| 1/2 | 16779504 | 18 |
| 1/4 | 12582912 | 19 |
| 1/8 | 12582912 | 23 |
| 1/16 | 6291456 | 24 |

For instance, at half rate generic kernel dimension at most seventeen confines the label count to at most 128770969758009946613217323046614872176, below the BLS budget. This test says more than a large ambient apolar kernel: the excess must persist in the linear span generated by the actual chosen locators.

## Low-degree sections and the remaining gap

A polynomial section from an affine parameter space of dimension \(j\), given by homogeneous locator coordinates of total degree at most \(D_0\) with common scalar factors allowed, has projective image closure of degree at most \(D_0^j\) for \(D_0\ge1\). One can intersect with generic hyperplanes in the target and reduce to a generically finite map by a generic affine linear slice of the parameter space. Ordinary Bézout bounds the resulting isolated preimages, while a base locus cannot add image points. Thus a single three-parameter section of degree at most \(2^{36}\) cannot supply \(B+1\) labels at any of the four BLS test points. Union bounds apply by summing the individual degree costs. For a curve in the parameter line, the simple bound is its parameter degree times the dimension-one locator cap.

These tests do not imply that actual over-budget locators lie on such a small section. Taking \(A\) to be the whole polynomial space gives \(m=e+1\). When the pencil has full row rank, \(m-b_*=e-\ell+1\) is enormous in the target range. Full row rank occurs already at one parameter whose actual error support has size between \(\ell\) and \(e\), by the factorization of the check matrix into the rectangular Vandermonde matrices on the error sites and an invertible diagonal of error values divided by \(Z_D'\). Hence a uniform low-dimensional parametrization cannot simply be inferred from the ordinary syndrome equations. The unique-decoding apolar section argument uses a different range of the parameters.
