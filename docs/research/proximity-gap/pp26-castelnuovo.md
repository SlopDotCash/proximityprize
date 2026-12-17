# Higher-product bounds and nodal extremizers at the balanced BLS split

The equalities below describe polynomial spaces in isolation.
The [locator quotient](pp26-maximal-support.md) rules out the degree-70
example as a list at the balanced split, using the marked supports.
It gives stronger necessary degrees to substitute into the general
hyperplane inequality here.

There are two results here. First, generic hyperplanes give **all-order
necessary product-rank bounds** for an over-budget list at the BLS
half-rate predecessor. At the balanced split they are
\[
 \dim U^q\ge67q-1,\qquad \dim V^q\ge70q-2\qquad(q\ge1).       \tag{1}
\]
In particular the square ranks must be at least 133 and 138. A generic
three-dimensional shortening of each space has no cubic relation on the
message side and no quartic relation on the locator side.

Second, these bounds are **simultaneously sharp as statements about the
polynomial spaces**, even if every nonconstant rational pencil on the
locator space has growth at least three. Explicit spaces of dimensions
66 and 68 have all the ranks in (1) with equality, while their independent
generic shortenings have
\[
 R(3,3)=8,\qquad R(3,4)=9.                                  \tag{2}
\]
The matching lower ranks in (2) have exact minor certificates over
\(\mathbb Q\) and the BLS scalar field. This shows that excluding pencils
of growth at most two does **not** by itself upgrade the balanced
low-degree case to \(R(3,3)=9\). The extra hypothesis
\(R(3,4)\ge10\) in that proposed upgrade is essential.

The first result is a new application of the classical hyperplane
Hilbert-function estimate, not a new Castelnuovo theorem. The second
is an explicit obstruction to strengthening that application using
self-products alone, at every order. These are written mathematical
results with an exact standalone verifier. The three-pair algebra used
in the pencil obstruction is separately kernel-checked. Neither result
constructs an over-budget list or raises the unrestricted prize threshold.

## Scope, prior bound, and notation

Set
\[
\begin{split}
 n&=2^{30},\quad D=2^{29}-1,\quad A=549453955,\\
 e&=n-A=524287869,\quad g=A-D=12583044,\\
 B&=154095187621958656428822154526901524485
   =\lfloor p_{\rm BLS}/2^{128}\rfloor.
\end{split}
\]
The field has characteristic zero or characteristic greater than \(n\).
The grid is any injective \(n\)-point grid. Messages have degree at most
\(D\), and each has any chosen set of exactly \(A\) marked agreements
with one received word. Translate by one message and put
\(U=\langle f_i\rangle\), \(V=\langle L_i\rangle\), where the \(L_i\)
are the monic complementary locators. Write
\(r=\dim U\), \(m=\dim V=s+1\). A product space \(E^q\) means the span
of ordinary polynomial products of \(q\) elements, before grid evaluation.
All ranks of original spaces are unchanged by extending constants.

The [shared-label separation bound](shared-locator-rank.md) is
\(M\le\binom{r+s}{r}\). The [secant argument](secant-rank.md) excludes
\(r+s\le132\) here. Its low-degree alternatives give
\[
 M(s+1)\le\binom{s+d_U+3}{s},\qquad
 M(r+1)\le\binom{r+d_V+1}{r},                               \tag{3}
\]
provided both parameter heights are less than \(g\). Here \(d_E\) is
the degree of the base-point-free birational series obtained by expressing
ratios in a Lüroth parameter \(t_E\); the two parameters need not agree.
The source proves
\[
 d_Uh_U\le D,\quad d_Vh_V\le e,\quad d_U\ge r-1,\quad d_V\ge m-1.
\]
For \(r+s=133\), \(61\le r\le72\), these imply \(h_U,h_V<g\).
The table below concerns every list with these dimensions; it does not
assume that a general list has sum 133.

For any positive finite interleaving width, apply these statements after
packing with powers of a transcendental. Hits and distinctness survive,
locator dimension stays fixed, and message dimension cannot increase.
When the original dimensions sum to 133, any decrease would violate the
prior sum-132 exclusion. Thus the dimensions are preserved. The product
ranks in this note refer to those packed scalar polynomials.

## 1. A hyperplane lower bound without a normality assumption

**Theorem.** Let \(E\subset K[X]\) have dimension \(m\ge3\). Suppose
its normalized birational series has degree \(d\), with characteristic
zero or greater than \(d\). Then for every integer \(q\ge0\),
\[
 \dim E^q\ \ge\ 1+\sum_{j=1}^q\min\{d,j(m-2)+1\}.           \tag{4}
\]
No smoothness, projective normality, or vector-bundle semistability is
assumed. The order \(q\) has no characteristic restriction.

**Proof.** Remove the common factor and use the Lüroth parameter.
Multiplying by the common factor to the \(q\)-th power and substituting
the nonconstant parameter are injective, so neither changes product rank.
Let \(C\subset\mathbb P^{m-1}\) be the resulting integral curve and
let \(R\) be its homogeneous coordinate ring. Then
\(H_R(q)=\dim E^q\). The generic-root lemma in
[secant-rank.md, Section 2](secant-rank.md#2-generic-roots-of-a-birational-series)
shows that a generic hyperplane section \(\Gamma\) consists of \(d\)
distinct points in linear general position in \(\mathbb P^{m-2}\).
Indeed any \(m-1\) selected roots are jointly generic on the parameter
line and impose independent evaluation conditions.

For any \(z\le\min\{d,j(m-2)+1\}\) selected points, fix one of them
and partition the other \(z-1\) points into at most \(j\) groups of at
most \(m-2\) points. Linear general position gives a linear form
vanishing on each group and nonzero at the distinguished point. The
product separates that point from the others. Pad the degree if needed.
Doing this for each distinguished point proves
\(H_\Gamma(j)\ge\min\{d,j(m-2)+1\}\).

Multiplication by the hyperplane equation \(\ell\) is injective in
\(R\), which is a domain. Restriction of \((R/\ell R)_j\) onto the
coordinate functions of \(\Gamma\) is surjective. Consequently
\[
 H_R(j)-H_R(j-1)\ge H_\Gamma(j).
\]
Sum from \(j=1\) to \(q\), starting with \(H_R(0)=1\).
Only an inequality is used: the hyperplane quotient need not be saturated.
This is the classical Castelnuovo hyperplane argument with its required
positive-characteristic hypothesis supplied by the cited root lemma. ∎

In particular, if a lower bound \(d\ge d_0\) satisfies
\(m-1\le d_0\le2m-3\), then
\[
             \dim E^q\ge m+(q-1)d_0\quad(q\ge1).             \tag{5}
\]
This lower bound is sharp: for \(d=m+c-1\ge2c+1\), the monomial
series with exponents \(\{0,c+1,c+2,\ldots,d\}\) has \(q\)-fold
sumset \(\{0,c+1,\ldots,qd\}\), hence rank \(qd-c+1\).

## 2. Exact higher products of a generic plane projection

**Theorem.** Under the preceding hypotheses, impose \(m-3\) independent
generic point conditions on \(E\), and call the resulting space \(E_3\).
Set \(\delta=d-m+3\). Then
\[
 \dim E_3^q=\binom{q+2}{2}-\binom{q-\delta+2}{2}\quad(q\ge0), \tag{6}
\]
where the second binomial is zero for \(q<\delta\).

**Proof.** Work on the parameter line. The selected points are independent
generic points there. Removing their simple common zeros leaves a
base-point-free series of dimension three and degree \(d-(m-3)\).
There are no other base points by the generic-span lemma in the same
source. Simplicity at each prescribed point follows from independence
of its value and derivative together with the other generic conditions.

This projection is birational. Otherwise a generic further point and
another point would project to the same image, putting the latter in
the span of the \(m-3\) selected images and the generic further image.
These are \(m-2\) independent generic points, contrary to that span
lemma. The image is therefore an integral plane curve of degree
\(\delta\). Its homogeneous ideal is generated by one equation of that
degree. Counting multiples of that equation gives (6). ∎

In particular a lower bound on \(d\) gives a lower bound on \(\delta\)
and hence on (6). Having full cubic or quartic self-product rank is not
the same as having full rank in the product of two different planes.
Section 4 gives an exact counterexample to that inference.

## 3. All-order certificates at the BLS predecessor

For each row define \(d_U^0,d_V^0\) as the smallest integers for which
the corresponding integer quotient in (3) exceeds \(B\). Every list
with \(M>B\) in that row must satisfy \(d_U\ge d_U^0\),
\(d_V\ge d_V^0\). The verifier checks both sides of these cutoffs.

| \(r\) | \(s\) | \(d_U^0\) | \(d_V^0\) | Minimum \(\dim U^2\) | Minimum \(\dim V^2\) |
|---:|---:|---:|---:|---:|---:|
|61|72|63|77|124|150|
|62|71|64|75|126|147|
|63|70|64|74|127|145|
|64|69|65|73|129|143|
|65|68|66|72|131|141|
|66|67|67|70|133|138|
|67|66|68|69|135|136|
|68|65|70|68|138|134|
|69|64|71|67|140|132|
|70|63|72|66|142|130|
|71|62|73|66|144|129|
|72|61|75|65|147|127|

For **every** \(q\ge1\) the corresponding bounds are
\[
 \dim U^q\ge r+(q-1)d_U^0,\qquad
 \dim V^q\ge m+(q-1)d_V^0.                                  \tag{7}
\]
Thus a smaller observed product rank is a valid exclusion certificate
for that list configuration. At \((r,s)=(66,67)\), (7) is exactly (1).
The two generic plane degrees are at least four and five. Formula (6)
therefore gives full ranks 6 and 10 for the message square and cube,
and full ranks 6, 10 and 15 for the locator square, cube and fourth power.
These bounds apply uniformly in the field range stated above, not by
extrapolation from small primes.

## 4. A sharp nodal countermodel, including every higher order

Work over characteristic zero or greater than seven. Put
\[
 \mathcal P_2=\{(0,1),(2,3)\},\qquad
 \mathcal P_3=\mathcal P_2\cup\{(4,6)\},
\]
and define
\[
 E_d(\mathcal P)=\{f:\deg f\le d,\ f(a)=f(b)
                         \text{ for every }(a,b)\in\mathcal P\}.
\]
There are \(t=|\mathcal P|\) independent equations when \(d\ge2t-1\),
so the dimension is \(d+1-t\). The space contains 1 and, writing
\(C=\prod_{(a,b)\in\mathcal P}(X-a)(X-b)\), it contains
\(C K[X]_{\le d-2t}\). For \(d\ge2t+1\), the ratio \(XC/C=X\)
proves birationality. The homogenized series is base-point-free and
has degree exactly \(d\).

**Exact-power lemma.** For \(d\ge4t-1\) and every \(q\ge1\),
\[
                    E_d(\mathcal P)^q=E_{qd}(\mathcal P).   \tag{8}
\]

**Proof.** The inclusion from left to right follows by multiplying the
node equalities. Induct on \(q\). The induction hypothesis and the
conductor subspace give
\(C^2 K[X]_{\le qd-4t}\subset E_d^q\). Since \(1\in E_d\),
they also give \(C K[X]_{\le(q-1)d-2t}\subset E_d^q\). For
\(q\ge2\), the latter includes \(C K[X]_{\le2t-1}\). Divide any
polynomial of degree at most \(qd-2t\) by the monic \(C\): its quotient
is covered by the first subspace and its remainder by the second.
Thus \(C K[X]_{\le qd-2t}\subset E_d^q\). Modulo \(C\), the target
has dimension \(t\), and already \(E_d\subset E_d^q\) supplies every
allowed residue by interpolation on the \(2t\) distinct nodes. ∎

Now take the actual balanced dimensions
\[
                 U=E_{67}(\mathcal P_2),\quad
                 V=E_{70}(\mathcal P_3).                    \tag{9}
\]
Equation (8) proves for every \(q\ge1\)
\[
 \dim U^q=67q-1,\qquad \dim V^q=70q-2.
\]
There is even an exact mixed-power identity for every \(a,b\ge1\):
\[
 U^aV^b=E_{67a+70b}(\mathcal P_2),\qquad
 \dim U^aV^b=67a+70b-1.                                    \tag{10}
\]
To check surjectivity, let \(C_4,C_6\) be the conductors for the two
node sets. The product contains
\(C_4C_6K[X]_{\le67a+70b-10}\) and
\(C_4K[X]_{\le67a-4}\). The latter contains \(C_4K[X]_{\le5}\).
Division by \(C_6\) now supplies the full conductor subspace for the
two-node target. Its two independent residues are supplied by \(U^a\),
since \(1\in V^b\). This proves (10).

These identities show why Macaulay growth or a stronger self-product
lower bound alone cannot exclude (9): it attains the permitted lower
bound at every order. One needs an additional consequence of the actual
shared labels and their supports.

### No rational pencil has growth at most two

More generally, let \(V=E_{m+2}(\mathcal P_3)\) with \(m\ge12\).
For every nonconstant rational function \(t=a/b\) in lowest terms,
\[
              \dim(V+tV)-m\ge3,                            \tag{11}
\]
and equality is attained. The assertion persists after extending the
constant field, so generic shortening parameters cannot evade it.

Suppose instead that the growth is at most two. Define
\(K_l=\{v\in V:t^jv\in V,\ 0\le j\le l\}\).
The map \(v\mapsto t^lv\bmod K_1\) injects \(K_l/K_{l+1}\) into
\(V/K_1\). Consequently \(\dim K_l\ge m-2l\). Taking
\(l=\lfloor(m-1)/2\rfloor\) gives a nonzero chain.
If \(h=\max(\deg a,\deg b)\), coprimeness and the endpoint degrees
of that chain imply \(lh\le m+2\). Since
\(m+2<3\lfloor(m-1)/2\rfloor\) for \(m\ge12\), we get \(h\le2\).

For these small heights an exact calculation replaces classification.
Every element of \(aV\cap bV\) has the form \(abQ\), with
\(aQ,bQ\in V\) and \(\deg Q\le m+2-h\). At a node pair \((x,y)\)
the two equations on \((Q(x),Q(y))\) have rank one if
\([a(x):b(x)]=[a(y):b(y)]\) and rank two otherwise. Coprimeness
excludes simultaneous vanishing of both entries at an endpoint.
Evaluation at the six nodes is surjective in this degree range. If
\(v\) pairs are not identified, dimension counting therefore gives
\[
                     \dim(V+tV)-m=h+v.                    \tag{12}
\]
A height-one map identifies no pair, so its growth is four. A
height-two map cannot identify all three pairs: writing its numerator
and denominator as quadratic coefficient vectors, their three pair
determinants are, after division by the nonzero pair spacings,
\[
 w_0+w_1,\quad w_0+5w_1+6w_2,\quad w_0+10w_1+24w_2,
\]
where \(w_0,w_1,w_2\) are their coefficient minors. The coefficient
matrix has determinant 42. All minors would vanish, forcing the
rational function to be constant. This contradicts growth at most two.
Finally
\(t=(2X^2-3)/(2X-3)\) identifies the first two pairs and not the third;
(12) gives growth exactly three. This proves (11).

### Independent shortening still gives rank eight

Shorten \(U\) at 63 independent generic points, with vanisher \(P\),
and \(V\) at 65 separately independent generic points, with vanisher
\(Q\). Divide out \(P,Q\). The residual dimensions are three, the
degrees are four and five, and their node equations become
\[
 P(x)u(x)=P(y)u(y),\qquad Q(x)v(x)=Q(y)v(y).
\]
At the two common node pairs, every product satisfies
\(P(x)Q(x)u(x)v(x)=P(y)Q(y)u(y)v(y)\). These are two independent
conditions on degree-at-most-nine polynomials. Hence \(R(3,3)\le8\).
With only 64 locator cuts the same argument gives \(R(3,4)\le9\).

The verifier uses message cuts \(10,11,\ldots,72\) and locator cuts
\(100,101,\ldots,164\), omitting the last one for dimension four.
Exact coefficient elimination gives ranks 8 and 9 over \(\mathbb Q\),
\(\mathbb F_{1009}\), \(\mathbb F_{65537}\), and \(\mathbb F_{p_{\rm BLS}}\).
A nonzero minor at these cuts proves the matching **generic lower**
rank over each of these fields. The node equations prove the generic
upper rank, independently of the computation. Thus (2) follows over
those fields, including BLS. No assertion about every other prime is
inferred from these checks.

The two self-power sequences at these cuts equal the quartic and
quintic plane formulas (6), as checked through order six. This is a
second control: full low-order self-products do coexist with (2).
The spaces (9) are not presented as message/locator spans of an actual
list. In particular they do not supply marked supports or a shared
remainder map. That realization remains the essential missing condition.

## 5. Audit of the fibre repair and its possible extensions

The [growth-two obstruction](pp26-fiberrank.md) uses two facts. a chain bounds the parameter height by \(h<2g\), and restricting
\(V\) to any fibre has rank at most two. The latter follows by comparing
\((a-\alpha b)V\) with \(aV+bV\) and using the other nonvanishing
coordinate on the fibre, also at infinity.

For a fixed label, two nonzero competing restrictions vanish on sets
of at least \(g\) points in a fibre with fewer than \(2g\) points.
They share a zero. The target locator is nonzero there, so in a space
of rank at most two the two restrictions are proportional. All nonzero
restrictions in that bad group are therefore proportional; the zero
restrictions cause no difficulty. One coordinate can kill the whole
group while staying nonzero on the target plane. There are at most
\(\lfloor A/g\rfloor=43\) bad fibres. Successive selected coordinates
are independent cuts on the error-row space, because competitors on a
later bad fibre vanish at all earlier selected sites. This yields the
claimed comparison
\[
 M(r+1-43)\le\binom{135}{r}<B(r+1-43),\quad61\le r\le72.
\]
The verifier rechecks every strict integer comparison and height bound.
This audit finds no defect in that growth-two repair. It does not claim
a new proof of an unrestricted list bound.

The subsequent direction-descent argument requires
\(\dim W_1(U_3,V_3)=1\) and \(\dim W_1(U_3,V_4)=2\).
A fresh point then removes one dimension, forcing a rank-one family of
syzygy sections over the function field. Varying which generic point
is omitted can descend its direction. The nodal example instead has
these dimensions **one and three**. Evaluation removes two dimensions;
there is no rank-one conclusion. Thus it does not refute the proposed
argument with \(R(3,4)\ge10\), but it prevents discarding that hypothesis
when moving into the balanced low-degree case.

There is also a concrete barrier to the naive rank-three fibre repair.
Take the five affine lines
\(\ell_i(x,y)=y-ix-i^2\), \(i=0,\ldots,4\). Their ten pairwise
intersections are \((-(i+j),-ij)\), with no triple concurrence in
characteristic zero. Restrict \(\langle1,x,y\rangle\) to these ten
points. Each \(\ell_i\) has four zeros and \(1\) is nowhere zero;
thus the fibre size satisfies \(10<3\cdot4\). But two coordinates
can meet the zero sets of at most four of the five lines. Three are
necessary and sufficient. Accordingly, the rank-two fact that one
coordinate kills a whole bad group does not generalize to a
rank-three statement with two coordinates from just \(h<3g\).
This is a local linear-algebra obstruction, not a full list example.

## Verification and remaining gap

Run

```sh
python3 -B scripts/probes/probe_pp26_castelnuovo.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeCastelnuovo.lean
```

The Python program checks all 12 production rows, 192 exact monomial
sharpness cases, 41 direct nodal product/pencil ranks, and 56 shortened
ranks including rational arithmetic. It also retains characteristic
seven as a negative control for the determinant and checks the
rank-three fibre covering obstruction. No floating point, imported
campaign checker, or numerical solver is used.

[PrizeCastelnuovo.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeCastelnuovo.lean)
checks the three-pair coefficient-minor obstruction and its implication
for every evaluation determinant. All three printed axiom sets are
contained in `propext`, `Classical.choice`, and `Quot.sound`. The general
hyperplane argument, conductor multiplication proof, pencil chain and
application to lists remain **written proofs**. The specialized minor
ranks are **reproducible exact computational evidence**, not Lean theorems.

The new gain is a family of sharp all-order exclusion certificates and
an exact obstruction to promoting the growth-two argument into the
balanced low-degree case. Sum 134, a bound on arbitrary list dimensions,
and the unrestricted BLS predecessor remain open. Any further argument
must use constraints absent from (9), such as the shared remainder map
and the actual split complementary locators, or a mixed-rank hypothesis
that has been proved for those labels.
