# The interval grading on a quadratic separant graph

Let
\[
 n=2^{30},\quad k=2^{26},\quad D=k-1,\quad A=213760000,
\]
and let \(P_{\rm BLS}=52435875175126190479447740508185965837690552500527637822603658699938581184513\).
For every prime \(p\ge P_{\rm BLS}\), every injective length-\(n\)
evaluation grid over \(\mathbb F_p\), every positive finite interleaving
width, and every pair of received words, the Grand MCA bad-label count
at \(A\) agreements is at most \(\lfloor P_{\rm BLS}/2^{128}\rfloor\).
Consequently MCA at tolerance \(2^{-128}\) is safe through
**859,981,824 errors**, and any first failure is at least
**859,981,825**. This improves the written arbitrary-grid safe integer
859,957,824 in [the interval interpolation proof](mca-sixteenth-interval.md)
by **24,000**.

This is a **computer-assisted mathematical argument**, using the previous
proof's written interpolation, rank and persistence results. The new
input is a four-grade direct count for a surviving quadratic equation,
including the equation of its separant graph. A second saving reserves
an index-eight survivor in all preceding charges, when its index forbids
an intervening removal. The exact verifier is
[probe_pp26_sixteenth.py](../../../scripts/probes/probe_pp26_sixteenth.py).
[PrizeSixteenth.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeSixteenth.lean)
kernel-checks the support restrictions, product degree cutoff, absence of
an earlier index-eight removal, volume specialization, multiplier comparison
and final numerical budgets. It does not identify the volume with the
geometric degree. The full geometric theorem is not kernel-checked. No equality for the
first failure or prize solution is claimed.

## 1. Setup and the new grading

Use the scalar projection, one polynomial witness per bad label, original
nonjoint supports, \(A\) marked hits, and strict factor assignment of
[third quotient, §§1–2](mca-third-quotient.md). Work over
\(K=\mathbb F_p(X)\), keeping the site variable in the coefficient field.
All differential operations below use ordinary jets; divided jets give
the same cap spaces since the factorials are units.

For a monomial \(Z^c U_0^s U_1^i U_2^j U_3^\ell\), let
\[
 t=s+i+j+\ell,\qquad I=i+2j+3\ell,\qquad z=j+2\ell.
\]
The four grades used for the **direct graph count** are
\((c+t,t,I,z)\). The earlier interpolation already used \(z\), but its
final quadratic count discarded it. Maxima for each grade add on
products of nonzero polynomials, by multiplying highest parts.

Suppose a regular irreducible assigned factor \(f\) has index seven
and degree two in \(U_3\). Its actual \(z\)-maximum is exactly four:
a term containing \(U_3^2\) gives the lower bound, while
\(2(j+2\ell)\le I+\ell\le9\) gives the upper bound by integrality.
Write its actual four maxima as \(g=(h,d,7,4)\). We only need the new
count for \(d=20\) and \(430\le h\le453\).

Set
\[
 S=f_3,\quad C=f_{33},\quad
 \mathcal P=\partial_X+U_1\partial_0+U_2\partial_1+U_3\partial_2,
 \quad R=\mathcal P f,\quad
 \partial=\mathcal P-(R/S)\partial_3.
\]
We work on \(f=0,S\ne0\). Here \(C_3=0\). Adjoin \(T\) with
\(ST+CR=0\); this is an isomorphic graph on that open, and needs no
assumption that \(C\) is nonzero at a particular point. Put
\[
 u=(1,1,3,2),\quad s_*=g-u=(h-1,d-1,4,2),\quad
 L=(h-1,d-1,5,3).
\]
Give \(T\) grade \(L\). The shift \(\mathcal P\) adds at most
\((0,0,1,1)\). Thus \(S\) fits \(s_*\), both terms of the graph equation
fit \(s_*+L\), and \(\partial S=\mathcal P S+T\) fits \(L\).

For \(\mathcal A=S\partial\), differentiation of the graph relation
and cancellation of \(S\) give
\[
 \mathcal A T=-(\mathcal P C)R-C\mathcal P R
               -T R_3-T(\mathcal P S+T).                 \tag{1}
\]
Every term fits \(2L\), in **all four grades**. For example the first
two terms have grade at most
\((2h-2,2d-2,10,6)=2L\). On each original letter, \(\mathcal A\)
increases its grade by at most \(L\). The product rule extends this to
all polynomials in the graph coordinates.

For \(N_i=S^i\partial^{3+i}U_0\),
\[
 N_0=U_3,\qquad
 N_{i+1}=\mathcal A N_i-i(\mathcal P S+T)N_i.
\]
Consequently \(N_i\) fits \(u+iL\). Since \(u\le L\), the four
terminal equations at orders \(k,k+1,k+2,k+3\) fit the embedding by
all monomials through \((k+1)L\). This verifies the derivative step
for the new cap, rather than assuming the old recurrence preserves it.

## 2. Volume and the graph equation's cost

Let \(M(H,V,W,U)\) count monomials in the five original variables
with these four caps. In the chamber
\(H>V>W>0\), \(W/2<U<2W/3\), write \(P=120\operatorname{vol}\)
for the five-dimensional volume of their real polytope. Define
\[
 b=W-\frac32U,\qquad
 F_0=VH-\frac12V^2-\frac13HW+\frac1{18}W^2.
\]
Then
\[
 P(H,V,W,U)=
 \frac{360(2HV-V^2)W^3-330HW^4+85W^5}{216}
 -\frac{40F_0b^3-10(H-W/3)b^4+2b^5}{3}.              \tag{2}
\]

Here is a direct integration. Without the last cap the first term is
the previous \(P_5\). In the deleted corner put \(r=j+2\ell\).
For \(U<r<2W/3\), one has
\(2r-W\le\ell\le r/2\) and \(0\le i\le W-2r+\ell\).
Integrating the zeroth and scalar exponents first gives
\(F(q)=(V-q)(H-(V+q)/2)\), where \(q=i+r-\ell\).
Put \(x=W-3r/2\). The remaining integral for the deleted volume is
\[
 \frac23\int_0^b
 \left(\frac{F_0x^2}{2}-\frac{(H-W/3)x^3}{6}
                  +\frac{x^4}{24}\right)dx.
\]
Multiplication by 120 gives exactly the subtracted expression in (2).
The body \(L=(h-1,d-1,5,3)\) is strictly in this chamber.

Write \(D_v\) for directional differentiation in the four cap
coordinates. Quotienting by \(f\) gives the exact dimension
\(H_f(v)=M(v)-M(v-g)\). In graph degree \(r\), before imposing its
relation, the \(T\)-layers are \(T^a H_f((r-a)L)\).
Subtract the subspaces
\[
 T^{a-1}(ST+CR)\,H_f((r-a)L-s_*),\qquad 1\le a\le r.
\]
Their leading coefficients are multiplication by \(S\), injective
modulo \(f\). They are independent by their highest \(T\)-powers.
Thus the image dimension is at most
\[
 H_f(rL)+\sum_{a=0}^{r-1}
              \big(H_f(aL)-H_f(aL-s_*)\big).             \tag{3}
\]
The same holds at \(r=m(k+1)\) for products of \(m\) coordinates
of the stated embedding. It yields degree at most
\[
 \boxed{(k+1)^4\left(\frac{D_gP(L)}5+
                           \frac{D_gD_{s_*}P(L)}{20}\right).}       \tag{4}
\]
In particular, the second term is retained: ignoring the graph equation's
cost would give an invalid improvement.

### Lattice terms in the two differences

The use of the leading volume in (3) needs more than an undifferenced
\(O(r^4)\) lattice estimate. An exact sum that verifies the relevant
coefficients is as follows. For \(H\ge V\ge W\), put
\[
 F(v)=(H+1-V)\binom{V-v+3}{3}+\binom{V-v+3}{4},
\]
with binomials zero below their usual range. At fixed \(r=j+2\ell\),
put \(a=\max(0,2r-W)\) and \(b=\lfloor r/2\rfloor\).
In this chamber the layer count is
\[
 F(r-b)-F(r-a+1)-(b-a+1)
              [F(W-r+1)-F(W-r+2)].                      \tag{5}
\]
Sum (5) over \(0\le r\le U\). This comes from summing the allowed
first-jet exponents and subtracting their tail above \(W-2j-3\ell\).

There is also a finite certificate for the required coefficients, avoiding
an assumption about the size of periodic errors in a difference of counts.
For each of the 24 heights, the checker considers all four translated
polytopes
\[
 rL-ag-bs_*,\qquad a,b\in\{0,1\}.
\]
Their nine facet normals are the five negative coordinate vectors and
\[
 (1,1,1,1,1),\quad(0,1,1,1,1),\quad(0,0,1,2,3),\quad(0,0,0,1,2).
\]
It examines every nonsingular choice of five normals: **6,912 bases**
altogether, of which **2,304 are feasible** (coincident vertices can
have multiple bases). Exact Gaussian elimination writes each candidate
vertex as \(rv_1+v_0\). For a feasible basis, every slack is nonnegative
at \(r=60\), has nonnegative slope, and a slack initially zero has zero
slope. Every infeasible basis has a strictly negative slack with
nonpositive slope. Thus the vertex cones and face incidences are fixed
for all \(r\ge60\), with no later chamber change. Every coordinate
of both \(v_0\) and \(v_1\) has denominator at most two.

The fixed-cone lattice generating formula now makes each count a
quasi-polynomial of degree at most five, with period dividing two.
Indeed, on each residue class the fractional part of every vertex is
fixed, and its integer part translates linearly. In each vertex-cone
summand the denominator is fixed; extracting the constant term of its
exponential expansion gives a polynomial of degree at most five.
A fixed triangulation or generic perturbation handles coincident bases.
This is the same lattice-cone argument used by the preceding interpolation
counter; no extrapolation from sampled field points is involved.

The verifier computes ten exact lattice values on each of six residue
classes modulo six, for each height. Fourth differences of
\(M(rL)-M(rL-g)\) are constant and give \(D_gP(L)/120\).
Third differences of the four-term difference are constant and give
\(D_gD_{s_*}P(L)/120\). Since the polynomial degree is at most five,
these checks identify the coefficients for **all** \(r\ge60\) in those
classes. In particular,
\[
 H_f(rL)=\frac{D_gP(L)}{120}r^4+O(r^3),\qquad
 H_f(rL)-H_f(rL-s_*)=
            \frac{D_gD_{s_*}P(L)}{120}r^3+O(r^2).
\]
Summing and multiplying by \(4!\) proves (4). The even last coordinates
of \(g\) and \(s_*\) explain why the half-integral face at
\(j=0,2\ell=U\) does not obstruct this calculation; the complete
coefficient certificate verifies the cancellation rather than assuming it.
The 288 coefficient checks, vertex certificate and integration calculation
use independent exact representations.

### From degree to bad labels

Apply [the regular rank and persistence argument](mca-third-quotient.md#rank-three-and-the-last-curve)
on this isomorphic graph. The first three terminal hyperplanes cut
properly near each selected point with scalar fixed. The fourth either
cuts the remaining curve properly or leaves an affine polynomial family.
The original nonjoint supports bound that family's bad scalars by
\(n-A+1\). A curve with varying scalar has degree at least the number
\((k+1)(h-1)\) of independent scalar powers supplied by the embedding;
this exceeds \(n-A+1\) here. A curve with constant scalar costs one
label. Hence the ceiling of (4) bounds all assigned labels on the factor.
The argument treats the entire regular quadratic case in the stated
height and degree range, without a genericity assumption on its coefficients.

## 3. Interpolation certificate and complete coverage

Keep the population, moment, local interval rank and the two inequalities
(1)–(2) in [the preceding interval proof](mca-sixteenth-interval.md).
In particular subtract the **actual** interval maximum in the signed
quotient comparison. Do not infer a smaller local rank by merely dropping
terms from the old formula. The proof's strict assignment and contact
bound \(\sum_I g_x\le\delta+A-D\) apply unchanged.

The new uniform rows are below. Always set
\(V=\lfloor(mA-1)/D\rfloor\), and use the indicated interval cap \(U\).
The third-jet cap is denoted \(L_3\) here to distinguish it from the graph body.

| Role | \(m\) | \(W\) | \(H\) | \(L_3\) | \(U\) |
|---|---:|---:|---:|---:|---:|
| Primary | 76 | 88 | 5700 | 20 | 41 |
| Early | 141 | 164 | 9400 | 38 | 77 |
| Middle height | 5000 | 5750 | 410000 | 1330 | 2702 |
| Middle degree/index | 5000 | 5830 | 1050000 | 1460 | 2856 |
| Peel | 12000 | 13800 | 50000000 | 3381 | 6762 |
| Peel9 | 12000 | 13800 | 50000000 | 3381 | 6486 |
| Short | 6000 | 7300 | 190000 | 1670 | 3431 |

The entry triples are now
\(g_0=(5700,242,88)\), \(g_1=(2200,85,22)\),
\(g_2=(1350,42,10)\). Keep the preceding removal corners except:

* Replace Peel's \((4,4,10,4,2)\) by \((4,4,10,8,2)\).
* Replace its \((3,3,9,15)\) and \((3,3,8,22)\) by
  \((3,3,9,16)\) and \((3,3,8,23)\).
* Replace Peel9's \((3,3,9,12,2)\) by \((3,3,9,13,2)\).
* Replace Short's \((585,3,8,4)\) by \((590,3,8,4)\).

The first replacement is justified by localization, not by discarding a
product case. At index ten, a product with at least two assigned regular
factors has \(\delta\ge2(4D+3)>8D\), so the higher-degree corner applies.
Below \(8D\) it is a singleton and the retained reduced-excess corner
\((4,4,10,4,1,4D/3)\) applies for **either** last degree, by the single-factor
commutator. Since \(3\mid D\), its inclusive cutoff is \(8D+2\).
There is no gap at the join. All other reduced-excess corners are likewise
used only below the minimum degree of a product of two assigned factors.

Keep all signed rows and slopes of the previous proof except for the
following changes at actual interval degree four:

| Row | \(U\) | \(V\) | slope \(\iota\) |
|---|---:|---:|---:|
| I | 23500 | 172500 | 1975 |
| IV | 23658 | 161500 | 1860 |
| IVb | 23581 | 159000 | 1790 |
| V | 23981 | 158500 | 1790 |
| VI | 25438 | 161500 | 1850 |
| VII | 25591 | 159500 | 1750 |

L1 and T now start at height **454**. Add N2 for \(w=9,a=2\),
\(3\le h\le1350\), \(3\le d\le12\),
\(\max(12D,dD)\le\delta\le13D\), with
\[
 (m,W,L_3,V,H,\iota,b)
       =(40000,38800,9120,125000,160000000,1350,4).
\]
As with N, omit the interval cap in N2 on both sides of the quotient.
N and N2 together reach the new Peel9 cutoff. The two possible actual
interval degrees four and five are checked separately at index eight;
index seven and last degree two force four.

For every row, every integer jet degree, and every local order through
\(b+\lceil m/\iota\rceil\), the checker tests the determinant comparison.
At larger local orders both ranks vanish. Both endpoints of height and
weighted degree suffice by separate affineness in the stated chamber.
Every interpolation cutoff and scalar height is below \(P_{\rm BLS}\),
and \(7\cdot5700<k\). These are the characteristic and embedding conditions
required by the inherited strict-factor chain.

The coverage loop tests every one of 801,151 integer shapes through
index ten and unions the applicable weighted-degree intervals from
\(\max(dD,4D+3)\) through \(P_{\rm BLS}\), which exceeds the primary cutoff.
Whenever this union has a gap it pays the direct price. Short is excluded
when a product might still need Peel. Possible pairs remaining after Peel
have indices \((3,3)\) or \((3,4)\) and receive the previous pair bound.
This is a finite case proof covering all pending factors, not a sample.

## 4. Reserving a survivor before charging earlier cuts

For a summed removed triple \(v\), base triple \(b\), and section caps
\(u_R\), use the earlier degree price
\[
 \left\lceil4k^3 D_vD_{u_R}P_5(b+(0,0,2))/20\right\rceil.
\]
The individual-factor chain argument in
[quarter minor, §3](mca-quarter-minor.md#3-degree-accounting-by-individual-chains)
permits the same surviving triple to be subtracted from both \(b\) and
\(v\) in every preceding regular removal. The chain starts on the
removed factor itself; it does not differentiate the section made from a
larger product. Positivity in all three unit directions is checked before
enlarging actual removed degrees. Keep the full original exceptional bill.

There are three final alternatives, each with its own prefix:

1. Ordinary cuts, small pairs, or unreserved direct factors use the full
   entries \(g_0,g_1,g_2\) and the largest possible Peel bill.
2. A direct quadratic at \(w=7,d=20,430\le h\le453\) reserves
   \((430,20,7)\) throughout. Any previous Peel must have entered at
   index ten, with the survivor still present. Its residual index is at
   most three, so its removed part is covered by the uniform index-ten
   cuts above. Use the new graph price (4) for the survivor.
3. A direct linear factor at \(w=8,d\ge20,h\ge500\) reserves
   \((500,20,8)\) in Early and Middle. **There is no preceding Peel**:
   the index at its entry is at most ten, while any other assigned regular
   factor costs at least three. The survivor is the only factor there.
   Use the previous direct linear price, with its actual shape.

The last alternative is new relative to the single reservation in the
preceding bound. It pays for the relaxed index-eight degree and height
corners. Factors outside these predicates receive the ordinary price;
there is no assumption that a maximum in one box is attained together
with a maximum in a different box.

The three exact totals are as follows. The common budget is
\(B=154095187621958656428822154526901524485\).

| Alternative | Prefix | Largest final charge | Total |
|---|---:|---:|---:|
| Ordinary | 14656577597076469370783765383436152174 | 138210177061511066410744876667883398395 | 152866754658587535781528642051319550569 |
| Quadratic reservation | 8294779131154920988869974227486636361 | 145100874013449871486414581548037515625 | 153395653144604792475284555775524151986 |
| Linear reservation | 7944092428014877032801677396151411699 | 143333102187148591826673528602773673204 | 151277194615163468859475205998925084903 |

The largest total leaves **699534477353863953537598751377372499**
labels below B. The quadratic maximum occurs at \((h,d,w,a)=(453,20,7,2)\).
For d=20 the multiplier in (4) simplifies to
\((129659h-1503327)/8\); at h=453 it is exactly 7,154,025.
Using the old graph price on that branch instead gives
**154451739965105942433904938291075913922**, which exceeds B.
The reserved linear maximum is \((539,22,8,1)\).

## 5. Verification and limitations

Run with assertions enabled, Python 3.10 or newer, from the checkout root:

```sh
python3 -B scripts/probes/probe_pp26_sixteenth.py
```

The driver uses only integers and `Fraction`. It includes independent
small monomial and local-rank checks, the new graph's vertex and coefficient certificates,
all 23 signed comparisons, all uniform division debits, complete coverage,
and independent alternative sums for 486 source caps and 25,691 strip/graph caps.
It also checks that reverting just the new quadratic graph price makes
its reserved final total exceed the BLS budget. The new grade is therefore
used in the displayed certificate.

The first attempted shortcut was to lower the agreement count in the old
spaces. It fails both at the primary and at several Peel and signed rows.
A second attempt enlarged the old Peel caps uniformly; it still failed
on the linear index-nine corner. The final proof instead separates
singletons from products by their minimum weighted degrees, keeps an
additional signed interval at index nine, and charges two different
survivors locally. The exact verifier supplies positive checks for the
replacement comparisons, rather than extrapolating from those failures.

The focused Lean check is

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeSixteenth.lean
```

Every theorem has a `#print axioms` report. Only `propext`,
`Classical.choice` and `Quot.sound` occur (some arithmetic theorems have
no axioms). There are no admitted proofs or additional axioms.

The geometric arguments in the cited interpolation and persistence chain
remain written mathematics. The local lattice and global integer certificates use exact computational
checks; the fixed-cone argument justifies their extrapolation in the scale
parameter. They do not themselves formalize algebraic geometry. The exact MCA first
failure remains open. The smooth-domain ceiling previously reported for
\(P_{\rm BLS}\le p<2^{256}\) is 1,000,341,505; this note supplies no
failure construction and makes no claim to close that remaining gap.
None of the supplied arXiv abstracts is used as a theorem.
