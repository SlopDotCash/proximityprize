# A cyclic tangent plane and two consecutive blocks of Fourier moments

Work at the first prime \(p=2^{158}+192\cdot 2^{30}+1\), with
\(N=2^{30}\) and \(D=N/4-2=268435454\). Suppose a rational map \(T\)
of degree \(D\) has three complete simple fibers on \(H=\mu_N\).
By [the split-pencil criterion](quarter-successor-split-pencil.md)
this is the candidate for failure at 447,392,428 quarter-rate errors.

Write \(e_x\) for the local degree at \(x\), and put
\[
 E=e_0+e_\infty,\qquad c=\#\{x\notin H\cup\{0,\infty\}: e_x>1\}.
\]
The count is geometric and counts each point once. Move the marked
values to the three cube roots of unity. Write \(r\) for total
ramification over the two central values zero and infinity in this
target chart. The following restrictions use only the three simple fibers.

* **\(3c\ge D-22+r\)**. In particular there must be at least **89,478,478**
  distinct critical points off the grid and its boundary, even if
  both central fibers are unramified.
* **\(E\le93,359,999\)**, improving the
  [joint norm bound](dyadic-joint-norm.md) of 98,539,602.
  Each nonzero pencil member has degree at least **175,075,456** and
  exponent span at least **175,075,455**.
* If the pencil descends under squaring then **\(E\le90,239,998\)**
  upstairs. If instead a factorization with quadratic outer map exists,
  the degree-134217727 inner map on the original grid has **at least
  134,217,719** distinct critical points off the grid and boundary and
  its **own** index sum is at most **90,239,999**.

These are written restrictions, with exact checks below. They do not
decide existence or change an MCA threshold. The two arguments use
different features of a pencil. The plane uses the triple contacts of
the logarithmic tangent map on the grid. The arithmetic argument uses
a common tangent direction at each end for a second block of moments.
The second argument also applies to the degree-268435455 half-rate
pencils. The same upper bound of 93,359,999 holds for each of them.
The new observation is that four columns share two rows. The
Gram determinant accounts for the angles between the columns. With
only the original three columns the numerical comparison below would fail.

## 1. Three sections from the tangent map

Allow a grid of size \(n\) and a map of degree \(m\). Here
\((n,m)=(N,D),(N,D+1),(N/2,D/2)\) or \((N,D/2)\). Work over the algebraic
closure. As in [the logarithmic tangent calculation](half-successor-log-tangent.md),
set
\[
 u=x^n,\quad F=(u-1)^2 T'/u',\qquad B=T-2T'/(F'/F).
\]
Changing target chart by a projectivity \(M\) multiplies \(F\) by
\(M'(T)\) and transforms \(B\) by \(M\), by direct differentiation.
In a chart with finite target image, the orders of \(F\) at local
degree \(e\) are \(e+1,e-n,e-1\) on the grid, boundary and remainder,
respectively. In particular \(d\log F\ne0\) by a marked simple site.
At a nonzero order the leading ratio of \(B-T(x_0)\) to
\(T-T(x_0)\) is \(1-2e/\operatorname{ord} F\), different from one.
At order zero the map is unramified and \(B\ne T\) at that point.
Counting coincidences with multiplicity \(e\), and using tame
Riemann–Hurwitz, gives
\[
              \deg B=n+m+c.
\]
At any critical point both local coordinate functions of the pair
\((T,B)\) agree with their values modulo the \(e\)-th power of the
local parameter. At a simple grid site over \(a\), with \(t=T-a\),
write \(u=1+\alpha t+\beta t^2+\cdots\). Then
\(F=(u-1)^2/(du/dt)=\alpha t^2+O(t^4)\), so
\(B=a+O(t^3)\).

### Nondegeneracy, including even degree

If \(B=J(T)\), then \(d\log F\) is pulled back from
\(2\,dz/(z-J(z))\). At points in one fiber use the same finite target
chart. Residues divided by the local degrees must coincide. They are
\(1+1/e,1-n/e,1-1/e\) in the three respective regions. These ranges
are disjoint as rational numbers, and all comparisons remain valid
modulo \(p>100n^2\) by cross multiplication. Thus each boundary fiber
is supported on the boundary, and every fiber meeting the grid lies
entirely in it with a uniform local degree.

For odd \(m\) the boundary images cannot coincide since this would
force two equal indices summing to \(m\). Distinct boundary images
exhaust the entire ramification budget, so \(m\mid n\), impossible
for the odd \(m>1\) here. For even \(m=D\), the boundary costs at least
\(m-2\), leaving at most \(m\) units of ramification. The \(m+8\)
grid sites outside the three marks occupy at least two further fibers.
Three or more would cost at least \(3m-(m+8)>m\). With exactly two,
both cannot be ramified since each would have at most \(m/2\) sites.
One full unramified fiber leaves just eight sites, forcing \(8\mid m\),
which is false. Hence \(B\notin \overline{\mathbb F}_p(T)\) in all cases.

### Wronskian calculation

First suppose \(n=4m+s\), \(s=8\) or \(4\). With variables \(z,w\)
for \(T,B\), use
\[
 A=(2z^3+1)w-z(z^3+2),\qquad
 C=z^2(z^3+5)w-(5z^3+1).
\]
Use \(A,zA,C\) as sections of bidegree \((5,1)\), homogenizing
each to that size. Scaling both variables by a cube root scales
\(A,C\) by that root and by one respectively. Substituting \(w=1\)
gives zeros of order at least three at \(z=1\) in both. Thus each
marked site costs at least three common orders. The sections are
independent as polynomials since the coefficient determinant of
\(A,C\) in \(w,1\) is \((z^3-1)^3\). Independence survives evaluation
because a relation linear in \(B\) would give \(B\in\overline{\mathbb F}_p(T)\).
Dividing out the marked divisor three times gives independent sections
of degree
\[
             l=5m+\deg B-9m=m+s+c .
\]

For clarity, \(k\) independent sections on the line of degree \(l<p\)
have a nonzero Wronskian of degree \(k(l-k+1)\) as a section.
Locally its order is the sum of distinct adapted vanishing orders
minus \(\binom{k}{2}\), by the leading Vandermonde determinant with
orders between zero and \(l\). This also proves the degree formula
by the coordinate change for derivative rows, with a common
trivialization factor to the \(k\)-th power and the parameter
derivative to power \(\binom{k}{2}\). Further base points are allowed.

At a critical point no marked divisor was removed locally. In a common
frame the sections are all constant modulo the local parameter to
power \(e\), up to a common unit. Hence the adapted orders are at least
\(0,e,e+1\), a cost of \(2(e-1)\). Over a center \(B=T\) there,
and the bidegree-\((4,1)\) form \(A\) vanishes since its diagonal is
the homogenization of \(z(z^3-1)\) to degree five. Its order is at
least \(e\). Of the two sections given by multiplying it by the two
coordinates of \(T\), a combination gains another \(e\).
The orders are now at least \(0,e,2e\), costing \(3(e-1)\).
Consequently
\[
        3(m+s+c-2)\ge 4m-4+r,\qquad 3c\ge m+2-3s+r.
\]
This supplements the bound \(c-c_0\ge r-s\) in the logarithmic
tangent note, where \(c_0\) counts off-grid, nonboundary critical
points over the centers. On the squared grid the new absolute floor
is 44,739,239 for the quotient map.

### Six fibers

For the inner map of a quadratic outer factor, \(n=8m+8\). The three
simple fibers give six distinct complete simple inner fibers. In a
finite chart, forms \(G(z)-wL(z)\) of bidegree \((9,1)\) have dimension
20 before requiring \((z-a)^3\mid G(z)-aL(z)\) at the six marks.
These are at most 18 linear conditions. Take two independent solutions.
By the same nondegeneracy they remain independent on evaluation.
After removing the triple marked divisor they have degree
\(9m+\deg B-18m=c+8\). At each critical point the two adapted orders
are at least \(0,e\). The two-section Wronskian gives
\(2(c+8-1)\ge 2m-2\), proving the stated bound.

## 2. The second moment block

Let \(g\) generate \(\mu_n\), and choose any three simple full fibers
\(A_1,A_2,A_3\) of size \(m\). Define the integer vector polynomial
\[
 V=(f,h)=(L_1-L_3,L_2-L_3),\qquad
 L_i(X)=\sum_{g^j\in A_i,\ 0\le j<n}X^j.
\]
At infinity use \(t=1/x\) and the three reverse locators
\(U_i=\prod_{a\in A_i}(1-at)\). They are in the same two-dimensional
pencil and have common constant one, so
\(U_i/U_3=1+\lambda_i q\) for \(i=1,2\), with distinct nonzero
constants \(\lambda_i\) and \(q\) of order \(e=e_\infty\).
Indeed any ratio is a projectivity of \(T\) and takes value one here.
The series with coefficient vector \(V(g^j)\) at \(t^j\) for \(j>0\)
is the pair of logarithmic derivatives
\[
 -t\frac{d}{dt}\log(U_i/U_3)=-\lambda_i t q'/(1+\lambda_i q).
\]
Thus the vectors vanish for \(0<j<e\) and **lie on one line for
\(e\le j<2e\)**. At zero use reciprocal roots and \(e=e_0\), giving
the analogous assertions for negative exponents. The two lines can
differ. The value at exponent zero vanishes by equal fiber sizes.

### Norms at a single Fourier level

Let \(\zeta\) be a complex primitive \(n\)-th root, and put
\(M_k=n/2^{k+1}\). Level \(k\) consists of the \(M_k\) roots
\(\zeta^{2^k j}\) for odd \(j\), without repetitions. Use
\[
 W_{ab,k}=\det\big(V(\zeta^{2^k a}),V(\zeta^{2^k b})\big),
 \qquad s(a)=2^{v_2(a)},\quad 1\le a<b\le2a.
\]
Take the norm from the cyclotomic field of level \(k\), including
all \(M_k\) conjugates. Throughout we need only \(0\le k\le11\)
and \(a,b\le6\). Suppose \(W_{ab,k}\ne0\).

Write \(s=s(a), t=s(b)\). Among these conjugates the first
exponent \(2^k a j\) visits every residue of valuation \(k+v_2(a)\)
exactly \(s\) times. The residues form one class modulo \(2^{k+1}s\).
The first column therefore vanishes modulo \(p\) at least
\(M_k E/n-2s\) times, by counting the two first blocks with the end
indices excluded. The second contributes \(M_k E/n-2t\) in the
same way. Double zeros count twice.

At each end there are also the odd integers of the corresponding sign
\[
             e/(2^k a)\le |j|<2e/(2^k b).
\]
Both columns are on the same second-block line. This adds at least
\(M_k(2/b-1/a)E/n-2\) tests. No column counted here was already
zero by the first-block rule, since \(2e\le 2m\le n/2\). These are
distinct signed representatives modulo \(2M_k\). All tests can be
counted in one product by lifting \(g\) to a primitive root over
the \(p\)-adic integers by simple-root lifting, then taking the
indicated powers. Thus the norm has \(p\)-adic valuation at least
\[
 M_k\left((2+2/b-1/a)E/n-(2s+2t+2)/M_k\right).                \tag{1}
\]

Let \(Y\) be the orthogonal projection of the triple of indicator
sums onto the complex plane with coordinate sum zero. Its squared norm
is one third of the sum of the three squared differences. Passing from
this plane to the two differences defining \(V\) scales areas by
\(\sqrt3\), since the row Gram determinant is three. Write
\(H_0=\lceil\log_2(2m)\rceil\) and rescale \(Y\) by \(2^{-H_0/2}\).
Let \(F_k\) be the average squared norm of these rescaled vectors
on level \(k\). By Parseval, disjointness and the zero vector at
exponent zero,
\[
            \sum_{k=0}^{\log_2 n-1}2^{-k-1}F_k=2m/2^{H_0}<1.   \tag{2}
\]
Let \(A_{ab,k}\) be the geometric mean absolute determinant of
the two rescaled columns in an orthonormal basis of the plane, over
the \(M_k\) odd conjugates. If the norm also contains \(2^{b_2 M_k}\)
with \(b_2 M_k\) integral, then (1) gives
\[
 A_{ab,k}\ \ge\ \frac{2^{158((2+2/b-1/a)E/n-(2s+2t+2)/M_k)+b_2-H_0}}{\sqrt3}.
                                                               \tag{3}
\]
On the other hand \(A_{ab,k}^2\le F_{k+v_2(a)}F_{k+v_2(b)}\)
by the determinant bound and AM–GM.

### Adding the antipodal column

Suppose \(E\ge E_*\) in the corresponding row.

| \(n\) | \(m\) | \(E_*\) | \(H_0\) |
|---:|---:|---:|---:|
| \(N\) | \(D\) or \(D+1\) | 93,360,000 | 29 |
| \(N/2\) | \(D/2\) | 45,120,000 | 28 |
| \(N\) | \(D/2\) | 90,240,000 | 28 |

For now assume \(V(\zeta)\ne0\). This already implies \(E<n/10\).
In fact a component nonzero at \(\zeta\) has norm at least
\(p^{E/2-2}\) by the first blocks and at most \(n^{n/4}\).
For the upper bound fold its signed indicator over antipodal pairs.
The folded squared sum is at most \(2(2m)\le n\). Orthogonality
on odd frequencies and AM–GM give the claim. The strict comparison
at \(n/10\) is checked below.

For each odd conjugate start with the rescaled columns at multipliers
\(3,2,4\). Include also the column from multiplier 3 evaluated at
the negative of its argument. Write \(A_*\) for the geometric mean
absolute determinant of this antipodal pair. If that determinant
is nonzero, the norm from level \(k\) receives both first-block
counts, each at least \(M_k E/n-2\), since the shift permutes odd
frequencies. It also gets a factor \(2^{M_k}\) since the columns
agree modulo two before rescaling and projecting. Thus
\[
 A_* \ge 2^{158(2E/n-4/M_k)+1-H_0}/\sqrt3.
\]

Form a two-row matrix with these four columns in the order
\(3,\text{antipode of }3,2,4\), multiplying them by
\(\sqrt2,\sqrt2,\sqrt2,1\), respectively. Half the trace of the row
Gram matrix is at least the square root of its determinant. By
Cauchy–Binet the latter is the Euclidean norm of the six absolute
minors. Average, use the triangle inequality, then bound the
arithmetic means of the minors below by their geometric means.
Shifting \(j\) by \(M_k\) exchanges the first two columns and leaves
the last two unchanged. Writing \(A_{ab}=A_{ab,k}\) gives
\[
  4F_k+2F_{k+1}+F_{k+2}\ \ge\
    2\sqrt{8A_{23}^2+4A_{34}^2+2A_{24}^2+4A_*^2}.             \tag{4}
\]
This holds also with zero minors included. We will also use the
first three columns alone, so the left side loses \(F_{k+2}\)
and only the terms \(8A_{23}^2+4A_*^2\) remain under the radical.

For the pairs \((2,3),(3,4)\) the coefficient of \(E/n\) in
(3) is \(13/6\), and for \((2,4)\) it is 2. Their rounding losses
are at most \(12/M_k\). For \((2,4)\) the additional interval is
empty, so the last two units of loss in (1) may be dropped.
With \(b_2=0\) in (3) we get the following
lower bounds for nonzero minors. The last column divides (4) by seven
and assumes all six minors are nonzero.

| \(k\) | \(A_{23}, A_{34}\) | \(A_{24}\) | \(A_*\) | Weighted average |
|---|---:|---:|---:|---:|
| 0, 3, 6 | 0.981 | 0.200 | 0.400 | 1.0005 |
| 9 | 0.980 | 0.200 | 0.400 | 0.999 |

Through level 11 the nonzero \(A_{23},A_{34}\) are strictly above
0.975 before the factor \(2^{b_2}\).
The [arithmetic probe](../../../scripts/probes/probe_split_pencil_gram.py)
checks the numbers by rounding the exponent of the squared estimate
down to a multiple of \(1/16384\) and using integer powers.

### Exactly parallel antipodal columns

At any start \(k=0,3,6,9\) where \(A_{23},A_{34}\ne0\) but
\(A_*=0\), we get a stronger estimate. Use the second-block
intervals in (1) for the two pairs. In terms of \(y=2^k|j|\)
these are \([e/2,2e/3)\) and \([e/3,e/2)\), disjoint at each end.
In each interval the tested wedge vanishes modulo \(p\).

* If \(V(g^{3\cdot 2^kj})\) is nonzero, the antipodal column
  is proportional to it modulo \(p\) by the exact determinant
  identity. This gives one extra vanishing of that same wedge at
  \(j+M_k\).
* If it is zero, count an additional factor of \(p\) in the
  **other** wedge at \(j\). Even when its even column was counted in
  a first block, both columns now vanish and the two factors multiply.

The shifted indices are distinct and outside the two signed test
intervals. Their odd columns are outside both first blocks since
\(E<n/10\) and the odd frequency is shifted by \(n/2\).
Their even columns are unchanged and in the second block of the
tested wedge. Thus no count duplicates the baseline. The product
\(A_{23}A_{34}\) gains at least a factor
\(2^{158(E/(3n)-4/M_k)}>16\) over the unshifted bounds. It is now
greater than 9, so (4) alone exceeds 8 by AM–GM, paying for all
levels from \(k\) onward in (2).

### When a minor can vanish

Reduce the two entries of \(V\) modulo two in the ring
\(\mathbb F_2[Y]/Y^{M_0}\), with \(Y=X-1\). By swapping the rows
or adding one to the other, arrange the orders \(i<j\), assigning
order \(M_0\) to zero. If both vanish take \(i=j=M_0\).
The integral row operations preserve absolute determinants. At
level \(k\) reduce in the analogous ring truncated at \(M_k\).
Substitution of an odd power preserves each order, while substitution
at an even power multiplies it by its dyadic part, up to truncation.

Put \(v_k=(2i+j)/M_k\). The two terms in the \((2,3)\) determinant
have orders \(2i+j,i+2j\) before truncation. Thus if \(v_k<1\)
the determinant is nonzero and we can use \(b_2=v_k\) in (3).
Indeed multiplication by an element of order \(u\) has nullity \(u\)
in the truncated ring, so its integer norm is divisible by \(2^u\)
by Smith normal form. This gives a full bit for a zero reduction.
The same argument applies to \((5,6)\). For \((3,4)\) the lower
order is \(4i+j\), between \(2i+j\) and \(5(2i+j)/3\), so it is
nonzero for \(v_k<3/5\) with at least the same gain. For \((2,4)\)
the lower order is \(2(2i+j)\), so it is nonzero for \(v_k<1/2\).

Suppose \(v_0<1\). Start at level zero and proceed by triples.
If \(v_k<3/5\) and the antipodal minor vanishes, the preceding argument already pays for the entire remainder. When \(v_k<1/8\), all three ordinary minors are nonzero. Use (4) and the
table, then advance by three levels. If this happens at all four
starts \(0,3,6,9\), their contribution to (2) is at least
\[
         (511/512)(1.0005)+(7/4096)(0.999)>1.
\]
Otherwise stop at the first start with \(v_k\ge1/8\). We still have
\(v_k<1\), since the preceding value, if any, was below \(1/8\).
The remaining energy, normalized by dividing by \(2^{-k}\), must
exceed one in each of the following cases.

* If \(v_k\ge3/5\), the first two levels give at least
  \(A_{23,k}/\sqrt2>0.98\cdot2^{3/5}/\sqrt2>1\)
  by AM–GM with weights \(1/2,1/4\).
* If \(1/4\le v_k<3/5\), keep only the first two terms in (4).
  Dividing by eight gives more than \(0.98\sqrt3\,2^{1/4}/2>1\).
* If \(1/8\le v_k<1/4\), use the first three columns, then the
  disjoint pair starting at \(k+2\). The first contribution is
  greater than \(\sqrt{0.98^2\,2^{1/4}/2+0.2^2}>0.76\).
  Since \(1/2\le v_{k+2}<1\), the second contributes
  more than \(0.975/4\). Their sum exceeds one.

If the early stop used exact antipodal alignment the same conclusion holds. Earlier complete triples each contribute at least their own weight
in (2). This contradiction forces \(v_0\ge1\).

### Exact alignment at the top level

Write \(W_{ab}=W_{ab,0}\). At level zero we have \(b_2=1\)
for \((2,3),(5,6)\) by the order calculation. For either pair,
a nonzero wedge would have \(A_{ab,0}> \sqrt{st}\) by (3).
This is impossible, since \(F_{v_2(a)}/(2s)+F_{v_2(b)}/(2t)<1\)
by (2), so \(F_{v_2(a)}F_{v_2(b)}<st\). Thus
\(W_{23}=W_{56}=0\) exactly.

If \(V(\zeta^2)=0\), each component contains the factor
\(X^{M_0/2}+1\). At exponent four it evaluates to 2. At each
odd exponent this factor has binary order \(M_0/2\). Factoring
it from both columns supplies \(b_2=3/2\) for the pairs \((3,4)\)
and \((4,5)\). Again (3) exceeds \(\sqrt{st}\) and forces both
wedges to vanish. All four strict comparisons are checked by the probe.

When the second level is missing, in each
block of four indices separated by \(n/4\), the two alternating
pairs have identical color counts. Indeed the differences of their
three counts are all equal by the two vanishing folded polynomials,
and a nonzero common difference would need three sites in one
pair. Thus \(m\) is even, and if also \(V(\zeta^4)=0\), the two
alternating four-site halves of any eight-site block have count
differences equal in all colors and even. A nonzero common
difference would need six sites in a half. Equal counts instead
force all color sizes divisible by four, impossible here.
Consequently \(V(\zeta^4)\ne0\) in this case.

## 3. Why exact cyclotomic alignment cannot persist

First assume \(V(\zeta)\ne0\), and let \(\ell\) be its projective
direction. For odd \(j\) write \(\sigma_j(\zeta)=\zeta^j\).

* If \(V(\zeta^2)\ne0\), its direction is \(\sigma_3\ell\) by
  \(W_{23}=0\). At exponent six the direction is \(\sigma_9\ell\).
  By \(W_{56}=0\), the direction \(\ell\) is fixed by
  \(\sigma_{9/5}\), with division modulo \(n\).
* Otherwise the nonzero vector at exponent four is parallel both to
  the one at three and to the one at five. Thus \(\ell\) is fixed
  by \(\sigma_{5/3}\).

In both cases the stabilizer contains all units congruent to one
modulo 16. Indeed \((9/5)^4\) and \((5/3)^2\) are each 17 modulo 32.
Successive squaring increases the valuation of the difference from
one by exactly one. The resulting generator has order \(n/16\).
So the direction is defined over \(\mathbb Q(\eta)\), where
\(\eta=\zeta^{n/16}\).

If the direction is nonrational, it has at least two conjugates.
They remain distinct on reduction at our chosen split prime, as
follows. Expand \(V(\zeta)\) in the relative basis
\(1,\zeta,\ldots,\zeta^{n/16-1}\) over \(\mathbb Q(\eta)\). A
linear equation defining the direction holds separately on each
coefficient vector. Some coefficient vector is nonzero and gives
a representative of \(\ell\) whose entries are sums of at most 16
signed powers of \(\eta\). Each entry has absolute value at most 16
in every embedding. A nonzero determinant between two conjugates
has absolute norm at most \(512^8<p\). This proves the claim and
also prevents the chosen short representatives from reducing to zero. In
particular each \(V(g^j)\) for odd \(j\) is zero or lies on the
reduced line indexed by \(j\bmod16\).

At either end the second block has just one specified line. Among
the eight odd classes modulo 16 at most four can give this line,
by equal orbit multiplicities. The other four or more must have
zero vectors. Counting four classes on each side gives at least
\(E/4-8\) extra zero vectors in addition to at least \(E/2-2\)
in the first blocks. A component nonzero at \(\zeta\) now has
absolute norm at least \(p^{3E/4-12}\), but at most \(n^{n/4}\).
Indeed its folded coefficients at odd powers are antipodal
differences of signed indicators with squared sum at most
\(2(2m)\le n\), so use orthogonality and AM–GM.
The strict reverse numerical comparison holds for all the rows.

The direction is therefore rational. Choose a nonzero rational
linear functional annihilating it. It kills the second level as
well, by the first alignment or by vanishing. Applied to \(V(X)\)
it yields a scalar polynomial divisible by both \(X^{M_0}+1\) and
\(X^{M_0/2}+1\). Its coefficients are constant on every four-site
block since the product is \(1+X^{n/4}+X^{n/2}+X^{3n/4}\).
The coefficients on the three colors and holes are respectively
\(a,b,-a-b,0\), with \((a,b)\ne(0,0)\). At least one color has a
value unique among these four entries. Otherwise every nonzero
value would repeat, incompatible with the zero sum of three entries.
That color would have size divisible by four, again impossible.

Finally if \(V(\zeta)=0\), the three color indicators are individually
antipodally invariant since their pair of differences distinguishes
all four labels. This cannot occur at odd degree. At even degree
the ratio of any two full locators, a projectivity of \(T\), factors
through squaring. Apply the odd-degree row on the squared grid,
with both local indices halved. This proves the stronger bound
in this case and finishes the proof. For polynomial members
the order at zero is at most \(e_0\) and the degree drop from
\(D\) at most \(e_\infty\), by base-point freeness. Since both
indices are positive this gives the two degree consequences.

## Checks and scope

Run [the Fourier checks](../../../scripts/probes/probe_split_pencil_gram.py) and [the plane checks](../../../scripts/probes/probe_split_pencil_tangent_plane.py) with Python 3. The first checks the strict
inequalities by integer powers, both stabilizers, the cyclic jets,
all 65,536 pairs in the order-eight truncated binary ring, the
four/eight-site counting steps, the interval rounding, 2,000 four-column Gram identities, 140 local alignment cases, 2,304 shifted interval cases, and moment blocks on actual cubic
pullbacks and generic affine pencils. The second constructs the
plane series and its Wronskian independently over the second named
prime (which contains the cube roots). On the
[known cubic](quarter-three-heads-32-fibers.md) and its pullbacks
at lengths 16 through 128 it verifies divisibility by the square
of the critical polynomial and the degree budget at infinity.
These finite controls test identities only. Neither computation
searches the production grid. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/SplitPencilGram.lean) checks both Gram identities, numerical energy implications, order comparisons and the plane inequality given the Wronskian bound. The norm and geometric arguments are written.

The estimates leave open, for example, the case of an indecomposable
pencil with unramified ends and many simple critical points off the
grid. They give no general transfer of the characteristic-zero
classification.
