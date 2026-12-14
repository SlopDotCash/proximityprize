# Critical points and derivative ratios of the paired half-rate pencils

For the first prime at the half-rate successor, each triangle pencil required by a punctured four-list has **at least 134,217,717 distinct geometric critical points outside the grid and its two boundary points**. The two companion pencils together require at least **268,435,432 distinct such points**. A further constraint concerns how often their logarithmic derivatives can occur in a prescribed ratio on the two private unit fibers.

These are written necessary conditions. They apply to the indecomposable case without any monodromy premise. They leave open the existence of a pair with many simple critical points, hence also the successor decision. The argument uses the auxiliary map and partial derivative determinant of the [logarithmic tangent argument](half-successor-log-tangent.md). The [existing individual count](half-critical-count.md) also uses coefficient degree almost half the pencil degree. Here we use injectivity before imposing the moving relation to control derivative ratios, then combine the critical sets and count the grid contributions. The proof below includes the auxiliary facts it needs. A second count, including the grid, gives at least **268,435,441** critical points off the two boundary points.

## Input and counts

Use the [punctured four-list criterion](first-prime-punctured-four-list.md) and the [paired pencil formulas](four-fiber-quadratic-characters.md). Work over the algebraic closure of the first field. Put
\[
 n=2^{30},\qquad d=n/4-1=268435455,\qquad H=\mu_n.
\]
We only need the large characteristic bound \(p>100 n^2\). Write \(T,V\) for the two degree-\(d\) pencils in either order. Each has three full simple fibers over \(0,1,\infty\) in \(H\). Let \(R=T/V\), of degree \(\rho\). On the private unit sites \(M\) of \(V\), disjoint from these three fibers of \(T\), we have
\[
 T=R,\quad R\notin\{0,1,\infty\},\quad T'-R'=R V'\ne0.
\]
Indeed the unit fiber of \(V\) is simple and \(T-R=R(V-1)\). In the complete marking delete the shared unit site. The other markings have disjoint unit fibers. Thus \(|M|=d-\delta\) with the parameters below. Let \(c_T\) count distinct critical sites of \(T\) outside \(H\cup\{0,\infty\}\), and likewise for each companion.

| Marking | \(\rho\) | \(\delta\) | Each \(c_T\) at least | Union for a pair at least | Union for all triangles at least |
|---|---:|---:|---:|---:|---:|
| Six doubles | 2 | 1 | 134,217,717 | 268,435,432 | 536,870,862 |
| Five doubles | 2 | 0 | 134,217,718 | 268,435,434 | 268,435,434 |
| Triple | 1 | 0 | 134,217,721 | 268,435,442 | 402,653,163 |

The simultaneous count uses a direct derivative identity. Off the grid both functions are finite and nonzero, so
\[
 \frac{dT}{T}-\frac{dV}{V}=\frac{dR}{R}.
\]
A common critical point there is a critical point of \(R\), costing at least the smaller of the two ramification weights. Thus even the sum of these smaller weights is at most \(2\rho-2\), and the supports are disjoint in the triple case.

There are respectively four, two and three triangles with three distinct intersections. In the five-double case omit triangles containing the missing edge. In the triple case use the outside head and two heads of the triple. For any pair of triangles, their shared two heads can be labeled as the zero and pole classes. In the triple case the shared heads are the outside head and one head of the triple, which gives one unchanged class and a single replacement in the other. The complete and five-double cases change one site in each class. These are exactly the paired formulas above after relabeling. Permuting the three labels of one triangle changes its map by a constant projectivity, preserving its critical divisor. The comparison function \(R\) is a cross ratio of the four polynomials. Under any relabeling it changes by a constant projectivity. Its critical set is therefore the same for every pair. All pairwise intersections of the off-grid supports lie in that one set, so for \(k\) triangles it suffices to subtract \((k-1)(2\rho-2)\) from \(k\) times the individual floor.

## The auxiliary map

Put \(u=x^n\) and define
\[
 L=(u-1)^2 T'/u',\qquad B=T-2T'/(L'/L).
\]
A change of target coordinate by a constant projectivity \(m\) sends \(L\) to \(m'(T)L\) and \(B\) to \(m(B)\), by substitution. Use a finite local target chart. In a source parameter at a point of local degree \(e\) the order of \(L\) is \(e+1\) on the grid, \(e-n\) at the two boundary points, and \(e-1\) elsewhere. This follows from the orders of \(dT\) and \((u-1)^2/du\). Every nonzero order gives a simple log derivative pole with nonzero residue, and order zero occurs only at unramified points. In particular the map is defined and differs from \(T\). The intersections of \(B\) with \(T\) are precisely the grid, the boundary and the remaining critical sites, each with multiplicity \(e\). At every critical point \(B\) therefore has derivative vanishing to order at least \(e-1\) in regular charts. Counting diagonal intersections and using total ramification \(2d-2\) gives
\[
 d+\deg B=n+2+c_T+2d-2,\qquad \deg B=5d+4+c_T.                 \tag{1}
\]

At an unramified grid site with \(T=a\), in the parameter \(t=T-a\) write \(u=1+\alpha t+\beta t^2+O(t^3)\). Then \(L=\alpha t^2+O(t^4)\) because the cubic cancels. Hence \(B=a+O(t^3)\). Use the reciprocal chart at infinity. In particular \(B'=0\) at every grid site with finite target, including the ramified ones.

## Injectivity up to half the pencil degree

Let \(h=\lfloor(d-1)/2\rfloor=134217727\). Take pairs \((G,A)\) of biforms in \(x,z\) of bidegree \((h,5)\). In affine notation impose
\[
 z^3\mid G,\qquad (z-1)^3\mid G-A,\qquad \deg_z A\le2.       \tag{2}
\]
The last condition is the triple contact at infinity. Write \(B=B_0/B_1\) in coprime homogeneous coordinates. Evaluation means the linear map
\[
               (G,A)\longmapsto G(x,T)B_1-A(x,T)B_0.
\]
It is **injective** already under (2).

Suppose a nonzero pair gives zero. No nonzero form of \(x\)-degree below \(d\) vanishes identically on the graph of \(T\), by the primitive equation of that graph. Thus \(A\ne0\) and \(B=G(x,T)/A(x,T)\). Form
\[
                     N=G_x A-G A_x .
\]
This is a form of bidegree \((2h-2,10)\), since the top terms in the differentiated coordinate cancel. Equivalently the determinant is a differential in the source variable with values in the squared bundle. It is nonzero. Otherwise \(G/A\) would be independent of \(x\), since after cancellation the numerator and denominator have degree below \(p\) over \(K(z)\). A constant-in-\(x\) rational map of degree at most five would give \(\deg B\le5d\), contradicting (1).

Condition (2) supplies nine factors in \(z\), three at each of the fixed values, in \(N\). After removing them the resulting nonzero form has bidegree \((2h-2,1)\). It cannot vanish identically on the graph since \(2h-2<d\).

On the other hand, at a critical point of \(T\), the restriction of \(N\) to the graph vanishes to order at least \(e-1\). Indeed the total derivative determinant of the evaluated pair has this property by the local calculation for \(B\), with any common local factor contributing twice its order. Subtracting the relative \(z\)-derivative determinant times the local derivative of \(T\) preserves the bound. This computation uses regular charts and local frames, whose derivative terms cancel in the determinant. The nine removed factors are units at every critical point by simplicity of the three full fibers. This would force
\[
                    2d-2\le 2h-2+d,
\]
contradicting \(2h<d\). This proves injectivity, including for pairs with common factors.

## The dimension gain from the companion

Under (2), set \(P(z)=z(z-1)\) and \(D=(G-zA)/P\), of degree at most three in \(z\). Impose the single further polynomial identity \(D(x,R)=0\). Clearing the denominator of \(R\) to the third power costs at most \(h+3\rho+1\) linear conditions. Thus the subspace has dimension at least
\[
 (12-9)(h+1)-(h+3\rho+1)=2(h+1)-3\rho .
\]
Its evaluations all vanish on a common divisor of degree \(9d+d-\delta\). Indeed the three fixed fibers each give order at least three at every site by the auxiliary map calculation and (2). The moving sites give at least one by \(B=T=R\). Since the evaluation degree is \(h+5d+\deg B\), injectivity forces
\[
 2(h+1)-3\rho\le h+5d+\deg B-(10d-\delta)+1
                 =h+c_T+5+\delta .
\]
This gives the individual floors in the table,
\[
                     c_T\ge h-3-\delta-3\rho .                   \tag{3}
\]
The moving constraint costs only one copy of the coefficient space while supplying almost \(d\) further zeros. Without it the same count gives \(c_T\ge 2h-d-2\), which is vacuous.

## A fixed-value test for the derivative ratio

On \(M\) define the finite ratio
\[
  \lambda_T=\frac{T'}{T'-R'}=\frac{T'/T}{V'/V}.
\]
For **any** rational \(q(x)\) of degree \(t\) with \(t+4\rho\le h\), let \(m_q\) count sites of \(M\) where \(q\) is finite and equals \(\lambda_T\). Then
\[
                     m_q\le c_T+4+\delta+4\rho+t.                \tag{4}
\]
In particular the number of critical sites of \(T\) on \(M\) is at most \(c_T+13\). A constant logarithmic derivative ratio on the entire companion private class would force \(c_T\ge d-14\) in the complete pattern. The reverse test applies to the reciprocal ratio on the other private class by interchanging the pencils.

To prove (4), take the three-dimensional space of constant pairs satisfying (2). It has dimension exactly three. In fact the possible cubics \(D=a z^3+b z^2+c z+f\) satisfy \(-2a-b+c+2f=0\). For a given cubic the quadratic \(A\) must equal \((1-z)D\) modulo \(z^2\) and \(-zD\) modulo \((z-1)^2\). The four interpolation data satisfy the quadratic compatibility condition precisely under the displayed linear relation. Then \(G=zA+PD\).

In any constant basis let \(\mathbf D,\mathbf A\) be the rows of cubics and quadratics. Seek coefficients killing both rows
\[
 \mathbf D(R),\qquad P(R)\mathbf D'(R)+q\mathbf A(R),
\]
where the prime differentiates in \(z\). Their cross product divided by \(P(R)\) has entries of degree at most four in \(R\) and at most one in \(q\) before substitution. Indeed \(\mathbf D\times\mathbf D'\) has degree at most four by leading cancellation, and \(\mathbf D\times\mathbf A\) is divisible by \(P^2\) by the two interpolation congruences. If the cross product vanishes identically, the first row is nonzero since \(R\) is nonconstant, so a kernel vector of degree at most \(3\rho\) follows using that row alone. In either case clearing denominators gives a nonzero pair of \(x\)-degree at most \(t+4\rho\) satisfying both equations identically.

Its evaluation is nonzero by injectivity. At a moving site the expression in the finite chart is
\[
              P(T)D(x,T)+(T-B)A(x,T).
\]
Its first derivative at the site equals
\[
            (T'-R')P(R)D_z(x,R)+T'A(x,R)
\]
because \(D(x,R)=0\) identically and \(B'=0\). This vanishes at every counted match, even when the pair specializes to zero. Count these extra zeros in addition to the common divisor of degree \(10d-\delta\) to obtain (4).

## Counting critical points on and off the grid together

Write \(T=I/J\) with coprime degree-\(d\) homogeneous coordinates,
dehomogenized in \(x\). Use the orientation with the shared pole
class changed between the two triangles. For the triple pattern take
the outside head as the pole class. Put \(v=(I,J)^t\),
\(W=I'J-IJ'\), and define the rational function \(b\) by
\[
              x^n-1=b\,I J(I-J)(I-RJ).
\]
The zeros and poles of \(R\) are simple and lie on the grid.
Off the grid and the boundary \(b\) is a unit, since the last
factor is \(JR(V-1)\) and all three fixed fibers of either pencil
lie on the grid. On \(M\) the last factor vanishes simply and
the other three are units, so \(b\) is a unit there as well.

A logarithmic derivative of this product detects a critical point by
a pole of \(W'/W\). We want a single expression that vanishes over
all three fixed values. The three conditions on the coefficient row
of \(v'\) are linear, one for each fixed value. The following row
satisfies them, with a quadratic correction for the variation of \(R\).

For \(r=R\) define
\[
 U=5-5r-r^2,\quad V_0=1+5r-5r^2,\quad w=-1+7r-r^2,
\]
\[
 \ell(y)=(3V_0y_1-(1+r)Uy_2,\;-(1+r)V_0y_1+3rUy_2),\quad
 Q(y)=\ell(y)y,\quad
 K_2(y)=Uy_2^2+(-w-U)y_1y_2 .
\]
Set
\[
 q_0=\frac16\left(\frac{W'}W+2\frac{b'}b-\frac{n-1}x\right),
 \qquad E=\ell(v)v'+q_0Q(v)+R'K_2(v).
\]
At a fixed-fiber site where R is finite and distinct from that fixed value, E is regular and zero. In the finite chart z=T, put f(z)=z(z−1)(z−r). At a=0 or 1 write
\(f=\lambda(z-a)(1+\kappa(z-a)+\cdots)\).
The second derivative divided by the first for bJ⁴f(T) gives
\[
 (n-1)/x=2b'/b+6J'/J+W'/W+2\lambda'/\lambda+2\kappa T'
\]
using T'=W/J². Thus
\(3(J'/J+q_0)+\kappa T'+\lambda'/\lambda=0\).
For a=0 one has λ=r and κ=−(1+r)/r, and for a=1 one has λ=1−r and κ=(2−r)/(1−r). The expression E/J² gives these relations multiplied by rU and (1−r)w respectively, since ℓ(1,1)=w(2−r,1−2r). At infinity use J/I and f replaced by z(1−z)(1−rz), giving λ=1 and κ=−(1+r), with multiplier \(V_0\). This is where the moving target enters the fixed-contact calculation.


In this calculation \(b\) is a unit at each indicated site, since
the vanishing fixed factor is simple and \(I-RJ\) is a unit.
There are exactly \(\rho+\delta\) fixed sites omitted by this rule.
In the notation of the [paired formulas](four-fiber-quadratic-characters.md)
these are the exchanged pole \(d_0\) (called \(d\) there), the
exchanged zero if present, and the shared unit if present.
The second pole of \(R\), if present, is an exchanged zero of \(V\)
outside the fixed fibers of \(T\). At the exchanged zero or the
shared unit, \(Q(v)=0\) since \(T=R=0\) or \(T=R=1\).
Thus even if \(b\) has a pole there, \(E\) is regular.

At \(d_0\) the companion \(V\) is finite, nonzero and different
from one. Consequently \(I-RJ=I(1-1/V)\) is a unit. Here \(b,W\)
are units. In the parameter \(t=x-d_0\), write
\(y=J/I=s t+O(t^2)\) and \(R=k/t+O(1)\) with \(sk\ne0\). Then
\[
 E/I^2=\ell_2(1,y)y'+(q_0+I'/I)Q(1,y)+R'K_2(1,y).
\]
The coefficient of \(t^{-3}\) is \(5sk^3+0-2sk^3=3sk^3\).
In particular \(E\) is nonzero. This uses a site already imposed by
the list shape, with no genericity hypothesis.

Let \(g_T\) count critical points on \(M\). Away from zeros and poles
of \(R\), all log derivative poles are at most simple. Away from the
grid and boundary they can come only from critical points. On \(M\)
only its \(g_T\) critical points can contribute. The other
\(4+\delta\) grid sites outside the fixed fibers and \(M\) cost at
most one each, plus the allowance for poles of \(R\). That allowance
is three per pole. Indeed the coefficients of \(\ell,Q\) have
degree at most three in \(R\) and those of \(K_2\) at most two, so
\(R'K_2\) has pole order at most four. The exceptional fixed pole
has order exactly three as calculated above. The source zero costs
at most one. At infinity \(R\) is regular, \(R'=O(x^{-2})\), and
the log derivatives are \(O(x^{-1})\), giving order at most \(2d-1\).

Comparing zeros and poles now gives
\[
       3d-\rho-\delta\le 2d+3\rho+4+\delta+c_T+g_T,
 \qquad c_T+g_T\ge d-4-4\rho-2\delta.
\]
In the three rows of the table this gives **268,435,441**,
**268,435,443** and **268,435,447** respectively. The private
set \(M\) is the set of errors private to the omitted fourth head.
These sets are disjoint for different triangles. For the six-double
pattern the union over the four triangles, including these grid sites,
therefore has size at least \(4(d-14)-6=1,073,741,758\).
This counts geometric critical points, which may lie outside the base field.

## Limits and verification

The arguments exclude concentrated ramification and, at lower critical counts, exclude coincidence with low-degree derivative ratios on too much of a private class. They do not force either concentration or such coincidence for indecomposable pairs. The total available weight per pencil is \(2d-2=536870908\), well above (3). The overlap estimate leaves room for disjoint critical supports. The number of available sites in a private unit fiber is already below the right side of (4) when \(c_T\ge d\). There is no contradiction in that range from these inequalities.

Run [the probe](../../../scripts/probes/probe_half_successor_critical_points.py) with Python 3. The script checks the interpolation basis, moving minors, auxiliary degrees, jets and slope cancellation on the actual complete pair over the sixteen nonzero elements of the field of order 17, and on a cubic three-fiber control at the first prime with two fitted moving sites. The cubic is the one from [quarter-three-heads-32-fibers.md](quarter-three-heads-32-fibers.md). Its fitted contacts do not imply a full companion. Synthetic graph matrices separately check the dimension calculation at three larger degrees, and exact integer arithmetic recomputes the table. These finite controls verify algebra, without extrapolating a small-field verdict. The same probe tests the connection on 144 rational local expansions and checks the exchanged pole coefficient. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/SplitPencilGram.lean) checks the two numerical implications from the dimension and pole bounds. The geometric inputs remain written.
