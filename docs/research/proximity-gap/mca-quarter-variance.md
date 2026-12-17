# A variance test for the quarter-rate surface correction

At \(n=2^{30}\), \(k=n/4\), \(p=2^{30}(2^{129}+13)+1\) and tolerance
\(2^{-128}\), the first failing MCA count on any injective grid is at
least **536,020,001** at every positive width. This improves the
[previous written floor](mca-center-layers.md) by **70,000 errors**.
This is a written proof with a finite integer replay. It uses the
earlier surface intersection estimates, including the
[factor quotient](mca-factor-quotient.md),
[mixed slope calculation](mca-mixed-slopes.md) and
[negative curve alternative](mca-nef-alternative.md).
The matching failure remains open.

## Accounting for aligned sites

Use the setup of the [center layers proof](mca-center-layers.md).
Here \(e=536020000,\ t=n-e,\ d=k-1,\ K=67500\).
The primary order is 204 with drop one and the companion order is 318
with drop two, on \(h=\min(j,40)\) cropped cores for \(j\) rich heads.
The unconditioned companion caps are 66,773 and 637. Thus \(j\le637\).
Use the original strict assignment and reassignment of sections and the
same two core sizes \(C\). In the full branch \(j\ge3\) and every core
has size at least \(C=t-1\). Otherwise take \(C=t-1-\lfloor e/K\rfloor\).

When \(j\ge3\) the heads are collinear. Write their primitive direction
as \((a_0,b_0)\) of degree \(h_0\).
Count a site as covered whenever the received pair belongs to the affine
line through the rich heads with this direction, including sites without
an actual owner. This line is defined even where all heads coincide
since the two primitive components have no common root. Put \(o\) equal
to the number of remaining sites. This convention preserves every use
of coverage. At a covered site there is at most one fresh scalar on the
rich heads, the moving-center substitution still gives a constant value,
and the transverse determinant still vanishes at regular covered hits.
Every cropped core lies in the covered set. Thus both the standard
head price and the deficient-head saving remain valid with this \(o\).

Use the same bands \(L\le o\le O\) as in the center layers proof, with
extra breakpoints. Where the band gives an upper bound on \(h_0\),
intersect it with the additional height intervals in the verifier.
For a missing upper endpoint use \(d\). Apply the centered column
count and the two-endpoint row check with the resulting upper endpoint,
or retain the ordinary bound. Write \(h_-\) for the lower height endpoint.

## The factor and slope estimates

For each active irreducible nonlinear factor of plane degree \(m\),
value degree \(b\), weight \(W\) and total ordinary order \(I\), apply
the four local quotient tests of the
[factor-quotient argument](mca-factor-quotient.md#excluding-large-plane-degrees-and-weights).
Take \(r\in\{422,800\}\) and for each use both plane increments
\(\lfloor(rt-1)/d\rfloor,K\). Subdivide \(bd\le W<bt\) into consecutive
integer intervals of length \(d\), shortening the last. Use the same
tangent inequality and endpoint tests as there. For \(2\le b\le408\)
each positive surplus pays at most \(2050m+Kb\) by the value resultant.
Otherwise the surviving intervals give a plane cap \(m_b\), a weight
cap \(w_b\) and \(I\ge1.98W\). The verifier recomputes all three
conclusions, taking separate maxima for the two caps.

The two slope equations have respective parameters
\((l,q,a,y)=(7,2,14,204),(9,3,18,75)\) in the notation of the
[mixed slope proof](mca-mixed-slopes.md#slope-equations). Their
column surpluses are 558,977,885 and 637,525,675. If a proper slope
resultant applies, it costs at most \((6b+18)m+204b\). For
\(b\le14\) use the small-degree estimate of the center layers proof
and pay separately for exclusions. For \(15\le b\le78\) use the
first slope equation. Above \(78=2\cdot18+3\cdot14\) apply the
common-factor and cofactor argument from the mixed proof. Thus for
actual first slope degree \(i=1,2\) the caps are
\[
 c=15-i,\quad Q=7-i,\quad T_*=7t-1+i-(i-1)d,\quad
 Y_*=\begin{cases}205-i&b\le78,\\77-i&b>78.\end{cases}
\]
Above 78 add \((m+b^2)(7t+1)+28b(w-bd)\), with \(W\le w\).
Without the correction below use the original
[integer majorant](mca-uncovered.md#integer-majorant) with
\(I-W\ge0.98W\).

## Choosing larger site corrections

Let \(j\ge3\). Use the projective bundle and common normal model of the
[negative curve proof](mca-nef-alternative.md#clipping-the-correction-at-high-degree).
To avoid confusing the value degree with a line bundle, write
\(\mathcal D=H+dF,\ H_Z=H-E_\infty\). The required nef class is
\[
 P_G=(m-b)H_Z+(b-1)\mathcal D+(W-bd)F-\sum_x\lambda_x E_x,
 \qquad \lambda_x=\min(f(b-1),(i_x-1)_+).
\]
Use it for \(b>96\) and the positive rational \(f\) selected below.

Suppose an integral curve \(E\) has \(P_GE<0\).
The unchanged vertical and infinity tests of the cited proof give
\(u=FE>0\), \(HE\ge H_ZE\ge0\), and
\(0\le y_x=E_xE/u\le1\). Put \(s_E=\sum_x y_x\). Negativity implies
\[
                 d\le\mathcal D E/u < f s_E .
\]
If \(E\) is outside a rich head, the restriction of that head's equation
has class \(\mathcal D\) and contains every marked received line in its
core. Thus \(\sum_{x\in C_i} y_x\le\mathcal D E/u\) for the cropped core
of any such head.

Take \(f=33/100\). Then \(s_E-\mathcal D E/u>(1-f)d/f>n-C\), so every
rich head contains \(E\). To allow larger \(f\), put \(r=j-1\).
Unless at least two rich heads contain \(E\), choose \(r\) not containing
it and let \(w_x\) count the chosen cropped marks. With \(\mu=rC/n\),
\[
 \sum_x(w_x-\mu)^2\le V=rC+r(r-1)d-(rC)^2/n,\qquad
 \sum_x w_x y_x < r f s_E .
\]
For \(C/n>f\), subtract the means in the scalar product. Since
\(\sum_x(y_x-s_E/n)^2\le s_E(n-s_E)/n\), Cauchy gives
\[
           (\mu-rf)^2s_E n < V(n-s_E).
\]
This contradicts \(s_E>d/f\) whenever
\[
              d(\mu-rf)^2n\ge V(fn-d).                     \tag{1}
\]
For each \(j,C\) the verifier checks the higher choices from \(34/100\)
through \(41/100\) against (1) and the mean condition. It uses the
largest passing choice, or just \(33/100\) if none pass.

When two rich heads contain \(E\), the generic point in the projective
plane is their common point. Projection gives
\(H_Z E=h_0 u\), as in the negative curve proof. Over any site this point
has scalar coordinates \([b_0:-a_0]\) by coprimality, and its value
coordinate is obtained by evaluating any rich head there.
Consequently a site with \(y_x>0\) must be covered in the present
sense. Thus \(s_E\le n-L\), while
\(\mathcal D E/u\ge d+h_0\). A necessary inequality for negativity is
\[
 (m-1)h_0+(W-d)< f(b-1)(n-L).
\]
It follows that \(P_G\) is nef when
\[
          (m-1)h_- \ge (b-1)(f(n-L)-d).                    \tag{2}
\]
Split the integer plane degrees at the two thresholds in (2) and use
the larger available \(f\). If neither applies, \(h_-=0\) or \(b\le96\),
keep the unmodified bound.

## Graph price with the new correction

Write \(l=f(b-1)\), \(h'=b/2>l+1\), \(\kappa=1.98\).
The moment inequality of the factor quotient proof gives
\[
 R(W)=
 \frac{(2W-bd)(b-1)+n(h')^2-(2h'-1)\kappa W}{4(h'-l-1)}
 \ge \sum_x (l+1-i_x)_+ .
\]
This follows by applying \(4(h'-l-1)(l+1-i)_+\le(i-h')^2\)
and using \(I\ge\kappa W\). Hence
\[
 \sum_x\lambda_x\ge nl-R(W),\qquad
 \sum_x i_x\lambda_x\ge\kappa W l-(l+1)R(W).
\]
Apply the signed graph inequality exactly as in the clipped calculation.
Before the mixed correction the linear coefficient and the constant
term of the graph price are bounded respectively by the maxima of
\[
\begin{aligned}
 2cW+2b(T_*-cd)+n-T_*-Q(\kappa W+nl-R(W)),\\
 2b(Y_*-c)W+b^2((2c-Y_*)d-T_*)
 -(Y_*-Q)(\kappa W l-(l+1)R(W)).
\end{aligned}
\]
Both are affine in \(W\), so evaluate at \(bd,w\). Round \(R\) upwards
to a multiple of \(1/1000\), and the two sums down, at each endpoint.
This can only increase the bound. The mixed correction applies unchanged
since \(0\le\lambda_x\le i_x\).

## Combining the charges

Keep the [rank determinant and multiple miss thresholds](mca-center-layers.md#several-thresholds-for-the-same-misses).
Use the determinant for \(j\le2\) and for \(j=3,b\le35\).
The terminal degree is 22 at \(j=2\), 26 otherwise. In transverse cases
split the plane interval also at one above each relevant auxiliary plane
cap before charging the corresponding resultant.

Use an affine price \(2050m+f_b\) for each active factor. At \(b=1\)
take \(f_1=K\). For \(b\ge2\) include \(Kb\) for the four quotient
tests and \(204b+(6b+18-2050)_+\min(m_b,S)\) for proper slope
resultants among the survivors. Start with the weight cap
\(\min(w_b,204t-hd-1)\). For the transverse comparison take additional
drop-one ordinary equations at the orders listed in the verifier,
keeping only strictly positive surplus slopes. Each new weight cutoff
partitions the remaining weights. Above the cutoff a proper resultant
is forced, so take the lesser of its price and the graph price from
the previous cap. At and below the cutoff use the smaller weight cap.
On each integer plane interval the maximum of the lesser of two affine
fees occurs at an endpoint or an integer adjacent to their crossing.
This comparison is valid separately for each of the two possible slope
degrees. Take \(f_b\) to cover all resulting fees after removing \(2050m\).

Use the [integer allocation](mca-factor-quotient.md#the-finite-allocation)
\(D_0=0,\ D_i=\max_{1\le b\le i}(D_{i-b}+f_b)\).
With primary and companion caps \(s,v\) and \(S,B\), and rich head
price \(J\), the bill is at most
\[
            J+2050S+\max_{0\le i\le v}((s-S)(B-i)+D_i).
\]
Indeed \(2050\ge B+v\) throughout. All endpoint and plane comparisons
use integers.

## Replay and scope

Run the [integer verifier](../../../scripts/probes/probe_mca_quarter_variance.py)
from the project root.

~~~sh
python3 -B scripts/probes/probe_mca_quarter_variance.py
~~~

The two slope surpluses, all quotient comparisons and every price
comparison run with integer arithmetic. The 83,935 quotient intervals
leave 8,005 survivors. The two branches give the following full counts.

| Branch | Feasible head counts | Site bands | Height tests | Rank tests | Transverse tests |
|---|---:|---:|---:|---:|---:|
| Full | 313 | 1,211 | 3,133 | 214,052 | 5,771,571 |
| Ordinary | 319 | 1,217 | 3,142 | 361,408 | 5,782,547 |

The largest bill is **2,145,525,669**, below \(2n\) by **1,957,979**.
It occurs at eleven rich heads with \(83,425,142\le o\le83,791,808\)
and \(500,000\le h_0\le799,999\). Width reduction and monotonicity
give the stated first-failure bound. The surface geometry and numerical
assembly remain outside Lean.
