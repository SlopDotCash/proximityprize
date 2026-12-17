# A negative curve supplies a tangent test at half rate

At the second prime \(p=2^{30}(2^{129}+13)+1\), length \(n=2^{30}\),
dimension \(n/2\), and tolerance \(2^{-128}\), first MCA failure
is at least **314,030,001** on every injective grid in every positive
width. This is a written improvement by 10,000 over
[ordinary quotient interpolation](mca-factor-quotient.md).
The exact threshold remains open.

The previous graph estimate removes some site multiplicities from
the gradient. Removing more might destroy nefness. But a curve of
negative degree for this new divisor must meet many of the received
lines. The tangents we need to count either pass through its generic
point, or lose enough agreements there to pay for their number.
With several rich heads we also get a small upper bound on the
degree of their common direction.

## Parameters and inputs

Keep the notation and argument of the [quotient proof](mca-factor-quotient.md),
with
\[
 e=314030000,\quad t=n-e=759711824,\quad d=n/2-1,\quad
 K=150000,\quad C=t-1-\lfloor e/K\rfloor=759709730 .
\]
Use ordinary orders \(285,470\) with drops 1 and 2 on
\(\min(j,40)\) cropped cores when there are \(j\) rich heads.
The unconditioned companion caps are \(109840,665\), so \(j\le665\).
The primary value cap is at most \(403\). Use the four quotient
tests with orders \(472,1050\), respectively, and both scalar
increments in that proof. They give the same alternative between
a price of \(1900m+135000b\) and caps \(m\le m_b,W\le w_b\),
including \(I\ge1.4W\) for \(b\ge50\).
Here \(m,b,W\) are plane degree, value degree and weight of an
active irreducible \(G\), and \(I=\sum i_x\) sums its ordinary
site orders. Work in the coordinate chart of the
[graph proof](mca-uncovered.md#2-one-effective-divisor-for-three-costs)
for the charges, carrying over these intrinsic site orders and caps.
Use exactly the same slope boards as the quotient proof.
Their respective surpluses at orders 10, 17 and 11 are
\(9114946141,15067614243,56316653925\).

On the common normal model denote by \(H,F,E_\infty,E_x\)
the plane, base fiber, infinity exceptional and site exceptional
classes as in the [intersection calculation](mca-tangent-rank.md#4-intersecting-the-slope-and-gradient).
Put
\[
 D=H+dF,\qquad H_Z=H-E_\infty,\qquad
 D_G=(m-b)H_Z+bD+(W-bd)F,\qquad
 M=D_G-\sum_x\lambda_x E_x .
\]
The site centers miss \(E_\infty\). Always take
\(0\le\lambda_x\le(i_x-1)_+\), allowing rational coefficients.
The corrected gradient sections then exist with the indicated
orders. With rational coefficients take a common tensor power
and divide the resulting numerical inequalities back. All statements
of effectivity below can equivalently be read as inequalities of
orders along prime divisors.

If there is no retained label after excluding common affine roots
of \(G,G_Y\), the original \(2bm\le1900m\) resultant suffices.
Otherwise use the original tangent, pole and loss calculations.
At the generic coordinate the presence of a retained smooth point
gives geometric integrality as in the
[rank proof](mca-tangent-rank.md#5-counting-all-ranks-of-a-tangent-determinant).

## Small value degrees

For \(2\le b\le15\) keep the original exclusions and take the
usual weights supported on one strict \(t\)-set with sum \(W-t\).
They exist since \(W\ge bd>t\) and the sum of \(i_x\) there
exceeds \(W\). Then \(M\) is nef. Write \(A\) for the pullback
of the ordinary slope hyperplane class. As in
[the small-degree argument](mca-center-layers.md#the-small-value-degrees),
the corrected \(G_Y\) pays for pole components and contracted lost
hits. Indeed both \(G_Z,G_Y\) have site order at least \(i_x-1\)
when \(i_x>0\), and the tangential derivative
\(G_Z+u_1(x)G_Y\) has order at least \(i_x\). This leaves the extra
unit for a loss on a component of positive site order. With the
residual line intersections charged by \(nm\), this gives
\[
               \sum_z(c_z+\ell_z)\le MA+nm .
\]
Both \(G_X,G_Y\) also obey the caps of \(D_G\) and the site
corrections, so \(M-A\) is effective by division by a nonvanishing
slope coordinate. This works even if \(G_X=0\), as \(G_Y\ne0\).
Thus \(MA\le M^2\). Using the strict surface
\(D_G-\sum i_x E_x\) and the intersection table,
\[
 M^2=D_G^3-m\sum_x(2i_x\lambda_x+\lambda_x^2)
                         +\sum_x i_x\lambda_x^2
 \le 3bm(2W-bd)-(3m-b)(W-t)^2/t .
\]
Here \(D_G^3\) is the ambient cube, \(i_x\le b\),
\(i_x\lambda_x\ge\lambda_x^2\), and Cauchy applies on the chosen
\(t\)-set. The right side increases for \(bd\le W<bt\)
since \(6bm>2(3m-b)(W-t)/t\). Evaluate at the available weight cap
\(w\), round the coefficient of \(m\) and the constant up separately,
and add \(nm\). As before, pay separately for \(2bm\) exclusions.

## Clipping the correction at high degree

For \(16\le b\le250\) use the graph price of the quotient proof.
For \(b>250\) use
\[
 f=\begin{cases}571/1000&j<3,\\555/1000&j\ge3,\end{cases}
 \qquad l=f(b-1),\qquad
 \lambda_x=\min(l,(i_x-1)_+).
\]
First suppose \(M-D\) is nef. Use the
[signed graph charge](mca-uncovered.md#integer-majorant) and the
[mixed slope correction](mca-mixed-slopes.md#effect-on-the-graph-intersection).
The former uses the choice of weights only for nefness, local
orders and estimates of two sums. The latter requires
\(\lambda_x\le i_x\) for its loss estimate. In particular it
does not require the weights to be supported on a single hit set.

For clarity, before the mixed correction the coefficient of \(m\)
and constant term bounding \(dN_0+\sum_z(c_z+\ell_z)\) are
\[
 \begin{aligned}
 &2cW+2b(T_*-cd)+n-T_*-Q(I+\textstyle\sum_x\lambda_x),\\
 &2b(Y_*-c)W+b^2((2c-Y_*)d-T_*)-(Y_*-Q)\textstyle\sum_x i_x\lambda_x .
 \end{aligned}
\]
These follow by expanding \((M-D)N+nm-I\) and dropping
\(-I\) and \(-Y_*W+QI\le0\). The slope parameters are those of
the mixed calculation with \(a=14,y=98\), so for actual degree
\(k=1,2\) use \(c=15-k,Y_*=99-k,Q=10-k\) and
\(T_*=10t-1+k-(k-1)d\).

Write \(h=0.7b>l+1\).
By \(4(h-l-1)(l+1-i)_+\le(i-h)^2\) and the
[factorial moment](mca-factor-quotient.md),
\[
 \sum_x(l+1-i_x)_+\le
 \frac{(2W-bd)(b-1)+nh^2-(2h-1)1.4W}{4(h-l-1)} .
\]
Use the larger endpoint at \(W=bd,w\), rounded up to a multiple
of \(1/1000\), and call it \(R_0\). The clipped sums satisfy
\[
      \sum_x\lambda_x\ge nl-R_0,\qquad
      \sum_x i_x\lambda_x\ge1.4lbd-(l+1)R_0 .
\]
Indeed any positive deficit \(l-\lambda_x\) has \(i_x<l+1\).
Use these lower bounds and \(I\ge1.4W\) in the two terms,
take the larger endpoint of each affine expression and add the usual
\((m+b^2)(10t+1)+28b(w-bd)\) mixed correction.

## A negative curve

If \(M-D\) is not nef, take an integral curve \(E\) on the model
on which its degree is negative. It cannot be contracted to a point
on the ambient blow-up because all the classes here are pulled back.
The vertical test of the [gradient estimate](mca-tangent-rank.md#a-nef-bound-for-the-gradient)
still works. On a site exceptional surface the ruling coefficients
are \(m-1,\lambda_x\) with \(m-1\ge\lambda_x\); on the strict fiber
a curve of plane degree \(c'\) away from the exceptional locus
loses at most \(c'\lambda_x\le c'(b-1)\). Elsewhere the uncorrected
classes \(H_Z,D,F\) are generated, and \(E_\infty\) misses the
sites. A curve contained in \(E_\infty\) therefore has nonnegative degree as well. Hence \(u=FE>0\), the image is outside \(E_\infty\) generically
and \(HE\ge H_Z E\ge0\). In particular
\[
 D E\ge du,\quad 0\le E_xE\le u,\quad
 s=\frac1u\sum_x E_x E\le n .
\]
The upper bound at a site uses the effective strict fiber.
Negativity gives
\[
 (m-b)H_Z E+(b-1)D E+(W-bd)u
 <\sum_x\lambda_x E_x E\le f(b-1)su .
\]
Consequently \(s>d/f\), \(DE/u<fs\), and
\[
              s-DE/u>(1-f)d/f .
\]

For a retained label \(z\), its tangent line in plane coordinates
\([T_0:Z:Y]\) has equation
\[
       Y-P_zT_0-(Z-zT_0)V_z=0 .
\]
After clearing the poles of \(V_z\) it is a section of class
\(D+c_zF\). Indeed \(P_z\) has degree at most \(d\) and the velocity
has growth at infinity at most \(d\) in the chosen chart. At each
regular selected hit with \(V_z(x)=u_1(x)\), the section vanishes
on the entire received line, hence along the pulled-back \(E_x\).
If it does not vanish identically on \(E\), restriction gives
\[
       DE+c_z u\ge (s-e-\ell_z)u,\qquad
       c_z+\ell_z > d/f-d-e .
\]
The calculation uses only intersection degrees, so requires no
rationality or separability of the projection of \(E\).
If the line contains \(E\), it passes through a fixed geometric point
of the generic fiber, also when that point is at plane infinity.
The proper linear polar test of the rank proof bounds these labels
by \(2bm\). Equivalently, intersect the generic curve with its polar
at this point. A nonlinear geometrically integral plane curve of degree
\(m<p\) cannot have zero polar there, since after a linear change
the vanishing partial would make its homogeneous equation binary.
The polar has plane degree at most \(m-1\) and value degree at most
\(b\), giving the stated bound by the degree count in \(Y,Z\).

When \(j<3\), take \(g=\lfloor d/f\rfloor-d-e=89328355\).
Use the old graph price \(P_b(m)\) with the original strict-set
weights, independently of the failed nef test. Then
\(N_G\le2bm+P_b(m)/g\), since \(0<g\le d\) includes the excluded
labels via the horizontal charge.

When \(j\ge3\), each rich head is itself a line of class \(D\)
containing at least \(C\) received lines. It must contain \(E\),
since otherwise \(DE/u\ge s-(n-C)\), contrary to
\((1-f)d/f>n-C\). Two distinct heads determine one point
over the generic coordinate. In the notation of the
[moving center](mca-moving-center.md#an-interpolation-board-with-a-moving-center),
its projection \([T_0:Z]=[b_0:-a_0]\) is given by the coprime
direction pair \(a_0,b_0\) of degree \(h_0\).
The resolved projection has class \(H_Z\), so \(H_Z E=h_0u\)
by equality of the two morphisms on the normalization of \(E\).
This includes \(b_0=0\), in which case the projection is constant.
If \(m>206b\), negativity now forces
\[
                  h_0< (fn-d)/205 < 289000 .
\]
Use a single unconditioned moving-center equation of order 520,
height cap 289000 and uncovered bound \(O\) at the top of the band.
The verifier checks the column and row sums by the original
moving-center test, retaining the ordinary board if preferable.
Its plane cap \(s_c\le110400\) and value cap 735 give a proper
resultant price covered by \(1900m+135000b\). Otherwise \(G\)
divides the equation. Thus in the negative case we can use the
old graph and transverse prices with
\(m\le\max(206b,s_c)\), also covering \(m\le206b\) without a
height assumption.

## Integer allocation

Use the [same uncovered bands and miss cutoffs](mca-factor-quotient.md)
and fee recurrence, with a drop-one extra ordinary equation of order
245. If its weight cap cuts down \(w_b\), test both cases. In the
divisible case use the smaller weight cap, omitting this case if
it is below \(bd\). In the proper case use \(w_b\) and cap each
affine fee by \(s'b-(1900-v')m\) where \(s',v'\) are the extra
board caps. The maximum of the lower of two affine functions on
an integer interval is attained at an endpoint or an integer
neighbor of their crossing. Round up after comparison. No crossing
test is needed if both functions are nonincreasing.

The [integer replay](../../../scripts/probes/probe_mca_nef_alternative.py)
checks 33,988 weight intervals, 4,102 surviving intervals,
343 feasible head counts, 367 bands, 227 auxiliary miss boards,
364 center tests, 27,854 determinant comparisons, 996 pencil
comparisons and 412,676 transverse comparisons.
The peak is **2,141,979,037** at seven heads, uncovered range
0 through 52,705,062 and active value degree 396, leaving
5,504,611 labels below \(2n\). Width reduction and monotonicity
give the stated first-failure bound.
