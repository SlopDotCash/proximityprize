# A fourth degree cap on the fourth-derivative graph

At length $n=2^{30}$, dimension $k=2^{29}$, tolerance $2^{-128}$, on any
injective grid over a prime field of order at least the BLS scalar prime,
for every positive width, $A=731465952$ agreements suffice for Grand MCA
safety. Thus $342275872$ errors are safe and first failure is at least
**342275873**, one more than [reciprocal jets](mca-infinity-determinant.md).
This is a written bound with exact arithmetic. The matching failure is open.

The new saving comes from preserving a cap on $j+2\ell$ during the count
of solutions. Here $j,\ell$ are the exponents of the second and third jets.
The cap was previously used only in interpolation. On the fourth-derivative
graph it cuts a corner whose shape changes halfway along the fourth
exponent. We also treat a discarded factor of index 35 separately because
it leaves room for just one third-order factor at exit.

## Interpolation

Use the projection, full nonjoint sets, strict assignments, rounds and
signed tests of [pooled degrees](mca-pooled-degrees.md), with this $A$
in every formula. Retain the reciprocal columns of
[reciprocal jets §1](mca-infinity-determinant.md#1-a-second-set-of-polynomial-columns).
Take the following order-two parameters and counts in that notation.
$$
\begin{aligned}
 (m,W,L,H,V)&=(1208000,552260,260891,138552000000,1645853),\\
 N&=14269759288473262966240685508,\\
 J&=13601907328669511316600784560423140,\\
 R&=4942012998350255519982272499421583,\\
 I&=5085917492574411508156391913478881,\\
 mAN-(k-1)J-nR+2I&=17902683743001623429831562417830>0.
\end{aligned}
$$

Replace Primary and add two individual replacement tests. In all three
use $m=68,V=92,W=38,L=10,(U,K_0,M_0,F)=(20,18,35,116)$.

| Round | $H$ | Corner | Minimum dimension |
|---|---:|---|---:|
| Primary | 1851 | none | 4664804746111 |
| Index 35 | 1873 | $(12,12,35)$ | 12639642549322 |
| Index 34 | 1902 | $(12,12,34)$ | 167571496409840 |

Both corners apply since $d\ge\lceil w/3\rceil$ and $h\ge d$.
The index left after one division is below $w$, so there is just one
loss. As in Replacement, include singular assignments by the separant
of that individual factor in the freed caps if division was used.
All other rounds remain available, including the old Replacement for
indices 30 through 33. Their minimum dimensions are positive, and the
twelve signed tests have floor at least 29650.

## The two highest indices

Suppose a survivor has triple $(h,7,3)$ with $7\le h\le631$. Set
$a=1851-h$. Every other factor together fits $(a,85,35,18)$ in total
degree, jet degree, index and $j+2\ell$ by additivity. The survivor uses
two units in the last coordinate since it uses the third jet.

If a factor $f$ of index $w=34$ or $35$ occurs, there is no room for any
other order-two or order-three factor besides $f$ and the survivor.
At exit only the survivor remains among third-order factors. Price its
singular assignments with the ordinary exit payment on $(631,7,3)$
against itself, less than $474\cdot10^{30}$. The lower orders and scalar
roots use the original reserve with $1851$ in place of $1826$, less than
$10^{30}$. The regular survivor uses the rescaled price $C_*(h,6)$ of
[pooled degrees §4](mca-pooled-degrees.md#4-the-cost-of-the-last-section).

Write $g$ for the **actual** quadruple of $f$, and use upper quadruple
$u=(H,92,38,20)$ from the individual replacement. Work on its intersection
with $f$ over $\mathbb F_p(X)$ as in
[the mixed graph proof](mca-infinity-determinant.md#2-a-mixed-degree-bound-with-one-graph-equation-per-component).
The two proper boundaries keep the former price
$$
  2B_2 J_5((a,85,37);g_{1:3},u_{1:3})
$$
using the first three entries only, with the same $B_2$ and $J_5$ as there.

For the open part adjoin $R_4$ with weights $b=(1,1,4,3)$ and separate
exponent cap. Use the following bodies, with the exponent cap last.
$$
 T=(a-1,84,33,17,1),\qquad E=(a,85,36,19,1).
$$
The graph equation fits $E$. The successive terminal numerators fit
$(k+16)T$. To check the new coordinate assign weight $(r-1)_+$ to jet
$r$. In the recurrence of the mixed graph proof, at active order three
the total derivative costs at most one, the separant saves two, and
differentiating in $R_4$ saves three. Thus the increment costs at most
$18+1-2=17$ or $18+2-3=17$. At lower active order at least one third
partial has been taken, leaving at most 16. At order one or two the
next jet has weight at least one so the increment is again at most 17.
At order zero the active derivative adds zero. The initial letter and
separant fit $T$ too. Consequently the compatibility and lower partial
tests through jet six fit by the same seven slots per letter and
$7a<k$. All rank, boundary and persistence arguments are unchanged.

## Volume and the moving corner

For a base quadruple $l=(x,d,c,J_0)$ let
$q=2c-3J_0$, $z=2q-c$, $v=c/3$, $v'=(c+q)/3$ and
$F(t)=xd-d^2/2-xt+t^2/2$. The normalized five-volume in use is
$$
 P(l)=P_5(x,d,c)
 -\frac{120q^3}{72}\left[F(v)-(x-v)q/8+q^2/80\right]
 +\frac{120(z_+)^3}{324}\left[F(v')+(x-v')z/8+7z^2/720\right].
$$
Here the unclipped $P_5$ is as in the mixed graph proof. Throughout
the slices of nonnegative combinations of $T,E$ we have $x>d>c>0$,
$0<q<c$ with linearly growing margins for nonzero combinations.

Indeed write $i,j,\ell$ for the positive-jet exponents and
$s=c-i-2j-3\ell$. At $t=i+j+\ell$ the remaining two exponents give area
$F(t)$. The omitted region $j+2\ell>J_0$ has
$2i+j+2s<q$, Jacobian $1/3$ in $i,j,s$. First allow negative $\ell$.
Here $t=v+(2i+j-s)/3$. This simplex has volume $q^3/72$ including
the Jacobian. Its increment over $v$ has mean $q/8$ and second moment
$q^2/40$ by integration. Then add back the part with $\ell<0$.
Put $r=q-2i-j-2s$. The condition becomes $3i+3s+2r<z$, which already
implies $j\ge0$ since $z<q$. Now $t=v'-s-r/3$. The volume is
$(z_+)^3/324$ and the decrement from $v'$ has mean $z/8$ and second
moment $7z^2/360$ when $z>0$. This proves the formula.

Use
$$
 \mathcal I(l,r)=\int_0^r \frac{D_gD_u P(l-yb)}{20}\,dy.
$$
At $T$, $z=-3+6y$, so the last term contributes only for $y>1/2$.
Its second derivative vanishes at the moving breakpoint, hence no
interior endpoint term enters $D_E\mathcal I(T)$. The open price is
$$
                       (k+16)^3 D_E\mathcal I(T).                 \tag{1}
$$

### Leading term after two differences

We justify use of this integral with the actual lattice counts. Let
$L=mT+n'E$, $N_*=m+n'$ and sum over integral fourth exponents through
$N_*$. Take the two base differences with shifts $g,u$. We claim the
result is $\mathcal I(L)/3!+O(N_*^3)$.

For the unclipped count use [the existing moment proof](mca-hilbert-cuts.md#2-hilbert-differences).
For the two corrections the exact polynomial weight is
$(d-t+1)(2x+2-d-t)/2$. In the first simplex the integrality of
$\ell$ says $r=3\rho$ with $\rho\ge1$. Thus count
$2i+j+2s+3\rho=q$. In the add-back region count
$i+s+2\rho<z/3$ with $\rho\ge1$, since $z/3=c-2J_0$ is integral.
Both formulas use the same polynomial weight even for the artificially
extended part, which cancels.

For the first count a moment of exponent degree $e\le2$ has generating
function with denominator initially
$(1-X^2)^2(1-X)(1-X^3)$, with pole orders increased by at most $e$
from its moment factors. The pole at one gives a polynomial of total
degree at most five including the weight coefficients, with degree-five
part given by the volume above divided by $120$ by Riemann summation.
The pole at $-1$ contributes $(-1)^q$ times a polynomial of total
degree at most three. The other poles contribute $O(N_*^2)$. Even
after the fixed shifts, $q$ increases by one per fourth exponent, so
the alternating polynomial sums to $O(N_*^3)$ by pairing neighbors.
For the add-back count use $(1-X)^3(1-X^2)$ including slack. Only
the pole at one contributes above degree two. Extend this count by zero
on $z\le0$. At the bounded number of slices where a shift crosses the
breakpoint the count is $O(N_*^2)$ since all three summation variables
are bounded and the weight is quadratic. Possible bounded initial
exceptions to the generating-function polynomials obey the same bound.
On either side the two differences leave just the second derivative of
the leading volume term up to $O(N_*^2)$ per slice. Replacing the sum
of those piecewise cubics by an integral costs $O(N_*^3)$, proving
the claim since $120=20\cdot3!$.

### The graded spaces

Let $P_L$ denote the monomial polytope with caps $L$. We record why the
mixed coefficient proof applies to these extra inequalities. All
vertices of $6P_T,6P_E$ are integral, and
$P_{mT+n'E}=mP_T+n'P_E$. Indeed at fixed fourth exponent $y$ the
positive exponents form the simplex $i+2j+3\ell\le c$ clipped by
$j+2\ell\le J_0$ with the slice caps. The clipping plane always removes
the third-axis vertex, never the first, and passes the second-axis
vertex at $y=m/2+n'$ by the formula for $z$. On each side of this
breakpoint the surviving vertices and the edge intersections are
linear in the caps. Hence the full polytope is the convex hull of
the vertices at $0,m/2+n',m+n'$. The zeroth and scalar exponents
extend each vertex by successive intervals with affine endpoints
because $x>d>c$. Each listed vertex splits as the same combination
of the vertices for $T,E$, allowing coincidences. In the slices the
edge intersections use only halves and integers, and the unclipped
axes use denominators through three, so the claimed dilation suffices.

Use cap spaces $48mT+48n'E$ with markers. Their algebra is a finite
module over the polynomial ring on the two blocks of single-degree
monomials. In fact represent an exponent with its markers by the
vertex rays of these two blocks, subtract the integer parts of the
coefficients, and the remaining lattice vector belongs to a bounded
set. The pure $48T$ spaces are generated in degree one. Express an
exponent in $48mP_T$ as a combination of at most seven vertices of
$6P_T$ with coefficients summing to $8m$, by affine dependence in
dimension six. After taking integer parts the remaining integral
point has degree less than seven in these units. Fill to eight with
whole vertices and group the rest by eights.

Now take precisely the quotient by the shifted multiples of $f$ and
the auxiliary in the mixed graph proof. Their overlap is controlled
by the actual four degrees of $f$ by additivity. The leading part is
$48^4\mathcal I(mT+n'E)/3!$ by the preceding count. The kernel on
the reduced union is still a finite bigraded module, which is all the
initial-submodule argument there requires. To spell out the degree
step, in a finite free presentation partition the monomials outside
the initial submodule by fixing each exponent below a common cutoff
or allowing it to range above the cutoff. Each piece contributes a
product of shifted binomial polynomials with positive leading term,
or vanishes eventually. Thus the top degree-four coefficients of
the kernel are nonnegative. Restriction to the reduced components
adds their top parts by separating each with a polynomial padded to
fixed bidegree. On each cylinder multiply by the 48th power of its
own graph equation and take the second-degree difference. As in the
mixed graph proof, the 48 powers from zero to 47 times a lifted basis
of pure graph restrictions are independent modulo that power by
evaluation at the graph root after canceling the least power.
Consequently the sum of graph degrees in the $48T$ embedding is at
most $48^3D_E\mathcal I(T)$. Three cuts of degree $(k+16)/48$ give
(1), with $48(a-1)$ scalar powers available on varying curves.

## Price comparison

All ordinary cases use [the previous comparison](mca-infinity-determinant.md#3-final-comparison)
with the updated primary, order-two parameters and $A$. The largest
ceiling is $145008466259547473314688585214067302715$.

When $(h,7,3)$ survives but every Bridge discard has index at most 33,
use the previous three-coordinate graph bound for the two classes
with bodies and auxiliaries
$$
 ((a,85,33),(1950,92,38)),\qquad
 ((a,85,29),(2250,114,46)).
$$
The first applies for indices 30 through 33. The same packing and
index inequalities hold at 33. Take the coordinatewise maximum of
their unrounded vectors and multiply by $(a,85,35)$. The first
vector alone dominates the later, exit and order-two vectors at
both endpoints and thus throughout. Add the ordinary exit payment
on the survivor, its regular price and $10^{30}$ for the reserve.

When an index 34 or 35 occurs, use (1) with both boundaries and the
single exit and reserve above. In each four-coordinate vector every
entry is positive at both endpoints. Thus replace $g$ by $(a,85,w,18)$
after proving the bound. Indeed all vector entries are affine in $a$,
with first entry constant, by linearity of the volume in height and
the fact that the height entry of $E$ multiplies a height derivative.
This also applies to the previous three-coordinate vectors. Thus the
upper costs before ceilings are affine or, for the coordinatewise
maximum, convex. The survivor price is affine before rounding.
Here are the totals, rounding the survivor up separately.

| Maximum Bridge index | $h=7$ | $h=631$ |
|---|---:|---:|
| at most 33 | 153796291375617219042703809998799317910 | 152270271482097569114726724318932270209 |
| 34 | 153987111613365931590823162290862572077 | 152376195874073988526720547481830780669 |
| 35 | 154082834792844099867618288503616112020 | 152438752250491482973901982933508952444 |

The minimum budget is $154095187621958656428822154526901524485$,
leaving at least $12352829114556561203866023285412465$ at the worst
endpoint. This proves the claimed safety result.

Run the [exact verifier](../../../scripts/probes/probe_mca_four_caps.py)
with the following command.

~~~sh
python3 -B scripts/probes/probe_mca_four_caps.py
~~~

It also checks the mixed derivative against six-variable lattice
differences at offsets three and five. These arithmetic checks do
not formalize the geometry or establish an exact threshold.

## Formal scope

[The Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/McaFourCaps.lean)
constructs the lattice equivalence for the clipped count, checks the weights
and correction for negative exponents, and identifies the moving breakpoint.
It proves the three resulting price comparisons given their bounds and the
final implication from the budget inequality. [The finite count](../../../ArkLib/Research/ProximityGap/Frontier/McaFourCapsCount.lean)
identifies twice the six-variable monomial count with the sum of the
corrected slice formulas. The numerical evaluation of this sum,
the geometry and coverage of the survivors remain written steps.

[The height comparison](../../../ArkLib/Research/ProximityGap/Frontier/McaFourCapsPrice.lean)
uses the affine mixed and boundary coefficients in units of $1/216$.
It proves the switch at height 540 and bounds all three total prices
including the low exit charge. Derivation of the affine coefficients
from the graph is still written.
