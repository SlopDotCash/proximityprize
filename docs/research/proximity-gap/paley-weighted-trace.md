# A weighted fourth-trace estimate for arbitrary rectangles

Let $p$ run through odd primes and let $M=(\chi(i-j))_{i\in A,j\in B}$
for arbitrary subsets of $\mathbb F_p$, including overlapping sets.
Put $m=|A|,\ n=|B|$ and assume $\min(m,n)\to\infty$. Write
$$
                 T=\frac{\operatorname{tr}((MM^\top)^2)}{m^2 n^2}.
$$
If $\liminf mn/p\ge1$ then **$\limsup T\le0.62803$**. For graph primes
and sets of size $(1+o(1))\sqrt p$, the [four-site formula](paley-four-site-rank.md)
bounds the singular ternary proportion by $0.7210225+o(1)$.

The method improves the [pairwise agreement bound](paley-agreement-trace.md)
by comparing every row to a sign vector chosen from a singular vector.
It charges the gap in the spectral trace estimate to the rows where
the leading response is small. Weighted Cauchy–Schwarz lets us estimate
this charge using just two moments of a known comparison function.

The table gives nine versions of the estimate. It is a written argument
with [integer enclosures](../../../scripts/probes/probe_paley_weighted_trace.py).
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyWeightedTrace.lean)
checks the scalar inversion, weighted summation and final optimization.
The spectral and rearrangement arguments and numerical enclosures are
outside those Lean checks.

| $\lambda$ | Required $\liminf mn/p\ge1/(2\lambda)$ | Upper bound on $\limsup T$ |
|---:|---:|---:|
| 0.5 | 1 | 0.62803 |
| 0.5095 | $1000/1019$ | 0.63898 |
| 0.525 | $20/21$ | 0.657 |
| 0.55 | $10/11$ | 0.686 |
| 0.6 | $5/6$ | 0.742 |
| 0.65 | $10/13$ | 0.795 |
| 0.7 | $5/7$ | 0.845 |
| 0.75 | $2/3$ | 0.8885 |
| 0.8 | $5/8$ | 0.9268 |

## Signed indicators and an arbitrary center

Fill any zeros by signs, which changes $T$ by $o(1)$ by counting the
four corners. Use uniform probability measures and make $M$ the
averaging operator from columns to rows. We may assume $mn/p$ tends
to $1/(2\lambda)$. If it is larger, subsample both sizes in the same
proportion to get this limit. Both subsample sizes diverge, since for
example $\sqrt{mp/n}\ge\sqrt m$. Sampling rows without replacement
preserves the expected column Gram matrix and increases its expected
squared norm by Jensen. Then do the same for columns. Thus there are
subrectangles with trace at least as large.

For any signed indicator $f$ supported on a proportion $z$ of the
columns, and likewise in the reverse direction, we have
$$
 \|Mf\|_2^2\le F(z)+o(1),\qquad F(z)=z^2-(z-\lambda)_+^2 .           \tag{1}
$$
This follows by optimizing the [signed determinant estimate](paley-signed-square-root.md#finite-row-estimate)
at width $n(z-\lambda)_+/2$, rounded down, using counting for zero
width. The dimensions are both $o(p)$ in this regime. Rounding, the
filled entries and the lower-order degree terms give uniform $o(1)$.
We write the remaining inequalities in the limit along subsequences.
More precisely, take limits of the bounded scalar parameters and of
the joint empirical distributions of bounded row variables, passing
to further subsequences as needed. All uses of (1) below have uniform
errors. The limiting prefix bound is justified separately below.

Let $W$ be any full sign vector on the columns. Define
$$
 G=MM^*,\quad h=MW,\quad c=Gh,\quad Q=\|h\|_2^2,\qquad
 q_i=\|M M_i\|_2^2,\qquad B_i=1-Q+h_i^2-q_i
$$
where $M_i$ denotes row $i$ as a column-space vector. Thus
$\mathbb E q_i=T$, $\mathbb E B_i=1-T$ and
$|c_i|\le\sqrt{q_i Q}\le F(1)$ by (1). Put $d=2\lambda-1$.
The difference and sum $(W\mp M_i)/2$ are signed indicators on
proportions $(1\mp h_i)/2$. Counting on the difference and applying
(1) on the sum gives
$$
     2(h_i-c_i)\le B_i,\qquad 2(c_i-h_i)+(h_i-d)_+^2\le B_i .         \tag{2}
$$
Both hold also after negating $h_i,c_i$. Therefore
$$
 B_i\ge\tfrac12(|h_i|-d)_+^2,\qquad
 |c_i|\le d+\sqrt{2B_i}-B_i/2 .                                     \tag{3}
$$
For the second estimate choose the sign giving $c_i\ge0$ and put
$s=\sqrt{2B_i}\le2$. If $s\le1$ maximize
$h_i+B_i/2-(h_i-d)_+^2/2$ on $h_i\le d+s$.
For $1\le s\le2$ use $F(1)\le d+3/4$. This last cap matters since
the quadratic being maximized can start decreasing before $d+s$.
The Lean lemma `center` checks this inversion.

## Weight the disagreement by the leading response

Let $r$ be the largest squared singular value. The squared singular
values sum to one. For a proposed threshold $T_0$ in the table suppose
$T\ge T_0$. Thus $T\le r$ and $T\le r^2+(1-r)^2$, so
$$
 r\ge r_0=\tfrac12(1+\sqrt{2T_0-1})>F(1).
$$
Choose unit leading singular vectors $u,v$ with $Mv=\sqrt r\,u$,
$M^*u=\sqrt r\,v$. Switch rows and columns to make the vectors
nonnegative, then transpose if necessary so $a=\mathbb E u\le b=\mathbb E v$.
This preserves (1). Choose $W=\mathbf1$ in these coordinates and put
$$
 X_i=\sqrt r\,u_i/b,\qquad P=rb^2,\qquad A_2=\mathbb E X^2=r/b^2 .
$$
One has $0\le X_i\le1$, $\mathbb E X\le\sqrt r$ and $r\le b^2$.
The leading projections give
$\mathbb E X h=r,\ \mathbb E X c=r^2$. With $Y=1-X$, the Lean lemma
`weighted` applied to the first inequality of (2) gives
$$
     \mathbb E Y B\le 1-T-2r(1-r)\le\Delta:=1-T_0-2r(1-r).           \tag{4}
$$

By Jensen applied to $(\sqrt z-d)_+^2$, (3) implies
$T\le1-(\sqrt Q-d)_+^2/2$. Projecting $h$ onto $u$ gives squared
length $P$. The second largest squared singular value has square at
most $\min((1-r)^2,T-r^2)$. Consequently
$$
 \begin{aligned}
 P&\le Q\le H:=\min\{F(1),(d+\sqrt{2(1-T_0)})^2\},\\
 R&=\min\{(1-r)^2,1-(\sqrt P-d)_+^2/2-r^2\}\ge0,\\
 \mathbb E c^2&\le r^2P+U,\qquad U=R(H-P).                         \tag{5}
 \end{aligned}
$$

Our comparison quantity will be $D=\mathbb E Y c^2$. If
$\nu\ge \mathbb E Y$ then $\sqrt D\le\sqrt\nu$. For $0\le\Delta\le2\nu$
and $\nu>0$ we also have
$$
 \sqrt D\le d\sqrt\nu+\sqrt{2\Delta}-\frac{\Delta}{2\sqrt\nu}.         \tag{6}
$$
Indeed the square of $d+\sqrt{2B}-B/2$ is increasing and concave
for $0\le B\le2$, by differentiation. Apply Jensen to the mass
weighted by $Y$, padding it to mass $\nu$ with additional observations
$B=c=0$, and use (3) and (4).

## The comparison function

Put
$$
 w=\sqrt{1-b^2},\qquad z_0=\lambda/(1-w),\qquad
 \tau=r/\lambda-1-w.
$$
Then $0\le w\le1-\lambda$, $0\le\tau\le1$, by $r>F(1)$ and $r\le b^2$.
The decreasing rearrangement $X^*$ satisfies
$$
       \int_0^z X^*(t)\,dt\le\min(z,\sqrt{F(z)}/b).
$$
For a finite row prefix of proportion $z$, test its indicator under
$M^*$ against $v$ to obtain this inequality with a uniform $o(1)$.
A subsequence of the bounded decreasing profiles converges at every
continuity point of a decreasing limit, hence in all fixed finite
moments. This proves the displayed bound in the limit and gives the
same distribution as the limiting row variable $X$.

The right side has decreasing derivative equal to one up to $z_0$
and $\lambda/(b\sqrt{2\lambda z-\lambda^2})$ thereafter.
Integrate this derivative's **square** up to the first point giving
total mass $A_2$, then set the derivative to zero beyond that point.
Call the stopped derivative $Z$. The stop exists because all prefixes
of $(X^*)^2$ are dominated by the corresponding integrals of the
squared derivative. Indeed, on any prefix, the integral of the
positive part above any fixed height is the supremum of shorter
prefix integrals minus that height times the prefix length. Integrate
this comparison over heights to get the squared comparison. After
stopping, prefix domination still holds by equality of total masses.
The same positive-part argument, or convex approximation by piecewise
linear functions, now gives
$$
            \mathbb E f(X^2)\le\int_0^1 f(Z^2)
$$
for every continuous convex $f$ on $[0,1]$.

On the part of $Z$ after $z_0$ and before stopping use
$Z=e^{-t}/(1+w)$. Then $Z^2\,dz=\lambda\,dt/b^2$ and the upper
endpoint is $\tau$. Thus, taking $f(x)=-\sqrt x$,
$$
 \mathbb E X\ge\int_0^1 Z=\frac{\lambda e^\tau}{1-w}=:W_0 .
$$
In particular $W_0\le\sqrt r$ and we may take $\nu=1-W_0$ in (6).
Under the probability measure $Z^2 dz/A_2$, let $M_1,M_2$ be the
first two moments of $1-Z$. They are given by
$$
      M_j=\frac{\lambda}{r}\int_0^\tau
            \left(1-\frac{e^{-t}}{1+w}\right)^j dt,\qquad j=1,2.     \tag{7}
$$
Here $M_1>0$ because $r>F(1)$ gives $\tau>0$.

## A lower bound for the same weighted cost

Set $F_0=r^2P$ and $v_0=M_2/M_1-M_1\ge0$. We claim
$$
         \sqrt D\ge\sqrt{F_0 M_1}-\sqrt{U v_0}.                     \tag{8}
$$
To avoid subtracting two nearly equal higher moments of the actual
response, introduce an arbitrary $\alpha>0$. Cauchy–Schwarz and (5) give
$$
 r^4=(\mathbb E X c)^2
 \le \big(D+\alpha(F_0+U)\big)
            \mathbb E\frac{X^2}{\alpha+1-X}.
$$
The function $x/(\alpha+1-\sqrt x)$ is convex on $[0,1]$ by expanding
the geometric series. We can therefore replace $X$ by $Z$ in the last
expectation for an upper bound. Under $Z^2 dz/A_2$ write $q=1-Z$.
Another Cauchy–Schwarz inequality gives
$$
 \mathbb E_Z\frac q{\alpha+q}
 \ge\frac{(\mathbb E_Z q)^2}{\mathbb E_Z(q(\alpha+q))}
 =\frac{M_1}{\alpha+v_0+M_1}.
$$
Consequently the last factor in the first estimate is bounded by
$A_2(\alpha+v_0)/(\alpha(\alpha+v_0+M_1))$.
Since $r^4/A_2=F_0$, we obtain
$$
 \alpha F_0(\alpha+v_0+M_1)
 \le(D+\alpha(F_0+U))(\alpha+v_0).
$$
For $x=\sqrt{F_0M_1}>y=\sqrt{Uv_0}>0$ use
$\alpha=v_0(x-y)/y$. The Lean lemma `optimize` gives (8).
For $x\le y$ it is immediate. For $y=0$, first increase $U,v_0$
by positive amounts in the equivalent inequality
$\alpha F_0 M_1\le(D+\alpha U)(\alpha+v_0)$, then take limits.

## Checking the constants

Run `python3 scripts/probes/probe_paley_weighted_trace.py`.
For each table entry the program covers $[r_0,1]\times[0,1-\lambda]$
by closed boxes in $r,w$. It discards boxes contradicting $r\le b^2$,
$W_0\le\sqrt r$, $P\le H$, $R\ge0$ or $\Delta\ge0$. In all other
boxes it tests whether the lower bound (8) strictly exceeds the
minimum of the applicable upper bounds. If the
test is inconclusive the box is bisected. The first row takes 28,243
boxes including the subdivisions. An unresolved box makes the check fail.

The program uses integer units of $10^{-15}$ and directed division.
On $[0,1]$ the nested Taylor formula for the exponential through
degree 17 loses less than three units to flooring, by summing the
upper bounds $1/j!$ on the propagation factors. The omitted tail is
at most $\exp(1)/18!$, less than one unit. Thus adding four units to
the lower endpoint gives an upper bound at the same argument. In (7)
the integrals before multiplication by $\lambda/r$ increase in both
$\tau$ and $w$. For example the second integral is
$$
 \tau-\frac{2(1-e^{-\tau})}{1+w}
              +\frac{1-e^{-2\tau}}{2(1+w)^2}.
$$
Lower bounds on $M_1$ and upper bounds on $M_2,U$ suffice in (8).
For (6) use upper endpoints of $\Delta,\nu$ whenever these endpoints
satisfy $\Delta\le2\nu$. Padding to the larger mass justifies using
that value even if the original mass is small. The upper bound is
increasing in $\Delta$ throughout that interval.

## A limit of the signed determinant estimates

The conclusion $T\le0.639+o(1)$ cannot be obtained at area $0.952p$
from the separate signed width inequalities alone. Consider four
blocks with probability masses
$$
 (0.119670,0.153560,0.201008,0.525762)
$$
and symmetric kernel
$$
 K=\begin{pmatrix}
 -1&1&1&1\\
 1&0.187364&1&0.966648\\
 1&1&-1&1\\
 1&0.966648&1&1
 \end{pmatrix}.
$$
For a signed indicator of support $z$ with response $h$, the limiting
positive-part bounds are
$$
        \mathbb E(h^2-u^2)_+\le2\lambda(z-u),\qquad 0\le u\le z .    \tag{9}
$$
They follow by taking normalized width $(z-u)/2$ in the finite estimate.
For $\lambda_0=1313/2500$ the probe verifies by exact rational arithmetic
that $T_K>0.63905$ and that (9) holds on the blocks.

Here is why the finite tests suffice. With whole source blocks signed
or omitted, it is enough to maximize the left side of (9) by taking
unions of target blocks. For each such union of mass $y>0$, minimizing
$yu^2+2\lambda_0(z-u)$ over $[0,z]$ requires only
$$
        \mathbb E \mathbf1_{\rm union} h^2
              \le yz^2-(yz-\lambda_0)_+^2/y.
$$
Counting settles $yz\le\lambda_0$. All 338 remaining tests pass.
Within a fixed source orthant vary the absolute signed mass from zero
to the full size of each source block. For fixed $u$ the violation
of (9) is convex on this box cut by $z\ge u$. A vertex either uses
whole blocks or has $z=u$, where counting suffices. Opposite signs
inside one block can be canceled, reducing the support cost. If the
remaining support is below $u$ the left side is zero.

To realize the limit with sign matrices, round the block sizes and
sample independent entries of means $K_{ij}$ on the respective blocks.
The expected normalized fourth trace of the centered error is
$O(1/m+1/n)$, since only terms repeating a row or column survive.
Thus there are realizations with normalized operator error $o(1)$.
Rounding block proportions has vanishing error as well, by representing
blocks as adjacent intervals in the uniform probability spaces.
The fourth trace converges to $T_K$ by expanding the four factors and
bounding an error factor in operator norm and two others in
Hilbert–Schmidt norm. Signed responses converge uniformly in $L^2$
for all indicator choices, and (9) holds with additive $o(1)$.

In fact take any $\lambda_1$ strictly between $\lambda_0$ and
$\lambda_*=125/238$, the parameter at area $0.952p$. Choose an
intermediate $\lambda'$ between $\lambda_0$ and $\lambda_1$.
When $z-u\ge\eta$ for fixed $\eta>0$, the additive error can be
absorbed using $\lambda'$. For $z\le\lambda_0$ counting suffices.
Otherwise, for $z-\eta<u<z$, use the fact that
$(h^2-u^2)_+/(z^2-u^2)$ is decreasing in $u$ for $|h|\le z$.
The estimate at $z-\eta$ therefore costs at most
$\lambda'\,2z/(2z-\eta)$ in (9), at most $\lambda_1$ for sufficiently
small fixed $\eta$. At $u=z$ the claim is immediate. The same
argument works in both orientations.

For disjoint abstract sign tables of these dimensions, the finite
minority-corrected budget for width $x$ and any source support is
at least $x((p-1)/2-x)$. Since $x=o(p)$, the margin
$\lambda_*-\lambda_1$ absorbs this correction in (9), including at
width one. Thus these sign tables pass the separate finite tests for
large sizes. They need not occur in a Paley matrix. For the full
conjecture the central obstacle remains the regime $mn=o(p)$, where
even constant signs pass the width tests.
