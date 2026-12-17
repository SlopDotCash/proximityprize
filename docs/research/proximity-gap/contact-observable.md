# A first-order observable and a conditional Hankel cut

A predictable pole can be subtracted once for the entire equation.
For the half-rate row $(q,w,d,\nu)=(2,11,25,32)$ of the large-prime
residual census, assume a geometric point on $H=S=0$ with $arv\ne0$
as defined below. Use characteristic zero or $p>8m+8h+24$ for the
branch calculation, in addition to the inherited hypotheses.
The masked observable then excludes this row at 722296671 hits.
The scalar second invariant with the same complementary cut reaches
722268274 under the same simple-branch hypothesis.
The four-block comparison would reach 722266377 if its determinant
were proper. None of these three bills fits at 722000000. These are
single-row tests and imply no additional uniform list bound.

## The degree window

Use [residual synthesis](residual-synthesis.md) and the regular chart of
[the separant ladder](separant-ladder.md) over $K=F(X)$, with Hasse
jet slots, $z=Y_4$, $S=H_z$, $H_i=H_{Y_i}$,
$\mathcal P=\partial_X+\sum_{i<4}(i+1)Y_{i+1}\partial_{Y_i}$,
$R_0=\mathcal P H$ and $\mathcal D=\mathcal P-(R_0/S)\partial_z$.
Take **one** set $E$ of $A$ joint hits per trajectory, shared by all
observables. Use the [locator identity](indicial-list.md#the-locator-and-the-variation-operator)
with $P=\prod_{x\in E}(X-x)$, $J=\prod_{x\in E}(X-x)^{g_x}$ and
$u=\Delta+A-D+4-\deg J$. Thus $Q=Q_4=S_fP/J\ne0$,
$\deg Q\le u$, $\deg Q_3\le u-1$, and $Q_3/Q=(H_3/S)_f+P'/P$.
Differentiation on the trajectory gives
$$
 F_c=\frac{\mathcal D S+cH_3}{S},\qquad
 (F_c)_f=\frac{Q'+cQ_3}{Q}+
                 \sum_{x\in E}\frac{g_x-1-c}{X-x}.                \tag{1}
$$
If $b$ displayed residues are nonzero, take a denominator consisting
of $Q$ times those $b$ linear factors. Its degree is at most $u+b$,
and the numerator has degree **strictly below $u+b$**. One may have
$\deg Q<u$. These estimates by themselves do not require a proper
fraction at infinity. In particular a nonzero polynomial part causes
no difficulty.

A subtraction $\sum_x r_x/(X-x)$ with coefficients known from $H$ and
the grid works identically. Count the mismatches
$b=\#\{x:\mathbf1_E(x)(g_x-1-c)\ne r_x\}$. The subtraction lies in $K$
and keeps the same level bounds. It is fixed before taking derivatives.

### Individual factors share the denominator

For $S=\prod W_i$ including multiplicity use the
[forward orders](occupied-sites.md#the-common-allowance) $h_{ix}$.
At a regular target write
$$
 (W_i)_f=C_i\prod_{x\in E}(X-x)^{h_{ix}},\qquad
 Q=\prod_i C_i\prod_{x\in E}(X-x)^{1+\sum_i h_{ix}-g_x}.
$$
All exponents in the last product are nonnegative. Thus the function
$\sum_i\lambda_i\mathcal D W_i/W_i+cH_3/S$ has the same $u$-window
before the residual poles, with residues $\sum_i\lambda_i h_{ix}-c$.
Indeed each $C_i'/C_i$ can be brought to denominator $Q$ with numerator
degree below $\deg Q$. One can cancel several order patterns by one
linear equation per pattern. For example the pairs $(16,1),(16,2)$
both cancel with $(\lambda_1,\lambda_2,c)=(1,0,16)$.
If $q=2$, at most one factor depends on $z$. For every lower factor,
$S\mathcal D W_i/W_i=(S/W_i)\mathcal P W_i$ has level at most one
by additivity of both caps. Subtract the lower logarithmic derivatives
from $\mathcal D S/S$ to handle the remaining factor. This observation
requires separate nonvanishing and gives no guaranteed gain for a
single irreducible separant.

## Cost and multiplicity

Write $F$ for the observable with any such subtraction. In (1),
$S F$ is level one since $\mathcal D S=\mathcal P S-H_{zz}R_0/S$,
$H_3$ has caps $(d-1,w-3)$, and $S$ itself fits. The operator
$S\mathcal D$ raises level by at most one. Iterating
$$
 S^{j+2}\mathcal D^{j+1}F=
 S\mathcal D(S^{j+1}\mathcal D^j F)
 -(j+1)(\mathcal D S)S^{j+1}\mathcal D^j F
$$
gives level $j+1$ for $S^{j+1}\mathcal D^j F$.

Take $u+b\le L$, $L\ge1$, $m=2L$ and shift $h\ge0$. Use
$$
 M_{ij}=\mathcal D^{i+j+h} F/(i+j+h)!,\qquad 0\le i,j<m.
$$
At a target the denominator translated by $X\mapsto X+T$ has invertible
constant coefficient in $K$. Pad it with zeros through index $L$.
Multiplying by the Taylor series gives zero coefficients from index
$L$ onward. This recurrence bounds the matrix rank by $L$ even with
the shift. Normalize the recurrence to have first coefficient one.
Unitriangular column convolution sends all columns from $L$ on into
the target ideal. Consequently $\det M$ has order at least $m-L$.
Each term of the determinant needs $m(m+h)$ powers of $S$ and fits
that level. Since $S$ is a unit at these points, clearing preserves
the order. Under nonvanishing, the [filtered intersection count](amplified-hankel.md#level-and-multiplicity)
on the residual regular points with independent Taylor tails gives
$$
 \left\lceil\mathcal E(k+4)^3\frac{m(m+h)}{m-L}\right\rceil
      =\left\lceil\mathcal E(k+4)^3(4L+2h)\right\rceil .          \tag{2}
$$
For a zero window the observable itself vanishes, so one uses a
level-one cut if necessary. In the numerical zero-window row below
the signed comparison already covers everyone.

## A branch on which the determinant is proper

Write $H=az^2+b_0z+d_0$, $T=b_0^2-4ad_0=S^2$ on the graph.
Then $\mathcal D T=r+vS$, with $v=2T_{Y_3}/a$ and $r$ obtained by
putting $z=-b_0/(2a)$ into $\mathcal P T$. Take a geometric point of
$H=S=0$ over $\overline K$ with $a_0r_0\ne0$. Along the branch take
$\tau=t^2$, $X\mapsto X+t^2$, $dY_i/dt=2t(i+1)Y_{i+1}$ for $i<4$
and $z=(S-b_0)/(2a)$. One gets
$$
 S=s_1t+(v_0/3)t^2+O(t^3),\qquad s_1^2=r_0 .
$$
Indeed the lower slots have no linear term, and comparing the
linear coefficient of $(2t)^{-1}d(S^2)/dt=r+vS$ gives the second
coefficient. At the point $H_3=-T_{Y_3}/(4a)=-v_0/8$. Hence
$$
 F_c=\frac1{2\tau}
       +\left(\frac16-\frac c8\right)\frac{v_0}{s_1}\tau^{-1/2}
       +O(1).                                                   \tag{3}
$$
The fixed subtraction is regular in $\tau$ since $X$ is
transcendental. For $c=18$ and $v_0\ne0$ the fractional term survives.

Only finite jets are needed. For instance use $N=8m+8h+24$ and
characteristic zero or $p>N$ in addition to the inherited degree
bounds. Solve the lower-slot coefficients in degree $j$ by integration
using $S$ through $j-2$. The degree-$j$ coefficient of $S^2=T$ then
determines $S_{j-1}$ by division by $2s_1$ for $3\le j\le N$.
Extend $S$ arbitrarily after that order and define $z$ by the displayed
formula. The lower equations in time $\tau$ hold up to $O(t^{N-1})$,
and differentiating $H=O(t^{N+1})$ and dividing by $S$ gives the
last equation up to $O(t^{N-2})$. For an expression with denominator
$S^j$ and regular numerator the chain rule thus errs by at worst
$O(t^{N-j-3})$. The denominator exponent for $\mathcal D^lF_c$ is
at most $2l+2$ by the quotient rule. Each time derivative loses at
most two powers of $t$. After $l\le 2m-2+h$ derivatives the error is
$O(t^{N-2l-3})$ or better, enough through the terms used below.
This uses differentiation of the rational coefficients via $X+t^2$,
without extending a derivation to the residue field. Equivalently,
one may make $H$ exact by taking the unique square root of the
resulting $T$ with leading term $s_1t$. This changes $S$ by $O(t^N)$,
leaves the precision bounds valid and ensures that an identity on
$H=0$ evaluates to zero.

### Delayed fractional terms

More generally suppose the first noninteger exponent after the pole
is $h-1/2$ with coefficient $\eta\ne0$. Use shift $h$. Scale the
entry of index $l=h+i+j$ by $(-1)^l\tau^{l+1}$, factorizable into
row and column scalings. The expansion becomes
$$
 \tfrac12 + \eta(-1)^h\binom{h-1/2}{h}
                 \tau^{h+1/2}\mu_{i+j}+O(\tau^{h+1}),\qquad
 \mu_j=\frac{(1/2)_j}{(h+1)_j}.
$$
The lower regular terms have been differentiated away. Two constant
columns are proportional. Thus the leading determinant coefficient
at exponent $(m-1)(h+1/2)$ is $1/2$ times the displayed fractional
coefficient to power $m-1$, times
$[x]\det(B+x\mathbf1\mathbf1^T)$ for $B_{ij}=\mu_{i+j}$.

### Determinant evaluation

Use rising factorials, $\alpha=1/2$, $\beta=h+1$.
The beta moment determinant is
$$
 D_m(\beta)=\det B=
 \prod_{i=0}^{m-1}\frac{i!(\alpha)_i(\beta-\alpha)_i}
                          {(\beta)_{m+i-1}}.
$$
Factor $\mu_i$ from row $i$ and multiply it by $(\beta+i)_{m-1}$.
Column $j$ now evaluates
$(x+\alpha)_j(x+\beta+j)_{m-1-j}$ at $x=i$. Each degree is at most
$m-1$. Evaluation instead at $x=-\alpha-i$ changes the determinant
by the Vandermonde sign $(-1)^{m(m-1)/2}$ and gives a triangular
matrix with diagonal $(-1)^i i!(\beta-\alpha)_{m-1-i}$.
Undo the row scalings to obtain the formula.

Take consecutive first differences in the rows and columns, preserving
the first row and column respectively. Only the corner receives $x$.
The remaining minor uses the second differences of $\mu$, namely
$$
 \mu_{j+2}-2\mu_{j+1}+\mu_j
   =\frac{(\beta-\alpha)(\beta-\alpha+1)}{\beta(\beta+1)}
       \frac{(\alpha)_j}{(\beta+2)_j}.
$$
Thus the linear coefficient is that prefactor to power $m-1$ times
$D_{m-1}(\beta+2)$, with $D_0=1$. All factors are units in the
stated characteristic range. At $h=0$ cancelling the products gives
$$
 \mu_j=\binom{2j}{j}/4^j,\quad
 \det B=2^{-(m-1)(2m-1)},\quad
 [x]\det(B+x\mathbf1\mathbf1^T)=(2m-1)\det B .
$$
The latter two identities hold over $\mathbb Z[1/2]$ by injection
into $\mathbb Q$. At $h=1$ the corresponding values are
$4^{-m(m-1)}$ and $m(4m^2-1)\det B/3$. This proves properness in
(3) and in the shifted case whenever the indicated coefficient survives.

### Tests where the first term is absent

* For $H=z^2-Y_3-X$, $(r,v)=(4,8)$. Taking $s_1=2$, $c=4/3$
  kills the first fractional term. Solving $(S^2)'=4+8S$ through
  order four in $S$ gives coefficient $-128/135$ at $\tau^{1/2}$.
  Shift one applies.
* At $H=z^2-Y_2$, $Y_3=1/12$ and $s_1=1$, one has $v=0$ but
  $(S^2)''=24S$. The coefficient at $\tau^{1/2}$ in $\mathcal D S/S$
  is $24/5$. Again shift one applies.
* Without a subtraction the irreducible equations $z^2-X$ and
  $z^2-X^3$ give $1/(2X)$ and $3/(2X)$, each of Taylor rank one.
  The second has a repeated discriminant root as a polynomial in $X$.
  A repeated **jet** divisor occurs for $H=z^2-Y_3^3$. On its
  normalization $Y_3=w^2$, $z=w^3$ one has $\mathcal D w=2w^2$ and
  $F_c=(6-3c/2)w$. Hence the Taylor sequence is geometric.
  For $z^2-Y_3$ the transverse condition fails, $\mathcal D z=2$
  and $F_c=(4-c)/(2z)$ again has rank at most one.
* Even the low-site subtraction below can leave the determinant
  identically zero. For $H=z^2-X$ the free forward chart at $x$
  has constant term $U_3^2-x$, a nonzero polynomial. All contacts
  are zero, so the masked function is
  $1/(2X)+19\sum_{x\text{ on grid}}1/(X-x)$. A common denominator
  is $X\prod_x(X-x)$ of degree $n+1$, and the numerator has degree
  at most $n$. This also covers a grid containing zero. At the
  722000000 test size, $n+1=1073741825<L=1101793054$. The recurrence
  forces rank at most $n+1$ on the whole graph, less than $2L$.
  This equation lies outside the specified residual class.
  These examples exclude unconditional nonvanishing of (1). The
  [subset family](trajectory-obstruction.md#the-subset-family)
  also precludes a uniform gain of a jet dimension from polynomiality
  alone. These tests do not produce overflowing lists.

## Predicting the poles and paying for the rest

Use the **pilot** support of [the contact histogram](contact-histogram.md)
with $b_{\rm order}=907750$ and $c=18$. Put
$$
 C=140979782659860204319275,\qquad Z_0=138369590431651381840623752,
$$
$$
 M(A)=7882009244307794526223556188+
      (A-722296729)\,13094102289845349955410560198 .
$$
Subtract $(g_x-19)/(X-x)$ for **every grid site** with $g_x<19$.
Equation (1) now has exactly the missed low sites and the marked
high sites as possible residual poles. Let their combined count be $b$.
The full signed margin on a minimizing marking is at least
$$
                  M(A)+(Z_0+C)u+Cb.                             \tag{4}
$$
Indeed, in the price inequality each unmarked low site saves at least
$C$. At each marked high site the remainder $\ell_g-C(19-g)$ is at
least $C$. The other remainders and $(X-C)e$ are nonnegative.
This proves (4) including the unused allowance.

For $M(A)>0$ one signed section suffices. Otherwise put
$U=\lfloor-M(A)/(Z_0+C)\rfloor+1$ and
$L=\min(\lfloor-M(A)/C\rfloor,n+U-1)$.
Everyone with $u+b>L$ satisfies a strict positive comparison by
(4), since $b\le n$. The minimum cutoff over this subpopulation
therefore gives a single proper section. Use (2) on the remainder.
Alternatively split at $u<U$ for the
[scalar](contact-deficit.md#what-a-proper-determinant-would-buy) or
[four-block](four-observables.md#1-the-cost-of-the-four-blocks)
test, rounding $U$ upward to an even $U_e$ for the latter.
The scalar determinant is proper under (3) with $arv\ne0$ by the
[scalar test](trajectory-obstruction.md#a-sufficient-test-for-nonvanishing),
since $H_{zz}=2a$, $r=-4aR_0$ and $H_3=-v/8$ at the point.
The four-block determinant needs an additional properness hypothesis.

Here $\mathcal E=130832/3$. Each charge below includes **one**
complementary section costing $1535722101943589745504963184677355520$,
plus $\lceil\mathcal E(k+4)^3 l\rceil$ for the indicated multiplier.
Each total is compared strictly with
$R=146759943553630590310599705471681762236$.

| Hits | $L$ | $U$ | $U_e$ | Masked $4L$ | Scalar $8U+2$ | Four blocks $15U_e/2+4$ |
|---:|---:|---:|---:|---:|---:|---:|
| 722296729 | 0 | 1 | 2 | 1535722101943589745504963184677355520 | 1535789586183106379475827798891509760 | 1535850321998671350049605951684248576 |
| 722296728 | 36970 | 38 | 38 | 2533679035915572906650878183590256640 | 1537787119672798745013420379630475264 | 1537672396465620467262950535466413056 |
| 722296671 | 5331090 | 5427 | 5428 | 145441543879836468040159439558888284160 | 1828725173076911120204945179692234752 | 1810477434711613294483153496184928256 |
| 722000000 | 1101793054 | 28051231 | 28051232 | 29743002263661794213373631181108724015104 | 1515948528831133780408749573806764881920 | 1421297793364139928252493742834065534976 |

The first row uses only the signed section for the masked column.
The other two entries there show what applying the controls would
cost. The largest affordable unshifted $L$ is 5379931. The probe
checks each first fitting marking and its predecessor. The multiplier
$4L$ is smaller at equal window size, but the necessary window can be
much larger.

For a concrete obstruction to deducing a small unmasked window from
these data alone, take $a=19A-(24D+A-7)$, $e=0$, contact 18 on
$a+u$ sites marked by everyone and 19 elsewhere. Spread the remaining
marks uniformly. At $A=722296728,u=30$, the signed margin is negative,
the squared hit frequencies sum to less than $D$, and the unmasked
bill exceeds the reserve. At $A=722000000,u=10^7$ one can also add
$10^7$ unmarked low sites per trajectory and distribute the marks
uniformly within each group. The same moment test passes, (4) is
negative even with the missed sites, and all three cutoffs are too
costly. These are relaxed data, without a realizability claim.

## Reproduction and formal scope

```sh
python3 -B -m scripts.probes.fourth_order_lists.contact_observable --report /tmp/observable.json
```

The [probe](../../../scripts/probes/fourth_order_lists/contact_observable.py)
checks 648 exact determinant evaluations over the rationals and three
prime fields, 48 degree windows including drops, branch controls and
the bills. It tests the masked rank obstruction with and without zero
in a small grid and checks the production degree inequality.
The divisor controls split a saturated marked histogram
into two factors. A one-unit decrease of the first factor budget paid
by the second leaves total allowance zero yet violates an individual
divisor constraint. [ContactObservable.lean](../../../ArkLib/Research/ProximityGap/Frontier/ContactObservable.lean)
checks degree windows, appending poles and the masked price.
[ContactHankelDifference.lean](../../../ArkLib/Research/ProximityGap/Frontier/ContactHankelDifference.lean)
proves the determinant perturbation identity over a commutative ring.
[HankelMultiplicity.lean](../../../ArkLib/Research/ProximityGap/Frontier/HankelMultiplicity.lean)
already proves the shifted recurrence implication. The geometric,
branch and product arguments above remain written proofs.
