# Equations affine in the third derivative at 722,236,260 agreements

At half rate, **one equation** of the following form carries at most
$146759943001874977602744680389609468896$ regular listed trajectories
at $722236260$ agreements. This is below the
[residual requirement](residual-synthesis.md)
$R=146759943553630590310599705471681762236$ by
$551755612707855025082072293340$. This written exclusion leaves other
types of equation open.

Take one centre on any injective grid of length $n=2^{30}$ over a prime
field $p\ge P_{\rm BLS}$, any positive finite interleaving width and the
[packed coefficient field](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
$F$. Put $K=F(X)$, $k=2^{29}$, $D=k-1$, $L=k+4$. Use ordinary
coordinates $y=Y_0,v=Y_1,h=2Y_2,s=6Y_3$ and the equation
$$
 H=24 B Y_4-C_1s-C_0,\qquad B,C_1,C_0\in F[X,y,v,h],\quad B\ne0.
$$
Assume $H$ primitive over $F[X]$, irreducible in the jets over $K$,
of exact jet degree $22\le d\le35$, exact weight eleven for weights
$(0,1,2,3,4)$ and discounted degree $\Delta$ for weights
$(1,D,D-1,\ldots,D-4)$ including $X$, with $\Delta+4<p$.
The [inherited degree bound](active-products.md) suffices. Count distinct
packed polynomials of degree at most $D$ solving $H$ identically on
their jets with $B$ nonzero along the trajectory as an element of $K$.

For grade $\mu$ take the maximum of $3t+2x$ over monomials of total
jet degree $t$ and positive-slot length $x$. Write $e=\Delta+11-dD$.
The same population ceiling holds in each row. The first uses only
the automatic inequalities $\mu\ge3d$ and $e\ge0$.

| Degrees | Minimum grade | Minimum $e$ | Sufficient agreements |
|---|---:|---:|---:|
| 22–35 | $3d$ | 0 | 722236260 |
| 22–28 | $3d+16$ | 0 | 722202163 |
| 22–28 | $3d+16$ | $D$ | 722195910 |
| 22–28 | $3d+20$ | $2D$ | 722168575 |

There is no minimum length assumption on the weight-eleven monomials.
The proof first prices a nonzero determinant using an extra degree cap.
When the determinant vanishes, the pole orders in $h$ restrict the
equation enough to count in two other coordinate systems.

## The cofactor for large deficits

Choose $A$ marked hits per word, with $A$ taken from the appropriate
row or the degree-specific calculation below. Use the
[forward orders](saturated-contact.md#1-a-sharp-contact-inequality)
$g_a$ of $H$ and set
$$
 u=\Delta+A-D+4-\sum_{\rm marks}g_a,\qquad \eta=A-D+4-U.
$$
Regularity gives $u\ge0$ by the last partial degree bound.
The replay chooses $1\le U<31000000<A-D$ separately for each $d$.
Use the [weight-eleven support](early-eleven.md#two-deficit-intervals)
$(m,W,v_0,c_*,h_*)=(320000,235968,429120,43904,1510720)$ for
order, weight, degree, last exponent and grade. Its
[source surplus](critical-product.md#the-source) is
$$
 S(A)=842294866445032463288787092097078892
 +(A-722000000)\,558388906022511951663630080000 .
$$

Take minimum grade $\mu_0$ and $e\ge jD$ as in the table.
Count quotient monomials and integers $l\ge1$ with caps
$(W,v_0,c_*,h_*)-l(11,d,1,\mu_0)$. For $j>0$ impose also
$$
 t+(d+j)l\le
 \left\lfloor\frac{m\cdot722250000+W+185500000}{D}\right\rfloor.
$$
Call the count $M$. Indeed if even one trajectory with $u\ge U$
escapes the [maximizing cofactor](critical-product.md#one-cofactor-for-all-choices-of-hits),
the maximizing ratio is at most $\eta$. Every source polynomial
of positive discounted deficit $a=mA-\Delta(Q)$ is divisible by
$H^l$ with $l=\lceil a/\eta\rceil$. Its quotient monomials satisfy
$$
 Dt\le mA+W-a-l(\Delta+11)<mA+W+\eta-l(d+j)D .
$$
Here $A\le722250000$ and $0<\eta\le185500000$. Grouping the
source spans in blocks of at most $\eta$ consecutive deficits
therefore gives $S(A)\le\eta M$. The replay verifies the strict
opposite inequality. Thus all such trajectories are on one
[regular proper section](primary-w-half.md#regular-proper-sections)
of price
$$
 C_d=\left\lceil(8/3)(k+80)^3\phi(d,11;429120,235968)\right\rceil .
$$
Here $d\ge12$, the section caps are below $k-2600$, $6A\ge n$,
$10(A-k)\ge n$ and $mn+5<\lfloor P_{\rm BLS}/2^{128}\rfloor$.

## An extra cap for the determinant

For $u<U$ the marked order sum exceeds $\Delta+4$. Hence the
[Taylor tails](saturated-contact.md#2-detecting-the-kernel-with-only-r-rows)
$c_k,\ldots,c_{k+3}$ are local parameters at each regular trajectory,
where $c_i=\mathcal D^iy/i!$ and
$$
 D_0=\partial_X+v\partial_y+h\partial_v,\qquad
 \mathcal D=D_0+s\partial_h+F_*\partial_s,\qquad
 F_*=bs+c=(C_1s+C_0)/B .
$$
Use the unshifted size $r=4U$ determinant
$$
 \mathcal H=\det\left(\mathcal D^{i+j} I_2/(i+j)!\right)_{0\le i,j<r},
 \qquad I_2=-F_{*,h}/12+\mathcal D b/8-b^2/32 .
$$
Indeed the first two normalized partials are $-b/4,-F_{*,h}/12$.
[Locator cancellation](amplified-hankel.md#locator-cancellation)
gives numerator degree at most $2u-2$ and denominator degree at most
$2u$ on each trajectory. Thus the unshifted Taylor coefficients obey
a recurrence of length $2U$ from that index on. Triangular column
operations put the determinant in the $2U$-th power of the point ideal.
The characteristic exceeds $k+3,\Delta+4,d,32U+200$.

On $K[y,v,h,s]$ use caps $(d-1,8,1)$ per level in total degree,
weight and $s$-degree. The operator $B\mathcal D$ raises levels
by at most one since $B$ omits $s$ and the numerator of $F_*$
is affine in $s$. The polynomial $\mathcal D B$ has level one.
The numerator $B^2 I_2$ has level two by the quotient rule. The identity
$$
 B^{i+1}\mathcal D Z=(B\mathcal D)(B^i Z)-i(\mathcal D B)B^i Z
$$
places $B^{i+2}\mathcal D^i I_2$ at level $i+2$, so the cleared
determinant has level $r(r+1)$. Similarly $B^i c_i$ has level at
most $i+1$ starting from $y$, so the four tails clear at level $L$.

The normalized degree of this filtration is
$$
 \mathcal E_d=V(d-1,8)-V(d-2,5),\qquad
 V(a,b)=\big(4ab^3-(11/6)b^4\big)/6 .
$$
The first term is the [four-coordinate volume](linear-denominator.md#2-a-determinant-bound-on-four-coordinates).
The removed region translates by one unit in the scaled $s$ exponent,
costing one degree and three weight units. The boundary has zero volume.
If $\mathcal H$ is nonzero in the function field, the
[amplified counting lemma](amplified-hankel.md#level-and-multiplicity)
now bounds this population by
$$
 \mathcal E_d L^3 r(r+1)/(2U)=\mathcal E_d L^3(8U+2).
$$
Indeed the local parameter and separator argument there uses only
the filtration degree, multiplicity and levels just verified.
The points are distinct already in $y=f(X)$.

## Consequences of an identically zero determinant

Suppose $\mathcal H=0$. We use several leading terms $g$ of $I_2$
with leading derivation $\delta$. If the chosen grading bounds the
derivative increment by $b_*$ and $I_2$ has degree at most $a_*$,
the entries have bounds $a_*+(i+j)b_*$. Every determinant term
has the same total bound, so the determinant with $g,\delta$ vanishes
as well. This includes cases where a derivative has zero top component.
Pole orders can be used as degrees, including half-integers after
adjoining a square root.

Here is the [Taylor column argument](four-observables.md#3-why-a-block-dependency-forces-a-rational-primitive)
with the bounds required here. For $\mathcal T(g)=\sum_i\delta^ig\,t^i/i!$
use the first $N=2r-1$ coefficient rows and the columns
$$
 t^j\ (0\le j<r-1),\qquad t^j\mathcal T(g)\ (0\le j<r).
$$
Eliminating the polynomial columns then reversing the remaining
columns recovers the scalar Hankel matrix. Order by increasing $j$,
polynomial first for ties. When $\delta g\ne0$, the first two columns
are independent on two rows. At the first singular square prefix,
the last column is a combination of the earlier columns on that many
rows. Apply $\delta-\partial_t$ and retain one fewer row. Each column
maps to $-j$ times its predecessor within the family. Invertibility
of the preceding prefix forces the coefficient $q$ of the last
column's predecessor to satisfy $\delta q=-j$. Thus $w=-q/j$
satisfies $\delta w=1$.

In models $\delta Y=K_0(u_*),\ \delta u_*=V_0(u_*)/Y$ with
$g=f(u_*)/Y^2$, this gives $w=YG(u_*)$ by comparing homogeneous
powers of $Y$ in Cramer's rule. In row $i$ a column has exponent
$j-i$ in the first family and $j-i-2$ in the second. Hence
$$
 V_0G'+K_0 G=1. \tag{1}
$$
All such $K_0,V_0,f$ below have degrees at most two. Differentiating
$Y^{-a}f$ replaces $f$ by $V_0f'-aK_0f$ and increases $a$ by one.
After factoring the $Y$ powers, entry degrees are at most $2+2N$.
In particular $N<3\cdot10^8$ and the Cramer height is below
$30N(N+4)<10^{22}$. The further change of columns in the simple-pole
test below has Cramer height at most
$N(30(N+4)+N10^{22})<10^{40}<p$.

### Simple poles

Pass to a generic root of an $h$-dependent factor of $B$ over
$K(y,v)$. Its root $\phi$ is separable since $\deg_h B\le3<p$.
Put $P=h-\phi$. Irreducibility prevents cancellation of a common
factor of $B,C_1,C_0$, even after passing to this root by minimality.
For a simple root put $Y=P$, $u_*=s$. The leading derivation has
$K_0=s+\kappa$ from $\mathcal D P$ modulo $P$, and $V_0$ the
nonzero affine residue of $F_*$. Lower coefficient derivatives
cost no pole order. The leading symbol is
$$
 g=Y^{-2}\left(V_0/12-(V_0')^2/32-K_0V_0'/8\right).
$$
Its numerator has degree $\deg V_0\in\{0,1\}$, so $\delta g\ne0$
by the leading term of $-2K_0 f$.

Apply the [scalar simple-pole test](four-observables.md#4-explicit-classes).
In detail $K_0/V_0$ has nonzero polynomial part. A solution of (1)
must have growth exponent $-1$ at infinity as $K_0G$ dominates
$V_0G'$. Thus $G^2 f$ is nonzero of negative growth exponent.
Replacing $t^j$ by $(YG+t)^j$ within each family gives Taylor columns
of homogeneous functions, independent within each equal power of
$Y$ since $1,G^2 f$ are independent. A first singular prefix would
have dependence coefficients killed by $\delta$ by the same
$\delta-\partial_t$ argument. A nonzero such coefficient $Y^a H_0(s)$
must have $a=0$, since $H_0'/H_0=-aK_0/V_0$ and a logarithmic
derivative is proper at infinity. All exponent differences have
magnitude below $p$, and the second height bound above makes a
derivative-zero $H_0$ scalar. This contradicts equal-power independence.
So no simple factor survives.

### Multiple poles

Let the root have multiplicity $m_*=2$ or $3$. First suppose $b$
has the full pole order $m_*$ and leading coefficient $\beta\ne0$.
Take
$$
 u_*=P^{m_*-1}s,\quad Y=P^{m_*},\quad
 K_0=m_*u_*,\quad V_0=(m_*-1)u_*^2+\beta u_* .
$$
Indeed give $P$ degree $-1$ and $s$ degree $m_*-1$. The increment
is $m_*$, attained by $\mathcal D P$ through $s$ and by
$\mathcal D s$ through $\beta P^{-m_*}s$. The pole order of $c$
is at most $m_*$. Coefficients in the separable extension of $K(y,v)$
have smaller derivative increment since $h=P+\phi$ is regular.
The leading part of $I_2$ is
$$
 g=Y^{-2}(-m_*\beta u_*/24-\beta^2/32).
$$
In fact the $b_hs$ terms combine with multiplier $1/8-1/12$,
and $c_h$ has pole order at most $m_*+1<2m_*$. The quadratic
coefficient of $V_0 f'-2K_0 f$ is nonzero. Equation (1) is impossible
at zero. A pole of $G$ there gives a nonzero highest pole from
$\beta u_* G'$ by the height bound. A regular $G$ gives zero.
Hence $b$ has order at most $m_*-1$.

At a double root $c$ must now have pole order two with leading
coefficient $C\ne0$. Take
$$
 u_*=P^{1/2}s,\qquad Y=P^{3/2},\qquad
 K_0=3u_*/2,\qquad V_0=u_*^2/2+C,\qquad g=C/(6Y^2).
$$
Use $s$ degree $1/2$ and increment $3/2$. The leading terms of
$\mathcal D P,\mathcal D s$ are $s,C/P^2$. Only $-c_h/12$
contributes at order three, as the $b_hs$ and $\mathcal D b$
terms have order at most $5/2$. Again $\delta g\ne0$.
Equation (1) would imply
$$
 \big((u_*^2+2C)^{3/2}G\big)'=2\sqrt{u_*^2+2C}.
$$
Choose at infinity the square root beginning $u_*+C/u_*+\cdots$.
The right side has coefficient $2C\ne0$ at $u_*^{-1}$, whereas a
Laurent derivative has zero such coefficient. This excludes double
roots.

## Two direct counts

### When B omits h

Now $b,c$ are polynomials in $h$ of degrees at most four and five
respectively. Suppose $b$ has leading term $\beta h^a$, $a=3,4$.
Give $h,s$ degrees $1,a+1$ over $K(y,v)$. The increment is at most
$a$, with
$$
 \delta=s\partial_h+\beta h^as\partial_s,\qquad
 g=a\beta h^{a-1}s/24-\beta^2 h^{2a}/32 .
$$
The term $c\partial_s$ costs at most $5-(a+1)<a$ and $c_h$
has degree below $2a$. The $s^2$ coefficient of $\delta g$ is nonzero.
Holding the independent coordinate $I=s-\beta h^{a+1}/(a+1)$ fixed,
$\delta w=1$ gives $\partial_h w=1/(I+\beta h^{a+1}/(a+1))$.
The right side has simple poles, impossible for a rational derivative.
Thus $\deg_h b\le2$.

As in the [affine chart](linear-denominator.md#1-a-direct-count-when-the-third-jet-occurs-affinely)
take $M=B,z=Bs$. The last two components of $M\mathcal D$ are
$z$ and $(D_0 B+C_1)z+BC_0$. Use the following costs.

| $y$ | $v$ | $h$ | $z$ | Increment |
|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | $d$ | $d-1$ |
| 0 | 1 | 2 | 10 | 8 |
| 0 | 0 | 1 | 3 | 2 |

The first increment covers $z\partial_h$ even for small $\deg B$.
For $BC_0\partial_z$ the costs are at most $d-1,8,2$ by the
original caps. The $z$ coefficient has those caps since $\deg_h C_1\le2$
and $B$ omits $h$. The remaining terms $M D_0$ and multiplication
by $M,\mathcal D M=D_0 B$ respect the same increments.

### A triple factor in h

The weight bound $\mathrm{wt}(B)\le7$ now forces $B=P^3R_0$,
where $P\in K[y,v,h]$ is primitive linear in $h$ of weight two
and $R_0\in K[y,v]$ has weight at most one. Here $P$ denotes the
polynomial factor before normalizing its leading coefficient in
$h$. The full pole exclusion gives $P\mid C_1$. Write $a=\deg P$,
so $3a+\deg R_0\le d-1$. Set $M=P^2R_0,z=PR_0s$. The last
two components of $M\mathcal D$ are
$$
 Pz,\qquad P D_0(PR_0)z+P_hz^2+(C_1/P)z+R_0C_0.
$$
Use costs $(1,1,1,d-2a)$ and $(0,1,2,6)$ with increments
$d-1-a,6$. For instance $P_h$ has degree at most $a-1$ and
weight zero, and $R_0C_0$ has degree at most $2d-1-3a$ and
weight at most twelve. The other terms satisfy the same increments
after subtracting the differentiated slot, as do multiplication
by $M$ and $\mathcal D M=D_0 M+2P_h z$.

### Volumes

In both cases the recurrence
$$
 (i+1)N_{i+1}=(M\mathcal D)N_i-i(\mathcal D M)N_i,\qquad
 N_i=M^i c_i
$$
gives polynomials through $k+3$. By the [product span argument](logarithmic-jet.md#counting-in-the-original-coordinates),
for any finite set of $N$ targets products of at most $m'$ Taylor
coefficients through $k+3$ span dimension at least
$N(m')^4/24+O((m')^3)$. Indeed $y$ separates the points and
the tails are local parameters. Clearing all products by $M^{m'L}$
is injective. On scaling exponents by $m'L$, the caps are the
increments, with $1/L$ added to the first for the starting $y$.
Thus $N$ is at most $L^4$ times the normalized volume.

In the first chart, with $T=d-1+1/L$, the scaled $h,z$ exponents
lie on the triangle $H_0+3Z\le2$. The $v$ width is
$8-2H_0-10Z$ and the $y$ interval has upper endpoint
$T-H_0-dZ$ minus the $v$ exponent. The vertex values of the
width and mean ordinate length are respectively
$$
 w=(8,4,4/3),\quad t=(T-4,T-4,T-(2d+2)/3).
$$
All intervals are ordered by checking vertices. Integrating the product
of the two affine functions over the triangle of area $2/3$ and
multiplying by $24$ gives
$$
 W_d=(4/3)\big((\sum w_i)(\sum t_i)+w\cdot t\big).
$$
In the triple chart integrate over $v+2H_0+6Z\le6$ in scaled
exponents. Averaging the ordinate length over the four vertices
gives normalized volume
$$
 72\left(d-1-a+1/L-(9+d-2a)/4\right).
$$
The replay checks nonnegative endpoints and that this is below
$W_d$ for every $1\le a\le\lfloor(d-1)/3\rfloor$.

## Exact replay

For each fixed equation take the larger of the determinant price
and the two direct prices, then add the cofactor once. The replay
chooses the largest integer $U$ with
$$
 C_d+\max\{\lceil W_d L^4\rceil,
 \lceil\mathcal E_d L^3(8U+2)\rceil\}<R .
$$
For this split and each grade and excess profile it finds the first
$A\ge722000000$ with $S(A)>\eta M$. The difference is increasing
because $M$ is smaller than the slope of $S$. The first row of the
initial table uses the following degree-specific results.

| Degree | $U$ | Sufficient hits |
|---:|---:|---:|
| 22 | 26594834 | 722236260 |
| 23 | 25130039 | 722228602 |
| 24 | 23817730 | 722218882 |
| 25 | 22635275 | 722207437 |
| 26 | 21564307 | 722194550 |
| 27 | 20589770 | 722180467 |
| 28 | 19699200 | 722165398 |
| 29 | 18882195 | 722149528 |
| 30 | 18129999 | 722133014 |
| 31 | 17435196 | 722115995 |
| 32 | 16791459 | 722098590 |
| 33 | 16193357 | 722080901 |
| 34 | 15636204 | 722063019 |
| 35 | 15115934 | 722045018 |

The [exact verifier](../../../scripts/probes/fourth_order_lists/affine_third.py)
recomputes the source, counts shifted supports at two evaluation
parameters, integrates the determinant volume by slicing, and uses
edge-midpoint quadrature for the quadratic integrand in the direct
chart. It checks 35 comparisons, including failure of the chosen
surplus inequality at the preceding hit count. This does not imply
failure of list safety at that count. The operator arguments are
written proofs. No production matrix evaluation or Lean verification
is claimed.

    python3 -B scripts/probes/fourth_order_lists/affine_third.py
