# A signed quotient and tilted supports at rate one sixteenth

Let $n=2^{30}$, $k=2^{26}$, $D=k-1$, $A=204297453$ and
$\gamma=A-D+4$. For every injective grid over a prime field
$p\ge P_{\rm BLS}$, every centre and every positive interleaving width,
at most $\lfloor p/2^{128}\rfloor$ messages have at least $A$ agreements.
This gives **869,444,371 safe errors** and **869,444,372 as a lower
bound on first failure**, seven more than the
[Hermite comparison](hermite-sixteenth.md). The proof is written
with [exact arithmetic checks](../../../scripts/probes/fourth_order_lists/tilted_sixteenth.py).
The exact crossing remains open.

## Signed quotient

Use the [packed scalar trajectories](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
over $F$. Let $G$ be a primitive irreducible equation over $F[X]$
of discounted degree $\Delta$, with selected solutions of degree
at most $D$. In jet variables take a monomial support $M$ defined
by upper bounds on nonnegative integral gradings, including total
degree. Subtract the actual degrees of $G$ in those gradings to
obtain $M'$. Write
$$
 Z=|M|,\quad c_\beta=D|\beta|-\sum_i i\beta_i,\quad
 C=\sum_{\beta\in M} c_\beta=DP-U,
$$
where $P,U$ sum total degrees and derivative weights. Use primes for
$M'$. Let $g_a$ be the forward order of $G$ at site $a$, and
$R_a,R'_a$ the free-chart ranks at orders $m_a$ and
$(m_a-g_a)_+$ on the two supports. Suppose the orders $m_a$ sum
to at least $L$ on the marked hits of each selected trajectory.
A sufficient condition for a polynomial supported on $M$ over
$F(X)$ vanishing on all selected trajectories and coprime to $G$ is
$$
 L(Z-Z')-C+C'+\Delta Z'>\sum_a(R_a-R'_a).                 \tag{1}
$$
The determinant argument allows signed $L$. Below we also bound the
coefficient heights by counting polynomial lifts.

Indeed, suppose every vanishing polynomial on this support is
divisible by $G$. Multiplication by $G$ has matrix $B$ of size
$Z\times Z'$ over $F[X]$. Its image over $F(X)$ is the whole
evaluation kernel by additivity of each grading under multiplication.
Select $Z-Z'$ independent trajectory rows, giving a matrix $E$.
The complementary minors satisfy
$$
 \det E_I=\pm H(X)\det B_{I^c}
$$
for a common nonzero scalar in $F(X)$. For instance choose $V$ with
$EV=1$ and evaluate the determinant of the product of the stacked
matrix of $E$ above the coordinate projection onto $I^c$ with the
column block $[V\ B]$. The product has first block row $[1\ 0]$
and second block row $[V_{I^c}\ B_{I^c}]$. The stacked matrix has
determinant $\pm\det E_I$, as required. Primitivity gives a unit maximal minor of $B$ locally at
every finite prime by injectivity of multiplication after reduction.
Hence $H$ is polynomial.

The entry of $B$ in row $\beta$, column $\nu$ has degree at most
$\Delta+c_\nu-c_\beta$. The coefficients at these bounds are
multiplication by the top discounted form of $G$ with $X=1$.
It is nonzero since each jet monomial in this form fixes the exponent
of $X$. Choose $I^c$ giving a nonzero minor of this top matrix.
Then $\deg\det B_{I^c}=Z'\Delta+C'-\sum_{I^c}c_\beta$, whereas
$\deg\det E_I\le\sum_I c_\beta$. Thus $\deg H\le C-C'-Z'\Delta$.

At $a$ choose $I^c$ with unit minor. Modulo $T^{m_a}$, $T=X-a$,
the rows of $E$ marking $a$ factor through the local chart image,
since each solution taking the marked value can be written as that
value plus $T$ times a polynomial. Multiplication by the chart of
$G$ injects the primed image into the unprimed one by additivity of
order, and every marked evaluation kills that subspace. Thus the
marked rows have image length at most $R_a-R'_a$, also on the
restricted columns $I$. If $r_a$ rows mark $a$, the other rows add
at most $(Z-Z'-r_a)m_a$ to the image length. Smith reduction of
$E_I$ now gives $\operatorname{ord}_a H\ge m_a r_a-R_a+R'_a$.
Summing contradicts (1).

## A polynomial lift with the same margin

There is also a direct dimension argument. Take a nonnegative
integer $H$ with $H\ge L$, $H\ge c_\beta$ throughout $M$, and
$H-\Delta\ge c_\nu$ throughout $M'$. Use polynomial coefficients
of strict discounted degree below $H$. There are $HZ-C$ scalar
parameters. At each site impose membership of the free-chart
image in the subspace obtained by multiplying the primed image
by the chart of $G$. As above, this costs at most $R_a-R'_a$.

The full evaluation matrix has rank at most $Z-Z'$ over $F(X)$
by the global multiples of $G$. Pick a basis of trajectory rows.
Evaluation on each gives a polynomial of degree below $H$, and
the local conditions force vanishing of total order at least $L$
on its marked hits. So imposing zero on this row costs at most
$H-L$ scalar conditions, valid even when $L<0$. Vanishing on all
basis rows forces vanishing on every selected trajectory.

Every global multiple in this space has a multiplier in $M'$ of
discounted degree below $H-\Delta$ by primitivity and additivity.
Conversely all such multiples meet the imposed local and trajectory
conditions. Their dimension is $(H-\Delta)Z'-C'$. Subtraction
leaves dimension at least
$$
 HZ-C-\sum_a(R_a-R'_a)-(H-L)(Z-Z')-(H-\Delta)Z'+C',
$$
exactly the margin of (1). In particular, positivity gives a proper
polynomial cut with this height bound and simultaneous local
quotient contact.

## Exact loss for a tilted support

At a translated site use $Y_0=T Z_0$, $Y_j=Z_{j-1}+T Z_j$ for
$1\le j\le4$. Write a monomial as $Y_0^bY_1^iY_2^jY_3^aY_4^r$,
$x=i+j+a+r$, $p'=i+2j+3a+4r$. Start with
$b+x\le v$, $p'\le W$, $r\le c$. Adding $hx+r\le B$ for integral
$h\ge1$ removes exactly
$$
 \sum_{p'\le W,\ r\le c,\ hx+r>B} Q(m,c-r),\qquad
 Q(m,C)=\sum_{l\ge0}(m-4l-\min(l,C))_+                    \tag{2}
$$
from the enlarged rank at order $m$, summing over nonnegative
positive-slot tuples, provided
$$
 H=\lfloor(B-c)/h\rfloor+1,\qquad v\ge W+m,\qquad 5(2H-W)\ge4m.
$$
Translation of $Y_0$ by the received value preserves both supports.

To prove this, project the original kernel onto the omitted source
coordinates with coefficient levels $0\le l<m$. For each coordinate
take $\delta=(m-b-l)_+$. It gives a kernel pivot if $\delta$ is
accepted by the [triangular test](triangular-contact.md#formula).
Use exactly this promotion, taking the coordinate itself for zero.
These vectors form a basis by triangular independence and the exact
rank formula, since the accepted amounts form an initial segment.

For positive promotion let $C=c-r$ and
$u=\max(\lceil\delta/4\rceil,\lceil(\delta-C)/3\rceil)$.
Every term has positive degree at most $x+u$ with $u\le b,W-p'$.
If $x+u\ge H$, then
$$
 i+u\ge 2(x+u)-W\ge 4m/5\ge\delta
$$
by $\delta\le4u$ and $\delta+b+l=m$. Use just the $s=0$ entries
of the [table](../../../scripts/probes/fourth_order_lists/triangular_contact.py).
Distribute $\delta-u\le i$ first-slot letters over $u$ entries
with capacity two each, raised to three on $\min(u,C)$ entries.
This suffices by $\delta\le3u+\min(u,C)$ and spends weight $u$.
The unique term of maximum positive degree is
$$
 \pm T^{l+u}Y_0^{b-u}Y_1^{i+u}Y_2^jY_3^aY_4^r .
$$
Indeed each entry has a pure first-slot term with unit coefficient.
Every alternative contains an ordinate, losing at least one positive
degree and gaining at most one fourth exponent. Hence $hx+r$ cannot
increase. The displayed term survives since $l+u\le l+b<m$.
If $x+u<H$ no term is omitted. Thus every nonzero projection has
the displayed leading term or is a single coordinate. These terms
are distinct since $b+l$ and $r$ recover $\delta,u$ and the original
coordinate. The nonzero projections are independent.

For an omitted tuple at ordinate and coefficient levels $b',l'$,
the coordinate is a leading term whenever $b'+l'\ge m$.
Otherwise it is one exactly when $l'\ge u$ computed with
$\delta=m-b'-l'$. Indeed then $\delta\le4l'$ implies
$\delta\le4m/5$, so its first exponent is at least
$2H-W\ge\delta$. The inverse move subtracts $u$ from that exponent
and $l'$, adding $u$ to $b'$, and the same table construction works.
Uncovered coordinates therefore have
$b'<m-4l'-\min(l',C)$. The total cap permits all of these by
$v\ge W+m$. Subtracting the projected kernel dimension from the
omitted dimension proves (2).

The same proof applies to simultaneous caps on
$a_1i+a_2j+a_3a+a_4r$ with $a_1>0$ and $0\le a_j\le ja_1$,
if every omitted tuple has $x\ge H$ with the same guard.
The pure first-slot term dominates each grading by derivative weight.
Count the omitted union once. The guard matters. At
$(m,W,v,c,h,B)=(6,5,11,1,2,5)$ the unrestricted rank is 240,
and (2) predicts loss 49, yet direct substitution modulo 1000003
gives rank 175.

## Counting and comparisons

For the omitted region put $l=W-p'$, $z=l+j+2a$. Then
$x=W-3r-z$ and $hz+(3h-1)r\le hW-B-1$. This parametrization
automatically gives $i\ge 2x-W\ge0$. At fixed $r$ the prefix sums
of $1,z,z^2,l,zl$ in $z$ have period dividing two and degree at most
five by the geometric series with steps $1,1,2$ and its moment
derivatives. They suffice to sum $1,b+x,p'$ over $0\le b\le v-x$.
Split $r$ at $c-r=\lfloor m/5\rfloor$ for $Q$. On each side and
each residue modulo $\operatorname{lcm}(4,2h)$ the three moments
and rank contribution are polynomials of degree at most five in
the progression index, since $Q$ is piecewise quadratic and the
tuple count cubic. The verifier sums Newton differences and checks
all six tilted supports independently by cone counting at contact 18.
It also checks (2) on six small substitution matrices.

Use the [Hermite primary and deletion schedule](hermite-sixteenth.md#deletion)
at the new $A$. The sixfold primary margin is 70293722. The Early
and 145 Middle comparisons and 28 Late boundaries pass, leaving
9516 triples including the empty product. For the four remaining
irreducible quartics use the [separant bound](dual-sixteenth.md#the-dual-comparison).
For total degree $d$, weight $w$, positive degree $\mu$,
$\Delta=dD-w+e$ with $e\ge0$, take
$$
 m_a=b-\alpha g_a,\quad L(e)=bA-\alpha(\Delta+\gamma),\quad
 v=\lfloor L(0)/D\rfloor .
$$
Primitivity gives $0\le g_a\le d+w$ and on any $A$ hits of a regular
solution the contacts sum to at most $\Delta+\gamma$. Both local
orders are positive. In (1) subtract
$n\max_{0\le g\le d+w}(R(b-\alpha g)-R'(b-(\alpha+1)g))$
from the left side to obtain $F(e)$. With fixed physical supports
its slope is $Z'-\alpha(Z-Z')$. The verifier checks positive slope
and $F(0)>0$, covering every excess. In the polynomial lift take
$H=L(0)+e$. Then $H\ge L(e)$, $H-Dv\ge0$, and
$H-\Delta-D(v-d)=L(0)-Dv+w\ge0$. All physical widths in the
lift are nonnegative. Its net change at excess $e$ is exactly
$e[Z-(\alpha+1)(Z-Z')]$.

For $w=28$ take $d=53,54$ and
$(s,W/s,c/s,j)=(36,28757872,4245512,18)$. For $w=27$ take
$d=59,60$ and $(4,29740000,4346000,20)$. Set
$b=19957000s+j\alpha$. Since $w\le3\mu+4$ and $\mu\le w$,
the following rectangular tests with $x\le X$ cover all cases
except $(d,w,\mu)=(53,28,21)$. The drops on $(v,W,c,X)$ are
$(d,w,4,\mu)$.

| $w$ | $\mu$ | $X/s$ | $\alpha$ |
|---:|---:|---:|---:|
| 28 | 8–18 | 25207831 | 7516062 |
| 28 | 19 | 25207831 | 7512462 |
| 28 | 20 | 25100462 | 7511760 |
| 28 | 21 | 24957790 | 7511152 |
| 28 | 22–28 | 24759728 | 7510680 |
| 27 | 8–27 | 25400000 | 848000 |

For the exception let $\tau$ be the largest $r$ among terms with
$x=21$. Since $21+3r\le28$, it lies in $\{0,1,2\}$. Terms with
$x\le20$ have $14x+r\le284$. Thus replacing the rectangular cap
by $14x+r\le B$ gives exact drop $294+\tau$. The minimum margin
below is divided by $(b-\alpha)(Z-Z')$ and rounded down.

| $\tau$ | $B$ | $\alpha$ | $v$ | Minimum | Worst $g$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 12593438928 | 7511182 | 2185302959 | 0.372218 | 18 |
| 1 | 12587471064 | 7511135 | 2185302970 | 2.895945 | 18 |
| 2 | 12581361576 | 7511087 | 2185302982 | 5.952546 | 18 |

The rectangular comparison fails on this exception. Holding the
tilted supports fixed and lowering $A$ by one subtracts one from
each normalized margin, so this certificate stops at $\tau=0$.

Finally use the [same population charges](hermite-sixteenth.md#population)
at the new $A$. The proper cuts only need jet degrees over $F(X)$.
Each fits the ordinary ladder at level
$\lceil2232000000/(d-1)\rceil<k-2600$, including its weight cap
$W$ divided by $w-3$. It matters here to use each row's own $W$.

| $(d,w)$ | $W$ | $\lceil W/(w-3)\rceil$ | Charged level |
|---|---:|---:|---:|
| $(53,28)$ | 1035283392 | 41411336 | 42923077 |
| $(54,28)$ | 1035283392 | 41411336 | 42113208 |
| $(59,27)$ | 118960000 | 4956667 | 38482759 |
| $(60,27)$ | 118960000 | 4956667 | 37830509 |

With the same singular and earlier deletion
charges, the four branches cost at most
$132704645737484058508193462133943932135$. The overall maximum at
$(60,27,3)$ is $152564672333019070050966642745929552394$,
leaving $1530515288939586377855511780971972091$ below the minimum
budget. Replay from the repository root with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/tilted_sixteenth.py
