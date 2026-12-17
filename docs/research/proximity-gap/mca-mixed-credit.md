# Half-rate MCA with an adjusted primary window and mixed degree credits

For $n=2^{30}$, $k=n/2$, $D=k-1$, set
$A=727860000$ and $\gamma=A-D=190989089$.
Use the same prime lower bound (the BLS scalar prime), arbitrary
injective grid, positive finite width and tolerance $2^{-128}$ as in
[Counting fixed orders with polar intersections](mca-polar-orders.md). Take
$B=154095187621958656428822154526901524485$.
Subject to the geometric and interpolation arguments there and in
[Two bounds on marked orders and one quartic mean](mca-two-mark-bounds.md), the following
changes give **345,881,824** safe errors at half rate. If a first failure
exists, it is at least **345,881,825**. This adds 30,000 safe errors
to that two-mark estimate. The separate [compression argument](mca-polar-compression.md)
gives a higher half-rate bound. The interest here is in the local
comparisons and their combination with a global constraint.

## The primary and the four polar sums

Use the [mixed-pivot construction](mca-mixed-graph.md) §1. Write the
exponents of the scalar and four jets as $(c,s,i,j,\ell)$ and put
$x=i+j+\ell$, $t=s+x$ and $I=i+2j+3\ell$.
Take primary multiplicity 150 and caps
$$
 (c+t,t,I,\ell,j+2\ell,j+\ell,2j+3\ell,t+2\lceil x/2\rceil)
 \le (13557,203,88,24,49,39,81,255).
$$
The same calculation works for the new constraints. Replacing the
value jet by the value jet plus an affine function of the scalar, in
either direction, does not increase any of the caps.
The sums of 1, t, local rank, t², and t times local rank before
restoring scalar choices are
$$
 3330800,\quad399970452,\quad138566388,\quad
 55654062976,\quad11120197664.
$$
The resulting population is 44,759,015,948 and the net is
17,110,447,414,200. Keep the multiplicity-1000 auxiliary unchanged,
including the signed lower bound at jet degree 1356.

Apply the polar estimate without changing its fixed-order, residual
or graph arguments. The upper primary index is now 88 and the common
boundary cap is $Y=(h+13557,1559,664)$. Recompute every price and
radius test for the new A. The auxiliary heights and the four rational
parameters in each row are unchanged. The polar replay gives

| Assigned index | Spare index | Auxiliary height | Upper rank sum | Cost in ppm of B |
|---|---:|---:|---:|---:|
|0–45|88|120000|7187422723574549|985950|
|46–60|42|110000|5712475154466809|985012|
|61–75|27|90000|4777490641224960|982610|
|76–88|12|87000|5016802225120629|988647|

The smallest gap between net and $\gamma$ times the upper sum
is 1,149,025,921,407,025,842,751. Thus the retained count cannot
exhaust B. The small-factor clipping and simultaneous divisibility
arguments still apply through auxiliary height 125000.

## Quotient columns at the actual level

Let C be the product of small factors that exceed their regular cap.
If C is nonempty then every member at level L is divisible by $C^L$. Suppose
C has respective maxima at least $(a,d,w)$ in height, jet degree
and index. Even after extending scalars to the rational function field,
each monomial of a level member has jet degree at most
$$
 V_L=\min(1356,\lfloor(1000 A-1-(L-1)\gamma)/D\rfloor).
$$
Indeed otherwise there is no nonnegative X-degree for that column in
the original space. Absent columns remain absent upon taking the span.

In the quotient, the linear caps are therefore bounded by
$$
\begin{aligned}
 c+t&\le h-La,& t&\le V_L-Ld,& I&\le574-Lw,\\
 \ell&\le157-L,& j+2\ell&\le315-2L,& j+\ell&\le259-L,\\
 2j+3\ell&\le528-3L,& t+x&\le1704-L\max(d,2\lceil w/3\rceil).
\end{aligned}
$$
Each maximum adds on products. A third-order letter accounts for the
four decrements involving $\ell$. The last bound uses $t\ge x$
and $3x\ge I$ on a monomial attaining the index. Only the linear
consequence of the rounded cap is used after division.

For each pair $(j,\ell)$ satisfying these caps add one over the
interval of positive-jet counts
$[j+\ell, j+\ell+574-Lw-2j-3\ell]$, skipping empty intervals.
At count x the resulting multiplicity counts positive-jet triples.
For each triple sum $h-La+1-t$ over t from x through the minimum
of the height, jet-degree and remaining $t+x$ limits. A negative
cap or an empty range contributes zero. Multiplication by $C^L$
is injective. The resulting monomial count bounds the level rank.

At height 125000 the lower corner $(5,5,14)$ excludes index at least
14. At height 24000 the lower corner $(1601,1,3)$ excludes height
above 1600. For each index in the next table, set a and d both one
above the tabulated maximum and use auxiliary height 125000.

| Index |3|4|5|6|7|8|9|10|11|12|13|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum jet degree |46|44|41|38|36|33|30|26|21|15|7|

The smallest net surplus among all thirteen exclusions is
1,528,869,246,677,739,583,169. Since the bounds decrease, each
factor inherits the bound at its own index. The terminal replay
deliberately checks the entire older table through height 1640.

## A fixed mixture of two degree estimates

Use the notation of [Two bounds on marked orders and one quartic mean](mca-two-mark-bounds.md).
In particular $M=N-K$, $z=\max(4,d)$, and $C_y$ is a credit
with $n^{-1}\sum_y C_y\le\delta-\Delta(Q)$. Keep the same
strict assignment and separant, the locator subtraction and the
two height endpoints. The local free orders satisfy $0\le g_y\le d+w$.
All choices below are made once for the factor and its fixed partition,
before any site is tested.

For the ordinary two-mark comparison choose any integers with
$0\le\eta\le\beta\le\lfloor K/M\rfloor$ at the upper height.
Use $q=b-(\beta-\eta)a_y-\eta g_y$, for any fixed integer intercept b
satisfying the positivity checks. The proof of (H) replaces the old
slope by $\beta$. The two degree coefficients are $K-\eta M$
and $K-\beta M$, nonnegative at both endpoints. Explicitly the
required positive quantity is
$$
 M(bA-\eta\gamma)+(K-\beta M)D\lambda-D(J-J')
 +(K-\eta M)C_y-n[R(q)-R'(q-g_y)].
$$
Indeed summing the marked term gives at least
$M[bA-(\beta-\eta)\Delta(Q)-\eta(\delta+\gamma)]$.
The remaining term from $K\delta$ is the sum of
$(K-\eta M)(\delta-\Delta(Q))$ and $(K-\beta M)\Delta(Q)$.
Use the grid credit for the former and $\Delta(Q)\ge D\lambda$
for the latter. The analogous one-mark comparison takes
$q=b-\beta g_y$ and the remaining degree is at least
$(K-\beta M)zD$.

At $\eta=0$ we can use the inner rank itself at each of the finitely
many contact caps. With $(x,C)$ denoting a contact cap and its
associated credit for content up to j, use
$$
  \min_{(x,C)}\{K C+nR'(q-a_y-x)\}.
$$
For the actual option, $g_y\le a_y+x$, so monotonicity of the rank
gives a valid lower bound. After content j each extra unit of content
adds one to x and n to C. Each first difference of the inner rank lies
in $[0,K]$ by its positive-part sum formula, extended by zero at
nonpositive arguments. Thus the expression cannot decrease on this
tail. The replay requires every evaluated rank argument to be positive.

The additional comparison is used only for $\lambda=\eta=0$.
Then $a_y=0$, hence $q=b$. Independently of the marked estimate,
both $zD\le\delta$ and $n^{-1}\sum_y C_y\le\delta$ hold.
For any fixed rational $0\le r\le1$ this gives
$$
 n^{-1}\sum_y [(1-r)C_y+r zD]\le\delta.
$$
At a proposed order g let
$$
  Y(g)=\min_{(x,C)} [C+n\max(0,g-x)].
$$
For the actual packet and content at most j its contact cap dominates g.
For higher content, using the same packet at content j loses at most one
cap unit for each removed unit of content, each costing n. Thus
$Y(g_y)\le C_y$. Test at each height endpoint and each integer
$0\le g\le d+w$ that
$$
 M b A-D(J-J')+K[(1-r)Y(g)+r zD]
   -n[R(b)-R'(b-g)]>0.
$$
At each fixed g this is affine in the factor height because both scalar
ranges reach their jet caps. For the actual site orders, sum and divide
by n. The mixed term is at most $K\delta$, giving a total marked minor
order strictly above its degree bound $D(J-J')-K\delta$. This forces
a proper section. The choice of r is global. It is essential to check the
entire range of g here, since the discounted coefficient of content no
longer pays for arbitrary first differences of the inner rank.

### Two numerical examples

Take $(w,d,\ell,t_0,j,\lambda)=(6,14,2,15,2,0)$ and the groups
$(1,3),(2,4)$ in multiplicity-degree notation. Use the nested layers,
ordinary weights, intercept 3029 and section profile
$(3000,12588898,4068,1950,510,5100)$. The minimum of the last displayed
surplus divided by $M b$, rounded down, changes from $-18019$ at $r=0$
to $1132350$ at $r=1241203/10^7$. The only change is the fixed mixture.

For $(w,d,\ell,t_0,j,\lambda)=(7,19,1,23,3,1)$ with a degree-five
group of multiplicity three, use
$(11955,82839474,16192,7520,2175,20994)$, $b=13696$ and $\eta=111$.
The upper-height floor of $K/M$ is 247. The earlier choice of that
slope and weight $224082D/10^6$ on each copy gives normalized
minimum $-25273$ at the new A. Taking $\beta=245$ and weight
$223011D/10^6$ gives $1624$. This row uses no degree mixture.

### Other choices and completion

The comparison reuses the quartic mean of the two-mark proof on
additional quartic layers. To justify the extension, each layer is a
product of distinct nonlinear irreducibles. Its degree-four product
has no rational root over the coefficient field, including when it
splits into two quadratics. Thus its polynomial obtained by clearing
evaluation at the mean is nonzero. The same local and global degree
estimates apply to that layer, and every occurrence is paid once.
In each of these tests the layer uses four fifths of its ordinary
quartic credit and one fifth of the mean credit before rounding down.
Grouping, weights and mixtures are fixed for the entire grid.

The old decision tree is still exhaustive. Of its 63,990 records,
2,179 use changed choices, including 171 degree mixtures and 37 changes
of the layer data. Each section price, including the locator exception,
passes $45\,\mathrm{price}<wB$. Consequently every regular assignment
count for an individual factor in C is smaller than the polar cap,
contradicting the definition of C. Hence the retained labels comprise
the entire count. The largest total allowance is at most
$988647 B/10^6<B$, which proves the stated safety bound by the polar
argument.

## Exact checks and scope

From the repository root run both programs using Python 3.12 or later
with assertions enabled.

```sh
python3 -B scripts/probes/probe_mca_polar_window.py
python3 -B scripts/probes/probe_mca_mixed_credit.py
```

The [first program](../../../scripts/probes/probe_mca_polar_window.py)
checks the rank sums and quotient bounds.
The [second](../../../scripts/probes/probe_mca_mixed_credit.py)
accepts an optional pair of indices for a partial replay. It decodes
the earlier decision tree and applies the [changes](../../../scripts/probes/mca_mixed_credit_choices.json)
by zero-based record number. The table stores only choices. The
program recomputes the ranks, contact prices and signed margins. The
denominators for a regular credit mixture are $10^7$. The layer weights
use millionths of D. Margins below are floors after the normalization
of the two-mark proof, using the selected slope for a direct row.

| Index | Triples | Records | Comparisons | Changed | Mixtures | Least margin |
|---:|---:|---:|---:|---:|---:|---:|
|3|49|630|9316|25|1|214|
|4|46|2083|21662|48|6|707|
|5|43|4978|46324|191|24|24|
|6|79|9695|84754|472|30|11|
|7|72|20118|160946|854|96|44|
|8|65|17084|140120|475|13|54|
|9|85|9204|101034|106|1|73|
|10|71|81|4486|8|0|6501|
|11|55|55|2786|0|0|102905|
|12|48|48|2254|0|0|363696|
|13|14|14|580|0|0|624797|
|**Total**|**627**|**63990**|**574262**|**2179**|**171**|**11**|

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaMixedDegreeCredit.lean)
verifies the continuation of a finite envelope, the fixed mixture after
summation and the strict determinant comparison from the local estimates.
The geometry, interpolation-to-witness arguments and end-to-end assembly
remain written. The calculation gives a lower bound on the first failure.
