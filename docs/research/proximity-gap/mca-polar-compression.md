# Compressing the product of factors above their regular limits

At half rate set

    n = 2³⁰,    k = 2²⁹,    D = k−1,    A = 727690000,    γ = A−D,
    B = 154095187621958656428822154526901524485.

For every prime at least the BLS scalar prime, every injective grid
of size n and every positive width, the written bound on bad scalars
is B. Since B is the floor of that prime divided by $2^{128}$, this
proves MCA safety at tolerance $2^{-128}$ through **346,051,824**
errors. The first failure is at least **346,051,825**, a gain of
200,000 over the [previous polar bound](mca-polar-orders.md).
The proof uses the [regular factor calculation](mca-polar-terminal.md).
This is a written argument with exact arithmetic and partial Lean
verification.

## Why use three interpolation spaces?

The cost of forcing a factor to divide an entire space of polynomials
depends on the largest of several ratios of degrees. The cost of a
rank bound depends on a weighted sum of the same degrees. A single
auxiliary space can be good for one comparison and poor for the
other. Here the smaller auxiliary space first limits the factors
that could be over budget. We can then use their actual degrees
to force powers in a larger space. This makes the rank calculation
and the final count of quotient monomials compatible.

## 1. Interpolation

Use [the assignment and variation argument](mca-polar-orders.md#1-interpolation-and-rank)
over $K=\overline{\mathbb F}_p(X)$. If there are more than B bad
scalars, keep one witness per scalar, the full nonjoint support and
A marked agreements on it. Make the simultaneous projection over the
original field. The scalar variable is Z. Write $i,j,\ell$ for the
exponents of the three positive jets, $x=i+j+\ell$, t for total
jet degree, and I for $i+2j+3\ell$. Height is scalar degree plus t.
The shape table gives the order m followed by upper bounds.
Use a separate upper bound h on height, with $H=10673$ on the primary.

| Space | m | t | I | ℓ | j+2ℓ | j+ℓ | 2j+3ℓ | t+2⌈x/2⌉ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Primary |171|231|100|28|56|45|92|291|
| First cut |1000|1356|574|157|315|259|528|1704|
| Rank |3200|4323|1914|554|1110|870|1782|5469|

Centering the value jet only lowers t. At fixed t the last cap F
gives $x\le 2\lfloor(F-t)/2\rfloor$. Use the
[mixed lifts](mca-mixed-graph.md) and the
[pooled degree calculation](mca-pooled-degrees.md). In the gain
formula the replacement count is limited by
$2\lfloor(F-t)/2\rfloor-x$, in addition to $t-x$ and the unused
index. This follows by removing the common power of the centered
value jet at this t. The other caps use their ordinary slacks.

Before counting scalar powers, sum $(1,t,r,t^2,tr)$ over the allowed
jet monomials, where r is the local rank contribution. The results
in table order are

    5501756       752233441         261127640        119170209385         23862574603
    5607590891    4491281880287     1543719613942    4170991647646899     819668124451492
    655172438904  1683276971101912  574446604687530  4992792563723324478  992111726844820931

Multiply the first three moments by $h+1$ and subtract the second,
fourth and fifth respectively to obtain $N,J,R$. The net dimension
is bounded below by $mAN-DJ-nR$. In the first cut the highest
column has signed length $-306955316$. Its true length is zero.
For the dimension lower bound use the signed lengths throughout
and still bound the local image from above by the unrestricted
coefficient space on **all** monomials of the shape. Deleting a
column cannot enlarge that image.

The primary gives population $57973510103$ and positive net
$190034868280793$. Factor a nonzero section and assign strictness
before removing repetitions. Let F now denote the squarefree product
of assigned third-order factors, $s=I(F)$ and $S=\partial_3 F$.
Regular assignments have S nonzero on the witness. For either
auxiliary space use the K-span $V_L$ of sections satisfying the
site conditions with weight strictly below $mA-(L-1)\gamma$.
Write $r_L=\dim_K V_L$. As in the linked variation proof,

    net ≤ γ Σ_{L≥1} r_L,      ord_P V_L ≥ L

on every witness, with fixed scalar. Indeed an order $a<L$ variation
has degree strictly below $mA-(L-1)\gamma-aD\le(m-a)A$.
For $a<m$ it pays order at least $m-a$ at each mark. For $a\ge m$
the degree bound itself forces the coefficient to be zero.
Both conclusions pass to the K-span.

## 2. The clipped count

Use [the common sample and polar argument](mca-polar-orders.md#2-one-set-of-witnesses-for-every-factor-at-a-level)
with the rank space. For a row ending at index w put
$b=(H,231,w)$ and use the ordinary diagonal five-volume

    P(a,d,e) = e³(360d(2a−d)−330ae+85e²)/216,
    V = P(b),          ρ = (a₁,a₂,a₃) = ∇P(b)/(5V).

For the discarded surface counts use the primary embedding
$Z_0=(H,231,102)$, including both index shifts. The first equation
fits $Z_0$. The second and each of the four possible boundary
cuts fit $Y=(h+H,4554,2016)$. The active chain for surface descent
can always be taken from F, including on a boundary associated to
an auxiliary equation, since every witness being counted has a
primary assignment. Thus the two remaining degree slots use $Z_0$.
With $\theta=kn/A$, $C_1=2\theta+1$, $C_2=3\theta^2+C_1$,
let $T_0$ be the ceiling of the largest coordinate ratio of Y to
$Z_0$. The four allowances of the common sample proof cost at most

    E(h) = ceil(100h + 4 C₂ T₀² P(Z₀)).

This uses just two enlarged directions. The primary index 102 is
divisible by six, $7H<k$, $H(h+H)<p$ and $n-A+1\le k$.
At each positive level the sample is chosen after its discards.
E is paid once because the same lower bound on surviving mass is
available at each level.

Use $p_0=a_3+(a_1+a_2)/3$ and let $y=\rho(g)$ act on the actual
maxima of a fixed factor g. Write

    e(y) = y + 2(a₁+a₂)y/(3p₀) + 3(a₁+a₂+a₃),
    β = (35/12+1/(4w))(k+4)³ V/(αB),          T = 4k³ V/(αB),
    m(y) = α(λy−T e(y)⁴),       R₀ = max(92000/H,1356/231,574/w).

For each assigned third-order f with $y<u$ retain up to $M_f=B m(y)$
of its regular assignments, with a fractional last label if needed.
Retain all other assignments to F. The first-moment and polar
factorial-moment estimates require the following comparisons.

| Endpoints | Comparisons |
|---|---|
| $a_1+a_2,u$ | $m(y)\ge y/(45p_0)$ and $m(y)>R_0\alpha T e(y)^4$ |
| $u,v$ | $\lambda^2y-\lambda\ge T e(y)^5/y$ |
| v | $(\lambda^2-\beta)v\ge\lambda$ and $\lambda^2>\beta$ |

The lower endpoint is the actual bound $a_1+a_2$ for a jet-dependent
factor. It can be smaller than $1/1000$. The first two comparisons
extend by concavity, the third by convexity of $e(y)^5/y$ for
positive y. The second comparison is needed only for the first cut.

If the retained mass exceeds $\alpha B+E(h)$, take a sample of
$\alpha B$ at each positive level. The
[fixed and moving intersection estimate](mca-polar-orders.md#4-rank-remaining-after-the-fixed-orders)
now gives, with $z=\rho(h+5,4327,1920)$,

    L < λz,   0 < x ≤ z,   q = max(0,λ−(λz−L)/x) ≤ √β,
    r_L ≤ min(N, floor(V x⁵(1−q²/β)⁴/120)).

The maximum uses the smaller root of $3q^2-8\lambda q+5\beta$.
The replay gives the upper sums below with a 55-bit dyadic
enclosure. A separate bound divides $x/z$ into 4000 intervals,
using the increasing fifth power at the right endpoint and a lower
bound on q from the left endpoint. Both sums times $\gamma$ are
strictly smaller than net on every row.

| s | h | α | λ | u | v | $T_0$ | Upper sum | Upper sum by intervals |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|3–45|321000|.521|3.590|.291|.765|32|7710053736779677469|7715277176199156644|
|46–57|276000|.800|3.700|.286|.760|27|5552248813721571802|5555897283274782906|
|58–75|235000|.885|5.100|.250|.744|24|4980641707017260386|4984179567731674518|
|76–88|214000|.950|5.400|.225|.728|22|4591872641787326569|4594719954507323285|
|89–98|204000|.986|5.750|.210|.715|21|4549955999906814435|4552555837570407594|
|99–100|200000|.998|5.550|.207|.711|20|4457969339039082020|4460305164764960152|

Thus the retained mass is at most $\alpha B+E(h)$. The
[lower-order product bound](mca-clipped-rank.md#5-inverting-the-rank-sum)
with $r=102-s$ gives the additional charge

    P₄ = 3r²(H(462−r)−231²) + 7r⁴/8,
    L₀(s) = ceil(1000H + (4k³+2C₂)P₄ + 6C₂ H·231r + 2C₁ H·231).

If F is empty, $L_0(0)<B$ suffices.


## 3. Forcing powers of one product

Let C be the product of precisely those small f whose original
regular loads exceed $M_f$. It is the same product in every test.
Suppose it is nonempty. If a level has a member not divisible by
$f^L$, divide by its highest power of f. The quotient still vanishes
on all regular assignments to f, since there the order of f in the
fixed-scalar jet variables is one. The quotient and f meet properly.
Use [the individual graph estimate](mca-polar-orders.md#5-simultaneous-divisibility)
on this open set. The original strict assignment supplies the
short tests, so no additional boundary allowance is needed.

At first-cut height $h\le92000$, the last slot in that estimate
is bounded by $R_0 b$. The resulting price is at most
$R_0\alpha B T e(y)^4<M_f$, a contradiction. It follows that
every member is divisible by $C^L$, by coprimality. At subsequent
rank-space heights use the sharper estimate for an individual f
of height a, degree d and index w,

    E_f = (max(a,w+3), max(d,w+3), w+3),
    price ≤ 4 k³ [E_f,E_f,E_f,E_f,(h,4323,1914)].

At each step evaluate the price at the prior height bound. Compare
to the smaller of the two limits $M_f$ at the ends of the interval
$d\le a\le a_{\rm old}$ intersected with $y\le u$, by concavity.
These comparisons are alternatives for a missed power, so their
costs are never added. Crucially they use the original $M_f$,
before distributing the remaining budget.

Here are the tests after forcing divisibility. Given lower bounds
$(a_0,d_0,w_0)$ for the three maxima of C, a positive level requires
$La_0\le h$, $Ld_0\le V_0$, $Lw_0\le W_0$, and L at most the
last exponent cap. Here $V_0,W_0$ are the jet degree and index caps
of the space being tested. Multiplication by $C^L$ is injective.
After dividing, the disjoint leading boxes of its quotient fit

    a = h+5−La₀,     d = min(a,V₀+4−Ld₀),     e = min(3d,W₀+6−Lw₀).

Hence $r_L\le\min(N,\lfloor P(\max(a,e),\max(d,e),e)/120\rfloor)$.
For each excluded corner this upper sum times $\gamma$ is strictly
smaller than net. An index exclusion at w uses $a_0=d_0=\lceil w/3\rceil$.
A degree exclusion uses the first excluded degree for both $a_0,d_0$.
A stand-alone height exclusion uses $d_0=1,w_0=3$.

1. The first cut at 92,000 gives index at most 15 and degree limits
   $(57,55,52,49,46,43,40,37,33,29,23,16,8)$ starting at index three.
   At 24,000 it gives height at most 1,949.
2. These bounds force rank-space powers at height 68,000. The maximum
   ratio of price to $M_f$, rounded up in millionths, is 683,980.
   The height bound decreases to 1,442.
3. Using this height bound forces powers at 800,000 with ratio at
   most 962,085 millionths. This gives index at most 12 and degree
   limits $(44,41,39,36,33,30,26,22,16,9)$.
4. The new degree limits force powers at 1,500,000 with ratio at
   most 888,864 millionths. Use the refined counts below at that
   height and at 68,000.

The bounds decrease with index. Thus a bound on the product at
its index also gives a valid bound for every individual factor at
its own index, as used in the next step.

### Counting the remaining columns exactly

In the rank space bound $r_L$ by the number of monomials in the
quotient with the following caps, in the indicated order.

| Grade | Upper bound |
|---|---|
| height | $h-La_0$ |
| t | $\min(h-La_0,4323-Ld_0,\lfloor(3200A-(L-1)\gamma-1)/D\rfloor-Ld_0)$ |
| I | $1914-Lw_0$ |
| $\ell$ | $554-L$ |
| $j+2\ell$ | $1110-2L$ |
| $j+\ell$ | $870-L$ |
| $2j+3\ell$ | $1782-3L$ |
| $t+x$ | $5469-L\max(d_0,2\lceil w_0/3\rceil)$ |

The weight cutoff bounds the supporting t before taking the K-span,
so the same monomial bound holds in that span. A positive last
exponent forces the four middle deductions. The last line uses
a **linear** grade beneath the rounded cap. On a top-index term,
$x\ge\lceil w_0/3\rceil$ and $t\ge x$. Subtraction of the rounded
grade itself would require a separate argument.

At fixed x and $\ell$, j runs from zero to the least of
$x-\ell$, the residual pair cap minus $\ell$, the index cap minus
$x+2\ell$, the double cap minus $2\ell$ and half the remaining
high cap after $3\ell$, rounded down. Alternatively fix $\ell,j$
and sum over x. For each x sum the allowed scalar lengths over t.
The two counts agree at every tested level. At index w test one
above the listed height with $d_0=\lceil w/3\rceil$ at 68,000 and
one above the degree as both lower bounds at 1,500,000. All twenty
comparisons have positive surplus, the least being
$10848420877929791655531$.

| w |3|4|5|6|7|8|9|10|11|12|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum d |37|36|34|32|30|27|24|19|13|5|
| Maximum height |1393|1357|1327|1295|1254|1218|1180|1131|1088|1042|

## 4. Distributing the remaining budget

For the actual s put $U_s=B-L_0(s)-E(h)-\lceil\alpha B\rceil$.
The six rows leave $U_s>0$. If there is no clipping, this finishes
the proof. Otherwise C has total index at most $\min(s,12)$.
For every possible f in C of index w, the replay gives

    M_f + w U_s / min(s,12) > w B / 31.

This is checked at both endpoints of the feasible height interval
as above, for 22,649 combinations of row, s, w and d. The least
left side divided by $wB$ exceeds $0.03230143954948$. The limiting
row ends at 45 with $s=w=12$ and $d=4$. At this corner the raw
limit alone is below $wB/35$. The allocation of spare budget is
essential.

The [regular factor bound](mca-polar-terminal.md) gives fewer
than $wB/31$ regular strict labels for each such f. The mass removed
from f is therefore at most $w U_s/\min(s,12)$. Summing this
inequality restores at most $U_s$ in all. Including the lower orders
gives at most B labels, contradicting a violation.

## 5. Verification boundary

Run the [compression replay](../../../scripts/probes/probe_mca_polar_compression.py)
with Python 3.12, assertions enabled and the flags `--audit --slow`.
It checks the three moment tables twice, the analytic rank bound
and interval comparison, all ordinary and linear exclusions, and
the final distribution of the unused budget. The
[Lean counting implication](../../../ArkLib/Research/ProximityGap/Frontier/McaPolarSlack.lean)
works with finite assignments, including an empty exceptional set.
The polar geometry, actual interpolation ranks, divisibility for
the production systems and regular load estimates remain written
inputs. Neither the numeric replay nor the counting implication
alone establishes the production theorem in Lean.
