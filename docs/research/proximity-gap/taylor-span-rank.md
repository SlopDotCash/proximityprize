# Taylor reconstruction on the message span

At the BLS scalar budget, an over-budget list satisfying one nonzero
order-at-most-four equation of total jet degree at most seven needs
**combined affine dimension at least 39,979**. This strengthens the
[shared-label argument](shared-locator-rank.md#spending-dimension-on-a-common-equation)
by recovering all coefficients from a short initial segment of the
Taylor expansion. The same method gives restricted safety bounds,
including **352,782,688 errors at half rate inside any affine flat
of dimension at most 213,052**. These are written results. Neither
a low-degree equation nor a small affine span is automatic at the
unrestricted failure threshold.

## Hypotheses and bounds

Take $M$ distinct messages $f\in F[Z]_{<k}$ on an injective grid
of size $n$ over $F$. Mark any $A$ agreements per message with
one received word, $5\le k\le A\le n$. Let $r$ be the affine
dimension of the messages and $s$ that of the monic polynomials
whose roots are the unmarked sites of each message. Assume
$$
 G(X,f(X),f^{[1]}(X),\ldots,f^{[4]}(X))=0,\qquad
 0\ne G\in K[Y_0,\ldots,Y_4],\quad K=F(X),\quad \deg_Y G\le d .
$$
Use Hasse derivatives, $d\ge2$ and characteristic zero or
$p>\max(k,d)$. Coefficients in $K$ have unrestricted height.
For positive finite interleaving width, pack the rows by successive
powers of an indeterminate, extending $F$ accordingly. Hits and
distinctness survive, $s$ is unchanged and $r$ can only decrease.
The equation must hold on these packed messages.

Write
$$
 R=\max(5,r),\quad E=d-1,\quad T=1+2E(R-\sigma),\quad
 C=\left\lceil\frac{n-k+1}{A-k+1}\right\rceil .
$$
We give the uniform allowance $\sigma=0$ and a sharper one
$\sigma=2$ from tracking the last Taylor index. For $u=sT$ we have
$$
 M\le d\binom{u+4}{4}+d(1+E^2)\binom{u+4}{3}.                 \tag{1}
$$
Independently of $s$, direct incidence gives
$$
 M\le d(TC)^4+d(1+E^2)\sum_{i=0}^3(TC)^i.                    \tag{2}
$$

## Short reconstruction

Enlarge the message flat to $f_*+\sum_{\nu=1}^R a_\nu b_\nu$
of dimension $R\le k$. Choose a basis of distinct polynomial degrees
by elimination. The matrix $(b_\nu^{[i]}(X))_{0\le i<R,\nu}$ is
invertible over $K$. The coefficient of its determinant in degree
$\sum_\nu\deg b_\nu-\binom R2$ is the product of leading coefficients
times the Vandermonde in the degrees divided by $\prod_{i<R}i!$.
Thus the first $R$ Taylor coefficients $c_i$ at $X$ determine the
$a_\nu$ and every message coefficient by affine linear formulas.

Factor over $K$ and discard repetitions. For an irreducible factor
$H$ of degree $e$ with last slot $z=Y_j$, $1\le j\le4$, work first
where $S=H_z\ne0$. Put
$$
 \mathcal P=\partial_X+\sum_{i<j}(i+1)Y_{i+1}\partial_{Y_i},
 \qquad \mathcal V=S\mathcal P-(\mathcal P H)\partial_z,
 \qquad \mathcal D=\mathcal V/S.
$$
Here $\mathcal V H=0$ and $\mathcal V$ increases jet degree by at
most $E$. At any listed solution on this chart, differentiating
$H=0$ shows that evaluation intertwines $\mathcal D$ with ordinary
differentiation in $X$. Set $c_i=Y_i$ through $j$ and continue by
$(i+1)c_{i+1}=\mathcal D c_i$. With $c_{j+h}=N_h/S^{2h}$ we have
$$
 N_0=z,\qquad (j+h+1)N_{h+1}=S\mathcal V N_h-2hN_h\mathcal V S .
$$
Hence $\deg N_h\le1+2hE$, also bounding all earlier numerators
after clearing to this same denominator. Reconstruction needs
$h\le R-1-j\le R-2$. Even the extra term $c_R$ used below at
order four needs only $h=R-4$. This proves both allowances for $T$.

## Counting all solution types

The [label tests](shared-locator-rank.md#two-ways-to-recover-a-label)
on every sublist give a full-rank evaluation matrix of polynomials
of degree at most $s$ in the message coefficients. Indeed, to
isolate one message, cut the locator span by evaluation at a site
missed by this message and marked by a remaining competitor.
Such a site exists since $A\ge k$. Each cut keeps the chosen locator
and drops dimension, so at most $s$ suffice. The product of the
message residuals at these sites isolates the label. Clearing the
common Taylor denominator to power $s$ scales rows by nonzero
scalars. Thus the population is bounded by the dimension of
degree-$\le u$ polynomials on the initial jets. On $H=0$ this
is at most $e\binom{u+j}{j}$ by subtracting multiples of $H$.

For incidence instead, consider an integral variety on the open
chart of dimension $b$ and degree $\delta$ (degree of its closure).
Its listed population is at most $\delta(TC)^b$. Dimension zero
follows by degree, since reconstruction makes the initial jets
distinct. In positive dimension at most $a\le k-1$ sites agree
identically, since $k$ fixed values determine the reconstructed
polynomial and its first $j+1$ jets recover the coordinates on
the entire chart. All other agreements cut properly after clearing
denominators, at cost at most $T$ by Bézout. Sum over these $n-a$
cuts and divide by at least $A-a$ incidences per target. The ratio
is at most $C$, proving the claim by induction.

For singular solutions group by the first nonzero positive
$z$-derivative of $H$ at the jet. For index $t\ge2$ reconstruct
using $\partial_z^{t-1}H$ in place of $H$, with invertible
separant $\partial_z^t H$. The derivation calculation only needs
the predecessor to vanish at the listed jets. On the whole open
chart the reconstruction still recovers the initial coordinates.
The targets lie on $H=H_z=0$. These equations are coprime by
irreducibility and $p>d$ in positive characteristic. The intersection
has dimension at most $j-1$ and degree at most $e(e-1)$, with a
constant nonzero derivative giving an empty intersection. Its filtered
dimension is at most $e(e-1)\binom{u+j-1}{j-1}$. Indeed the two
spaces of multiples through degree $u$ intersect in multiples of
the product, giving two successive binomial differences, with
negative degree spaces zero. There are at most $e-1$ such groups.

If every positive derivative vanishes, the leading coefficient in
$z$ vanishes by the factorial bound. Recurse on this nonzero equation
of lower order and degree at most $e-1$. The sum of factor degrees
entering any order is at most $d$, since each descending branch
passes at most its incoming degree to lower orders. Order zero
costs at most $d$ roots in $K$, as $f(X)$ identifies $f$.
Thus at each dimension below four the regular and singular terms
together have multiplier at most $d(1+E^2)$. Summing and using
$\sum_{i=0}^3\binom{u+i}{i}=\binom{u+4}{3}$ proves (1) and (2).

## A differential cut at the end of the span

On regular fourth-order factors put $\tau=T$. If $\deg_{Y_4}G\le1$,
use $\tau=1+E(R-\sigma)$ there. Indeed $S$ then omits $Y_4$,
so $\mathcal D S=\mathcal P S$ is polynomial of degree at most $E$.
Using denominator $S^h$ instead, the recurrence becomes
$(5+h)N_{h+1}=\mathcal V N_h-hN_h\mathcal D S$,
giving degree at most $1+hE$.

Write $P(Z)=f_*(Z)+\sum_\nu a_\nu b_\nu(Z)$ for the reconstructed
polynomial. Every target satisfies
$$
                  c_R-P^{[R]}(X)=0.                          \tag{3}
$$
Let $L=\tau+E(C^3+C^2+C)$. In positive characteristic assume also
$p>\max(dL^4,C^4)$. Then
$$
 M\le d\max\{L^4,\tau^3C^4\}
       +d(1+E^2)\sum_{i=0}^3(TC)^i.                           \tag{4}
$$

We detail how [differential cuts](differential-cuts.md) apply in
ordinary degree. Start on the regular fourth-order hypersurface.
Cut by the cleared numerator of (3), of degree at most $\tau$,
if it is generically nonzero. Otherwise the hypersurface is already
invariant under $\mathcal V$ and satisfies (3).

On any invariant integral component satisfying (3), $\mathcal D$
acts on the function field. Differentiate $P^{[i]}(X)=c_i$ for
$0\le i<R$ with $Z$ held fixed in the coefficients of $P$.
The next Taylor terms cancel, including the last by (3), leaving
$\sum_\nu(\mathcal D a_\nu)b_\nu^{[i]}(X)=0$.
The same invertible matrix shows that $\mathcal D$ kills every
$a_\nu$, hence all $k$ coefficients of $P$.

For such a component of dimension $b>0$ and degree $\delta$,
the projective coefficient image $W$ has dimension $b$ by recovery
of the initial jets. Pulling back forms of degree $\ell$ and clearing
denominators injects them modulo the image ideal into degree
$\le\tau\ell$ on the component. Thus $\deg W\le\delta\tau^b<p$,
using the cycle bound below. In fact
$\deg W\le\delta\tau^{b-1}$ by the
[invariant slice](differential-cuts.md#invariant-components).
In coordinates $[u:x_0:\cdots:x_{k-1}]$ coefficient differentiation
fixing the variables preserves the image ideal and its sum with $(u)$.
Each top prime at infinity is stable since its generic length is
at most $\deg W<p$. None contains $\sum_i x_i X^i$, since repeated
differentiation would put every coordinate in the prime. Hence
the generic slice $\sum_i x_i X^i=\lambda u$ retains the full degree
on the affine chart. The evaluated function is transcendental over
$K$, since a polynomial relation would force its homogeneous numerator
to vanish at infinity. The affine slice is therefore integral by
localization and the pullback stays injective. On the source this
slice is $Y_0=\lambda$, costing only degree one. Comparing Hilbert
growth in dimension $b-1$ proves the improvement. Linear incidence
in coefficient space now costs $\delta\tau^{b-1}C^b$, bounded by
$\delta L^b$ for $1\le b\le3$ since $L\ge C^3$. At dimension four
this gives the other term in the maximum.

After the first proper cut, in dimensions $b=3,2,1$ keep generic
lengths $m$ in the cycle. Count and remove components with
$m\ge C^b$ by direct incidence, costing at most
$\delta(\tau C)^b\le m\delta L^b$. Remove invariant components
by the preceding estimate, including all targets on intersections.
On each remaining component some derivative $\mathcal V^i g$ of a
preceding equation, $1\le i\le m<C^b$, cuts properly. Indeed for
a local element $y$ with $\mathcal V y$ outside the prime,
$y^m$ belongs to the defining ideal in the ambient local ring,
while $\mathcal V^m(y^m)$ reduces to $m!(\mathcal V y)^m\ne0$
modulo that prime. Here $y$ can be any member of the prime with
this property. This is the [generic length argument](differential-cuts.md#derivatives-at-a-generic-point).
All derivatives vanish at the targets by evaluation. A single
$K$-linear combination avoids the finitely many remaining minimal
primes since $K$ is infinite.

Successive degrees increase by at most $EC^b$ at each step from
an initial maximum $\tau\ge d$. Each cut therefore costs at most
$L$ times the current cycle degree, with lengths preserved as in
[the proper section argument](differential-cuts.md#cutting-the-other-components).
The surviving open scheme is a complete intersection, so avoidance
of minimal primes gives a nonzerodivisor. At each new generic point
the length of the section equals the sum of the reduced section
lengths weighted by the old generic lengths, by additivity of
cokernel length minus kernel length on a prime filtration.
Consequently the remaining degree at dimension $b$ is at most
$dL^{4-b}$, justifying the characteristic check. Dimension zero
costs the cycle degree. Induction with allowance $L^b$ per unit
of remaining degree proves (4), keeping (2) for all lower and
singular terms.

## Exact thresholds

Use $B=\lfloor P_{\rm BLS}/2^{128}\rfloor
=154095187621958656428822154526901524485$.
For each $d$ maximize $sT$ over all integer splits of $r+s$.
The last two columns give necessary lower bounds on $r+s$ for
$M>B$ by (1).

| $d$ | Largest safe $u$ | $\sigma=0$ | $\sigma=2$ |
|---:|---:|---:|---:|
| 6 | 4,982,671,598 | 44,644 | 44,646 |
| 7 | 4,794,303,969 | 39,977 | 39,979 |
| 10 | 4,385,307,695 | 31,218 | 31,220 |
| 30 | 3,332,112,499 | 15,160 | 15,162 |
| 100 | 2,466,029,983 | 7,059 | 7,061 |
| 1,000 | 1,385,759,154 | 1,666 | 1,668 |

For example, $d=7,r=66,s=65$ gives $M\le2065201330490670323$
even at $\sigma=0$.

For $n=2^{30}$, $k=n/q$ and $p\ge P_{\rm BLS}$, one can obtain
the common equation by interpolation. Use the supports and enlarged
single-site rank $\rho$ of [triangular contact](triangular-contact.md#formula).
Write $Z_0$ for the number of jet monomials and $P_0,U$ for the
sums of their total degrees $t$ and derivative weights $w$.
Impose $t\le v$, $w\le W$, last exponent at most $c$ and optionally
$\alpha t+\beta x\le K_0$, with $x$ the sum of positive-slot exponents.
Set
$$
 A=1+\left\lfloor\frac{(k-1)P_0-U+n\rho}{mZ_0}\right\rfloor .
$$
Give each monomial coefficient degree strictly below
$mA-(k-1)t+w$. Replacing negative widths by zero can only increase
the source dimension, which exceeds $n\rho$. Translation by a site
value preserves the support on enlargement to all coefficient
degrees. At a hit, factoring the shifted polynomial by the local
parameter gives exactly the triangular contact substitution by the
Hasse product rule. Thus a nonzero kernel element has specialized
degree below $mA$ and vanishes to order at least $m$ at each hit.
It gives the required equation with $d=v$. No condition on the
multiplicity of a factor enters this use of (4).

| $q$ | $(m,W,v,c)$ | $(\alpha,\beta,K_0)$ | $A$ | Safe errors | Max $r$, $\sigma=0$ | Max $r$, $\sigma=2$ |
|---:|---|---|---:|---:|---:|---:|
| 2 | (167,123,224,31) | (3,2,787) | 723196074 | 350545750 | 2041203 | 2041205 |
| 4 | (185,181,326,33) | (1,4,895) | 474140833 | 599600991 | 1273010 | 1273012 |
| 8 | (216,259,497,41) | — | 310664934 | 763076890 | 739057 | 739059 |
| 16 | (286,410,867,60) | — | 204296780 | 869445044 | 329454 | 329456 |
| 2 | (1000,735,1340,183) | (3,2,4715) | 720959136 | 352782688 | 213050 | 213052 |
| 4 | (1000,979,1760,180) | (1,4,4840) | 471945685 | 601796139 | 142225 | 142227 |
| 8 | (1000,1201,2300,190) | — | 309101550 | 764640274 | 77183 | 77185 |
| 16 | (1000,1434,3030,211) | — | 203458084 | 870283740 | 35952 | 35954 |

Each row bounds the population inside **each individual flat** by
$B$. The first row has $(Z_0,P_0,U,\rho)=(80536138,10904678273,
7748065732,3606310476)$ and surplus $3142710209$ before dropping
negative widths. Its endpoint charge is
$154095119841527695119292402516698787584$.

Alternatively allow $R=k$ and **assume** a common equation of the
given degree. Formula (4) at $\sigma=0$ gives these guarantees.

| $q$ | $d$ | Fourth exponent | $C$ | $A$ | Safe errors |
|---:|---:|---|---:|---:|---:|
| 2 | 3 | unrestricted | 267 | 538881664 | 534860160 |
| 4 | 5 | unrestricted | 232 | 271906604 | 801835220 |
| 8 | 8 | unrestricted | 220 | 138488292 | 935253532 |
| 16 | 11 | unrestricted | 253 | 71087650 | 1002654174 |
| 2 | 5 | at most one | 184 | 539788688 | 533953136 |
| 4 | 8 | at most one | 133 | 274490391 | 799251433 |
| 8 | 12 | at most one | 135 | 141177165 | 932564659 |
| 16 | 13 | at most one | 252 | 71103439 | 1002638385 |

## A lower bound on the equation degree

In the [quarter-rate cubic quotient](new-quotient.md#one-received-word)
take $h=2^{21}$ and mark the 132 full fibres and $h-1$ reserved
zeros, so $A=278921215$ and $C=77$. Messages $H(X)Q_T(X^h)$
have $r\le128$ since $\deg Q_T\le127$. Complementary locators are
$(X-a)\prod_{z\notin T,\ z\ne1}(X^h-z)$ with $a$ the omitted
reserved site and 379 factors in the product. Monicity gives
$s\le379$. The [even phase count](new-quotient.md#only-even-phases-occur)
guarantees a class of at least
$3047131797459432747803453519636702746457870$ members. For a
single equation holding on the indicated population the following
are necessary lower bounds on total jet degree.

| Population | (1), $\sigma=0$ | (2), $\sigma=0$ | (1), $\sigma=2$ | (2), $\sigma=2$ |
|---|---:|---:|---:|---:|
| Any $B+1$ members | 7936 | 14273 | 8026 | 14422 |
| Entire guaranteed class | 48715 | 82761 | 49168 | 83480 |

Run the [exact checker](../../../scripts/probes/taylor_span_rank.py)
from the repository root with

    python3 -B scripts/probes/taylor_span_rank.py

It recomputes the supports, checks the characteristic inequalities
and tests adjacent integer boundaries. Failure of a numerical
sufficient condition gives no counterexample to safety.
