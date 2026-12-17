# Moving the primary equation at half rate

For $n=2^{30}$, $k=2^{29}$, any prime $p$ at least the BLS12-381
scalar prime, every injective grid and every positive finite width,
the following written proof gives MCA safety at tolerance $2^{-128}$
through **344,569,193 errors**. The first failure is at least
**344,569,194**. The gain over [two derivative products](mca-derivative-products.md)
is 20,308 errors.

## Why use the whole space?

Every interpolant vanishes at the chosen bad witnesses. Taking just
one interpolant hides how many independent choices there are. Test
the coefficient columns at points outside the grid. If the tests
have small rank we can impose enough common roots to lower the
degree by a full agreement margin. The first variations then vanish
as well. Otherwise many independent polynomials survive over the
rational function field. They give a rational map. Its moving
divisors account for a positive fraction of an intersection that the
previous argument charged in full to the witnesses.

The key point is that both alternatives save degree on the same
difficult factors. A further ingredient is needed to use the saving.
The count on a threefold must make sense even when it is the image
of a component of a graph. Section 2 gives that version of the
derivative calculation. The novelty claimed here is relative to the
preceding interpolation arguments in this repository.

## 1. Shortening or large rank

Put $D=k-1$, $A=729172631$, $\gamma=A-D=192301720$. Use the original
scalar projection, one witness per bad label, marked A agreements
and full nonjoint supports of [third-order interpolation](mca-third-quotient.md)
§§1–2. Keep the field of constants infinite by extending it to
$\overline{\mathbb F}_p$ after projection. Write K for its rational
function field in X. All original witnesses remain defined over
the original field. The persistence argument recovers an affine
family by interpolation on k original sites.

Use exactly [the derivative product profile](mca-derivative-products.md)
§1 with height $H=4400$. In the five variables $(Z,U_0,U_1,U_2,U_3)$
write the exponents as $(c,s,i,j,\ell)$, $x=i+j+\ell$, $t=s+x$,
$I=i+2j+3\ell$. The six linear grades and their cap vector are

    c+t, t, I, t+x, j+2ℓ, 2j+3ℓ,
    P = (4400,146,62,184,34,57).

Keep also $\ell\le17$, $j+\ell\le28$ and $t+2\lceil x/2\rceil\le184$
during interpolation. The weight $\Delta$ counts X with weight one,
jets with weight D and Z with weight zero. Let V be the constant
vector space with $\Delta<108A$ and order at least 108 in every
backward chart. Its column count, jet moment and local rank bound are

    (N,J,R) = (3815109597,327826102314,115891868908).

In particular $\dim V\ge108AN-DJ-nR=4093352025492110$.
Every member vanishes on every witness by contact and degree.

Choose $\gamma$ distinct field points outside the grid. At each
point evaluate the polynomial in X in each of the N columns. Set
$r_0=21286092$, so $\gamma(r_0-1)<\dim V$. There are two cases.

* If every evaluation has rank below $r_0$, their joint kernel
  contains a nonzero member. Divide all columns by the product of
  the $\gamma$ distinct linear factors. This gives a nonzero Q with
  $\Delta(Q)<108A-\gamma$ and unchanged local orders at the grid.
  [Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaColumnShortening.lean)
  proves the common divisibility statement for arbitrary columns.
* A rank of at least $r_0$ at any point gives K-rank at least $r_0$
  for the span of V. Indeed a nonzero minor after specialization
  was already nonzero over K. In this case take Q to be a general
  **constant** linear combination as specified in §4.

In the first case all four jet partials of Q vanish on each witness.
Otherwise choose the highest surviving coefficient of its linear
variation. At a hit y put $T=X-y$ and vary the witness by $T$ times
a generic cubic. The linear term has order at least 108. In the
independent jet coordinates of the cubic its highest coefficient
is T times the chosen coefficient, up to a unit. Thus the latter
has order at least 107 on A sites but degree below
$108A-\gamma-D=107A$. This uses triangularity as in
[higher variations](mca-higher-variation.md) §1.

Factor Q over K using primitive representatives. Additivity of
the chart orders and $\Delta$ gives each witness a strict factor
as before. Content in X cannot be strict. If an assigned factor f
has index $e\ge60$, it occurs once and the remaining factors have
total index at most two. We handle these cases in §§2–5. If no such
factor is assigned, use §6. Unassigned factors can be discarded
from the degree allocations there.

## 2. A count on an arbitrary threefold

Use P also for its rational ample divisor on the projective toric
variety Y of the six-cap polytope. Work in its affine five-space
chart. We use the closed chamber and the linear maps for its vertices
from [the product calculation](mca-derivative-products.md) §3.
P is interior, with a simple polytope. One can check simplicity
directly by intersecting each five of the eleven bounding hyperplanes,
keeping only solutions of full rank satisfying all inequalities.
There are 38 feasible vertices, each on five hyperplanes. In
particular the ray coefficients determine rational Cartier classes.
For a vector in the closed chamber the associated class is nef and
addition of these vectors gives Minkowski addition. Put

    u = (1,1,3,2,2,3),    ρ = (1,1,4,3,3,5),
    G = P+ρ−u,    E = G−u,    L = E−u,    G₀ = P−u,
    W = E³ + G₀ (E² + (E−ρ)(E+G/2)/2 + (E−ρ)(L−ρ)/6).

All summands of W are positive multiples of products of nef classes.

Let C be any integral affine threefold in the selected f and denote
its closure in Y by the same letter. On the regular open the cost
of C is at most

    (k+4)³ W·[C].                                                   (1)

As in [the mixed graph argument](mca-mixed-graph.md) §2 take the
active equation along the chain of f. Scalar ends are counted
separately. Exclude the vanishing of the active separant and of
the chosen generically nonzero jet partial of least order in the
variation of f. The cost of both boundaries is also separate.
Over the open, use the three graph cuts and the terminal body of
[the derivative product argument](mca-derivative-products.md) §2
with base cap P, including the dummy coordinates at lower order.
Their supports fit by the same recurrence, with $7H<k$.
Rank at fixed scalar and persistence on curves are imposed by
the ambient equations on the strict factor. They require no
smoothness or invariance assumption on C. Keep the derivations
over K and use extensions for computing degrees.

Here is why the polarized cubic acts on C. Take the closure of
$C\times\mathbb A^3$ in the toric variety of the sum of the three
graph bodies and the terminal body. Assign positive rational
coefficients $g,s_1,s_2,t'$ to these four bodies. Their weighted sum
is ample there. At projection $(q_1,q_2,r)$ its residual base cap is

    b = gG + s₁E + s₂L + t'E − q₁E − q₂L − rρ.

The residual caps at every vertex lie in the closed chamber, so the
fibre of the sum is the base body at b. In the projection interior
b lies in the open chamber, by taking a strict convex combination
with the residual cap at the origin.

At sufficiently large divisible scale m, ambient sections restrict
surjectively to the six-dimensional closure by Serre vanishing.
Their image on the dense affine chart splits as a direct sum by the
three free exponents. For each lattice point of the scaled projection
we obtain the dimension of the restrictions to C of the base monomials
at cap $mb$, taking b at the point divided by m. For a fixed rational
interior b this dimension divided by $m^3$ tends to $b^3[C]/6$ along
divisible scales, by the same restriction argument on Y. For moving
caps converging to an interior b, sandwich them between arbitrarily
close rational interior caps strictly smaller and larger in every
coordinate. Round the two scales down and up to divisible multiples.
Monotonicity gives the same limit. An enclosing ample cap bounds the
dimensions uniformly by $O(m^3)$. Bounded convergence on lattice
cells, ignoring the boundary of measure zero, therefore identifies
the leading coefficient after division by $m^6$ with the integral
of $b^3[C]/6$ over the projection.

Polarize once in each graph coefficient and three times in $t'$.
This is precisely the cubic integral in §3 of the product calculation,
where taking the first two base directions left a cubic divided by
six. Here the functional on cubics is intersection with C. It gives
$W[C]$, proving (1) after scaling the terminal cuts. This proves the
needed formula directly on each threefold. Proper cuts allow dropping
extraneous components because the unused classes are nef.

The normalized base intersections used below are

    P⁵ = 1545759859041/4,    P²W = 33403745349781/32,
    v P W = 23065954956857/48,    v = (4400,146,2,148,1,2).

For the direction v outside the chamber take its entries as upper
ray coefficients, zero on lower rays. A polynomial with these caps
has effective section divisor in that class. Intersection against
the four nef factors is given by the first variation of volume on
the fan of P, as in §3 of the product proof. We use this class only
in the first slot.

## 3. Small rank and the singular intersection

Write $Q=fg$ over K. Since f occurs just once and has positive
last-jet degree below p, $S=\partial_{U_3}f$ gives a proper section
$gS$ on f. It fits P by additivity. Every selected witness on f
either lies on g or has all jet partials of f zero, by §1. Count the
intersection with g in full. On a component of $f=S=0$ outside g
where a jet partial of f is generically nonzero, the selected points
are on its further proper cut, a surface treated in §5.

Consider a remaining component C with all jet partials zero. If Z
is algebraic over K on C, at most one scalar occurs among its
K-points, since the minimal polynomial must then be linear.
Otherwise extend Z to a transcendence basis with two jet
coordinates. The finite field extension given by this projection
has degree at most $4400^2<p$ by affine Bézout on the two remaining
coordinates. Here C gives an isolated point of the localized
intersection, and the bound includes residue degree. The extension
is separable. In particular $dZ$ is nonzero in the differentials
of the function field of C over K. Differentiating f now also gives
$f_Z=0$ there.

Localize at the generic point of C. The ambient local ring is a
regular local ring of dimension two. Over the independent coordinates
the remaining point is separable, so its conormal map to the two
coordinate differentials is injective. The vanishing gradient thus
places f in the square of the maximal ideal. The images of f and S
cannot span its cotangent space, and the intersection length is at
least two. We can charge half the cycle of $f=S=0$ on these components.

The total threefold charge is bounded by f intersected with g plus
half of f intersected with S. Equivalently take half the intersection
with $gS$ and half that with g. The index of g is at most two, so it
fits v of §2. Cut by g first, then f, using the full P for f. A
constant g gives an empty affine cut. By (1) the cost is at most

    (k+4)³ (P²W + v P W)/2.

Use the undiminished intersection with $gS$ for all separate
boundary and surface estimates.

## 4. Large rank and the common zero locus

Put $r=\dim_K\langle V\rangle_K\ge r_0$. No factor of index at
least 60 divides this entire system. Otherwise the quotients span
at most $4\cdot147\cdot4401$ columns, since the only positive-index
parts of the monomials of index at most two are $1,U_1,U_1^2,U_2$.
This is smaller than $r_0$.

Use the normalized graph of the rational map given by a K-basis of
the system on Y. Denote its projection by $\pi$, keep P for its
pullback, and write M for the pullback of the target hyperplane.
Then M is generated and nef and $F=P-M$ has an effective rational
divisor representative. To see this, take the divisor of each
pulled-back section of P and subtract its moving coordinate divisor.
The resulting divisor is independent of the coordinate by the
ratios on the graph. At each prime divisor choose a coordinate
whose moving section is a unit there. This gives effectiveness,
using a common Cartier multiple for P. Over affine five-space the
local equations for F are ordinary regular functions and its support
is exactly the inverse image of the common zero locus.

Choose Q from §1 so its moving divisor contains no component of F.
Each excluded condition is a proper linear condition. The infinite
constant field gives a Zariski dense set of tuples even for linear
conditions over K. At the generic point of f the system has no base
point. Thus the moving divisor contains the strict transform of f,
which maps onto f by properness.

Take a second member $Q'$ of V not divisible by f. Each affine
threefold of $f=Q'=0$ contained in the common zero locus has its
generic point lifted to the strict transform of f, hence into the
proper intersection of the moving divisor with F. Some component
of this intersection therefore dominates that threefold, and
dimension forces the map to be generically finite. The multiplicity
above the affine chart is at least one. Distinct such threefolds
require distinct components. On each of the other threefolds use a
third member of V nonzero there to cut to a surface containing all
its selected points. This also covers contracted images of smaller
dimension. By proper pushforward, nefness and (1), the open
threefold charge is at most $(k+4)^3 M F W$.

### How much of the intersection can be moving?

Put $\delta=1/10$. The five-dimensional unit cube has grade maxima
$(5,4,6,7,3,5)$, so it lies inside $\delta P$. Row reduction over K
in any monomial order supplies r sections with distinct leading
exponent vectors $a_i$. For large divisible m take each mth power
times every monomial in the box $\{0,\ldots,m-1\}^5$. These are
sections of $m(M+\delta P)$. In checking independence the same
rational trivialization factor cancels from each. Their leading
exponents lie in the disjoint boxes $ma_i+\{0,\ldots,m-1\}^5$.
The divisor $M+\delta P$ is ample by the finite map of the normalized
graph to its image in the product. Taking the top Hilbert coefficient
gives

    (M+δP)⁵ ≥ 120 r.                                                 (2)

Let $a_i=M^iP^{5-i}/P^5$ for $0\le i\le5$. These numbers are
nonnegative and decreasing since F is effective. They are log
concave by the Khovanskii–Teissier inequalities for nef classes,
valid over arbitrary fields by [Cutkosky, §6](https://arxiv.org/pdf/1304.1218).
The normalized graph is integral. Set $t=3/20$. If $a_2\le t a_1$,
then $a_i\le t a_{i-1}$ for all $i\ge2$, including zeros by
monotonicity. Expanding (2) and using $a_1\le1$ gives

    120 r₀ ≤ P⁵ (δ⁵ + ((δ+t)⁵−δ⁵)/t) < 120 r₀.

Thus $1-a_1+a_2\ge t$.

For each of $E,G_0,E-\rho,G$ subtract $4P/5$. The four differences
lie in the closed chamber, checked by its linear inequalities.
Expanding W by multilinearity, the first three summands dominate
$(11/4)(4/5)^3 P^3$ with a remainder that is a nonnegative sum of
nef triples. The final summand is itself a nef product up to scale.
In particular $W-(7/5)P^3$ can be used against both $PF$ and $M^2$.
This proves

    P²W − M F W = (P F + M²) W
                 ≥ (7/5)(1−a₁+a₂)P⁵ ≥ (21/100)P⁵.

The use of $PF$ here is why the comparison with $4P/5$ was checked
in the nef chamber. An effective difference alone could meet F
improperly.

## 5. Other costs in the high-index cases

Put $\tau=kn/A$, $B_1=2\tau+1$, $B_2=3\tau^2+B_1$ and $C=4k^3+2B_2$.
Use the normalized ordinary volumes $P_j$ in
[the mixed graph calculation](mca-mixed-graph.md) §7. The extra
cost, rounding the sum up, is

    40H + C P₄(H,146,4) + B₂·6H·146·4 + B₁·2H·146
        + 3 B₂ P₅(H,146,64) ≤ 37018524531640048576635643253737489.

The first term covers the scalar ends as in the product calculation.
There is no other third-order factor. The two spare index units let
us use index four after enlargement for all lower orders, using
$P_3\le6H\cdot146\cdot4$ and $P_2\le2H\cdot146$. For the last term
start each estimate with the full proper pair, either $f,gS$ or
$f,Q'$. Each of the two boundary cuts in §2 and the one extra cut
in §3 or §4 fits the ordinary body $(H,146,64)$. The sum of the
degrees after each type of cut is therefore bounded by its normalized
five-volume. Apply [surface descent](mca-third-quotient.md#descent-on-singular-loci)
and [higher variations](mca-higher-variation.md) §2 with the original
chain. A threefold of constant scalar in §3 needs only one label,
covered by the additional cut allowance since every such component
already has degree at least one.

Adding these costs to the separately rounded bounds gives

| High-index branch | Upper bound on labels |
|---|---:|
| Shortened | 117982359613063406530794472616406424780 |
| Moving | 149009898244699792673620564077371371223 |

## 6. Smaller indices and the final comparison

For $e=0$ or $32\le e\le59$ use [the product proof](mca-derivative-products.md)
§§1–5 with the new A and H. The Individual heights for indices 32
through 59 are

    7201 6819 6470 6196 5959 5737 5559 5402 5255 5134
    5027 4927 4844 4770 4702 4645 4595 4549 4511 4477
    4448 4424 4403 4386 4372 4360 4352 4345.

These can be below H. If f has larger height than its section, the
initial nonzero interpolant cannot be a multiple and already vanishes
on every assigned point. In all other cases the separant fits the
section for restoring the singular points. Use the same division
corner and ordinary removal rules with the B1 and B2 embedding heights
raised to 4400. Increase the section height of P3 to 15300000 both
in its dimension and in its cost. Keep the ordinary degree caps in
the earlier table. All eleven net dimensions are positive. The
seven signed minima, divided and rounded down as in §4 there, are

    1637836, 1697548, 952381, 750765, 348191, 183179, 532567.

In the 15,294 terminal comparisons subtract 27,369 times each
positive slope from the value at 729,200,000. The eight minimum
floors after division by the slope are

    0, 120134, 28918, 18156, 38745, 116434, 216931, 23156.

The exact numerators are strictly positive, including the first
row. Its limiting comparison has numerator 4991997258965613540230.
At one fewer agreement the same numerator becomes
$-1232616698891641564770$. This fixes a limit of the chosen
terminal profiles, leaving the actual first failure open.

Recompute the two index-six fees at the new A. They are
4600722578869901646585755453158828942 and
9965998119056885761653273410944229304. The maximum without any
survivor is **152968725117636410060394955553767001131** at $e=59$.
The maximum with a survivor, taking the actual reservation, is
152852664975948561802113540438197601891 at $e=54,w=6,16\le d\le20$.
One can also check this part with coarser bounds. Each reserved
index unit frees at least $146\cdot10^{34}$. At $e=59$ only index
three can survive and three units pay either fee there. At $e\le58$
the prefix is at most 151671747682369510882091961351501985909 and
the same unit reservation suffices for every compatible fee.

These cases and §5 are alternatives. Their maximum is below the
BLS budget by 1126462504322246368427198973134523354. This gives
safety through $n-A$ errors by monotonicity.

## 7. Verification boundary

```sh
python3 -B scripts/probes/probe_mca_moving_primary.py
./scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaColumnShortening.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.McaDerivativeProducts
./scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaMovingPrimary.lean
```

The [verifier](../../../scripts/probes/probe_mca_moving_primary.py)
uses integer and rational arithmetic. It reuses the derivative
product rank, support and volume routines, checks the packing
comparison and covers 29 ordinary index choices and 220 combinations
with a survivor. The [rank alternative](../../../ArkLib/Research/ProximityGap/Frontier/McaColumnShortening.lean)
and [intersection estimate and budgets](../../../ArkLib/Research/ProximityGap/Frontier/McaMovingPrimary.lean)
have Lean proofs at the level of their stated inputs. The conversion
from contact to the interpolation space, the geometric hypotheses
of the intersection estimate, and the application of the counts to
bad labels remain written.
