# A quadratic separant and smaller individual cuts for Grand MCA

For $n=2^{30}$, tolerance $2^{-128}$, any injective grid over a prime
field of size at least the BLS12-381 scalar prime and every positive
interleaving width, the following are computer-assisted written bounds.

| Rate | Agreements $A$ | First failure at least | Gain over [Hilbert cuts](mca-hilbert-cuts.md) |
|---|---:|---:|---:|
| $1/8$ | 322,483,511 | **751,258,314** | 446,589 |
| $1/16$ | 214,600,000 | **859,141,825** | 209,511 |

The two improvements use different properties of the last remaining
factor. At eighth rate the degrees of that factor determine a small
embedding for a proper auxiliary cut. At sixteenth rate its degree in
the third derivative is at most two. This allows a cheaper graph for
direct counting, adapting the [quadratic list argument](separant-caps.md)
to three simultaneous degree bounds and a varying scalar.

Keep the [scalar reduction and strict assignment](mca-third-quotient.md),
with one polynomial witness per bad scalar, its original nonjoint
support, and $A$ selected hits. Set $K=\mathbb F_p(X)$, $D=k-1$,
$\gamma=A-D$. Charge the singular and lower-order cases by
[the higher-variation estimate](mca-higher-variation.md).
Throughout, $(h,d,w)$ denote the actual maxima of scalar-plus-jet
degree, jet degree and index. The jet $U_j$ has index $j$.
Write $\delta$ for the weighted degree with weights $1,0,D$ on
$X,Z$ and each jet respectively.

## 1. The derivative that needs a new coordinate

For one regular irreducible factor $f$ of index $5\le w\le7$ put
$z=U_3$, $g=(h,d,w)$ and
$$
 S=f_z,\quad C=f_{zz},\quad
 \mathcal P=\partial_X+\sum_{j=0}^2 U_{j+1}\partial_{U_j},\quad
 R=\mathcal P f,\quad \partial=\mathcal P-(R/S)\partial_z .
$$
Here $R$ denotes a polynomial, with the fourth derivative given by
$-R/S$. The selected witnesses are on $S\ne0$. Differentiating
the denominator $S$ introduces the term $-CR/S$, which vanishes
for a linear last variable. In general adjoin one coordinate $t$ with
$St+CR=0$. There is no division by $C$. This chart is isomorphic
to the regular hypersurface.

Put $s=(h-1,d-1,w-3)$ and
$$
 c=w-2,\quad b=\max(d-1,c+1,6),\quad
 a=\max(h-1,b+1,\lceil(n-A+1)/k\rceil),\qquad L=(a,b,c).
$$
Give $t$ the three weights $L$. Then $S$ fits $s$, $CR$ fits $s+L$
and $\partial S=\mathcal P S+t$ fits $L$. The scaled derivation
$\mathcal A=S\partial$ raises the three caps by at most $L$ on
the original coordinates. On $t$ the product rule and $C_z=0$ give
$$
 \mathcal A t=-(\mathcal P C)R-C\mathcal P R-tR_z-t(\mathcal P S+t).
$$
Indeed differentiate $St+CR=0$ and cancel $S$. The first two terms
have index at most $2w-4$ and fit $2L$, as do the last two terms.
Hence the same increment holds by the product rule on all polynomials.

For $N_i=S^i\partial^{3+i}U_0$ we have
$$
 N_0=z,\qquad N_{i+1}=\mathcal A N_i-i(\mathcal P S+t)N_i.
$$
Thus the caps are at most $(1,1,3)+iL$. Embed by all monomials
through $(k+1)L$ including the constant. This makes the four
cleared equations at orders $k$ to $k+3$ hyperplanes. When $w=5$
the factor is linear in $z$ and one may simply omit $t$.

### Counting the chart

Use $P_5$ from [the Hilbert difference calculation](mca-hilbert-cuts.md#2-hilbert-differences).
The direct charge is at most
$$
 \left\lceil(k+1)^4\left(\frac{D_gP_5(L)}5+
               \frac{D_gD_sP_5(L)}{20}\right)\right\rceil ,         \tag{1}
$$
omitting the second term at $w=5$.

To prove this let $M(u)$ count ambient monomials on the old five
variables at caps $u$ and $V(u)$ be their image modulo $f$.
Its dimension $H(u)=M(u)-M(u-g)$ uses the actual caps of $f$ and
additivity. Negative caps give zero. At level $r$ the powers of $t$
give a direct sum of $t^jV((r-j)L)$ for $0\le j\le r$ before imposing
the graph. For $1\le j\le r$ subtract the relations
$$
                  t^{j-1}(St+CR)V((r-j)L-s).
$$
They fit by the bound on $CR$. The coefficient at the highest
remaining power is multiplication by $S$, injective modulo $f$.
Thus the relations are independent across the different layers.
The dimension on restriction to the graph is at most
$$
       H(rL)+\sum_{i=0}^{r-1}\big(H(iL)-H(iL-s)\big).
$$
This bounds the degree-$m$ Hilbert function at $r=m(k+1)$ since
all products of $m$ coordinates are included. The one-difference
leading term is $r^4D_gP_5(L)/5!$. The two-difference summand is
$i^3D_gD_sP_5(L)/5!+O(i^2)$ by the same pole order calculation.
Summing and multiplying the leading coefficient by $4!$ proves
the degree estimate. Without $t$ only the first term occurs.

Use [fixed-scalar rank and persistence](mca-third-quotient.md#rank-three-and-the-last-curve)
on this isomorphic chart. The first three hyperplanes cut properly
near each selected point. The last cuts a remaining curve properly
or gives a single affine family with at most $n-A+1$ bad scalars
using the full witness sets. A varying scalar forces degree at least
$(k+1)a$ by its powers in the embedding. A constant scalar costs one.
This proves (1) as a label bound. For example at $(444,20,7)$
the new multiplier is $508259995/72$. The old direct price exceeded
the entire label budget at this triple.

## 2. Interpolation and removal

Use the [ordinary and adaptive interpolation tests](mca-adaptive-contact.md)
with the following uniform rows $(m,W,H)$. In each row
$V=\lfloor(mA-1)/D\rfloor$.

| Round | Eighth | Sixteenth |
|---|---|---|
| Primary | $(67,64,3200)$ | $(72,82,5780)$ |
| Early | $(121,118,5000)$ | $(141,164,9000)$ |
| Middle | $(1200,1200,45000)$ | $(3000,3480,250000)$ |
| Index reduction | $(2200,2112,220000)$ | $(9000,10260,6000000)$ |
| Short | $(6000,6060,112000)$ | $(6000,7140,192000)$ |
| Tall | $(12000,11280,20000000)$ | $(9000,10260,6000000)$ |

Start with the primary embedding $(H,V,W+2)$. Use the three usual
transition corners for Early and Middle, giving successively
$(1170,57,18),(560,32,12)$ at eighth rate and
$(2200,85,24),(1300,42,12)$ at sixteenth rate. A transition
to $(a,b,c)$ leaves $h\le a,d\le b,w\le c-2$. In each round
interpolate against the current product and use the fixed entry
product for the degree bound. For ordinary charges and the sixteenth
adaptive rows use the entry volume times $4k^3$ times the largest
required dilation.

A corner $(x,y,z,r)$ in the verifier uses lower bounds
$(x,y,z,rD)$ on $(h,d,w,\delta)$. Each assigned factor has
index at least three and weighted degree at least $4D+3$.
For the adaptive tests, write $g_x$ for the local order of the
current product at site $x$. Use orders $(m+ib-ig_x)_+$.
With $R=m+ib$ the ordinary global cutoff is
$M=RA-i(\delta+\gamma)$. In the first eighth-rate interval only,
use instead
$$
                        M=RA-\frac{4i}{3}(\delta-D).
$$
Indeed this interval has one factor and $3\sum_I g_x\le4(\delta-D)$
by the strict-factor commutator. At $\delta=3A+D$ the two formulas
agree. The ordinary cutoff alone fails the first row at the left
endpoint with $h=2$ and contact four.

For each adaptive row take $V=\max(R+W+d_0,\lfloor(M_{\max}-1)/D\rfloor)$
with jet cap $d_0$ on the product. Impose membership of the local
images in the image of multiples and forbid global multiples. Use the
same strict surplus as in the cited proof, including the exact reduced
local ranks. In particular the product degree in the reduced global
cutoff is still $\delta$. For each height endpoint the verifier tests
every positive local truncation and the integer endpoints of all
segments with both global degree floors fixed. The modified cutoff
changes only the global slope in that traversal.

## 3. Eighth rate

Reduce the index to at most seven with $(3,3,8,4)$. Two remaining
factors must have indices $(3,3)$ or $(3,4)$. Charge them directly
using [the low-index estimate](mca-higher-variation.md). For the
mixed pair the sums of heights and degrees are bounded by 560 and 32.
The verifier uses prefix maxima for the first factor over the
rectangle left by the second. No pair uses the single-factor
commutator improvement on a product.

For one factor, indices three and four use the same direct estimate.
At seven use Tall at $(3,3,7,4)$. At six use Tall at $(2,2,6,12)$
or the first four rows below. At five use Tall at $(2,2,5,17)$
when applicable. Use the [linear direct charge](mca-hilbert-cuts.md#eighth-rate-at-index-five)
on any of the upper boxes
$$
 (300,14),(325,13),(358,12),(393,11),(450,10),(500,9),(560,8).
$$
For the first six boxes $(x,y)$ use Short at $(x+1,y,5,y)$ when
applicable. Outside these tests the only remaining case has
$h\le300,d\ge15$ and is covered by the last row. Put $q=3A+D$.

| $w$ | $h$ | $d_0$ | $\delta$ | $m,W,H$ | $i,b$ | $V$ |
|---:|---|---:|---|---|---|---:|
| 6 | 2–560 | 10 | $[4D,q]$ | 120000,101350,200000000 | 4920,4 | 315927 |
| 6 | 2–560 | 10 | $[q,10D]$ | 120000,101350,200000000 | 4920,4 | 288322 |
| 6 | 2–100 | 12 | $[10D,12D]$ | 120000,106650,200000000 | 4910,5 | 291321 |
| 6 | 100–560 | 12 | $[10D,12D]$ | 120000,106650,200000000 | 4900,5 | 291315 |
| 5 | 2–300 | 17 | $[15D,17D]$ | 120000,127200,200000000 | 5570,7 | 290640 |

Here is the saving that makes these comparisons affordable. The
ordinary dilation for each row would exceed the entire budget. For
an individual surviving factor take the body
$L=(h_{\max},d_0,w+2)$ and $g_*=(h_{\max},d_0,w)$. Use the
[two Hilbert differences and the Segre cut](mca-hilbert-cuts.md#quarter-rate-with-a-surviving-factor)
on that factor alone. The only required auxiliary property is a proper
cut containing its witnesses. The three coefficients of
$J_5(L;\cdot,(H,V,W))$ are positive in every row, so the cost is at most
$$
                  \left\lceil4k^3 J_5(L;g_*,(H,V,W))\right\rceil .
$$
Each cost is below $6\cdot10^{36}$. This uses the ordinary reduced
components of the intersection and needs no extra multiplicity.

## 4. Sixteenth rate

Reduce the index to seven. At $w\ge9$ use $(3,3,9,8)$ if
$\delta\ge8D$. Otherwise the degree minimum forces one factor,
so use $(3,3,9,4)$ with allowance $\lfloor4D/3\rfloor$ by the
commutator. At eight use $(3,3,8,17)$ or an index-eight row below.
All four fit the index-reduction dilation. Two remaining factors
are handled by twice the largest direct charge at indices three
and four.

Use the Short corners
$$
 (600,18,5,18),\ (580,12,6,12),\ (500,24,6,24),\
 (445,31,6,31),\ (400,36,6,36),\ (355,39,6,39),\ (575,3,7,4).
$$
At seven also use Tall at $(3,3,7,23)$ and the indicated adaptive
rows. Each interval in the fourth column is inclusive. All rows
have $d_0=42$.

| $w$ | $h$ | $m,W,H$ | $\delta/D$ | $i,b$ |
|---:|---|---|---|---|
| 8 | 3–1300 | 3600,3600,4500000 | 4–9 | 145,4 |
| 8 | 3–1300 | 3600,3600,4500000 | 9–12 | 135,5 |
| 8 | 3–1300 | 3600,3672,4500000 | 12–15 | 132,5 |
| 8 | 3–1300 | 3600,3744,4500000 | 15–17 | 128,5 |
| 7 | 350–1300 | 24000,27840,400000000 | 21–23 | 920,6 |
| 7 | 445–465 | 6000,7680,20700 | 4–21 | 29,6 |
| 7 | 455–480 | 6000,7680,20700 | 4–21 | 28,6 |
| 7 | 475–500 | 6000,7680,20700 | 4–21 | 27,6 |
| 7 | 500–540 | 6000,7680,20700 | 4–21 | 25,6 |
| 7 | 540–575 | 6000,7680,20700 | 4–21 | 23,6 |

For each triple with $\lceil w/3\rceil\le d\le42$ and
$d\le h\le1300$, the verifier checks coverage of the entire interval
from $\max(4,d)D$ up to the primary degree bound. If any part escapes,
use the direct estimate for the whole triple. Of 262,196 triples,
176,965 use the direct estimate, with maximum at $(444,20,7)$.
Indices five through seven use (1).

## 5. Replay

In each rate add exceptions, Early, Middle and index reduction.
Then add only the largest remaining alternative.

| Rate | Fixed sum | Largest alternative | Budget left at the BLS prime |
|---|---:|---:|---:|
| Eighth | 12315209018934305017914168428743102495 | 138860321007403583304788923587037263750 | 2919657595620768106119062511121158240 |
| Sixteenth | 10585656407878920430449506528157198584 | 143176916919286038307176181290199572874 | 332614294793697691196466708544753027 |

Run the [verifier](../../../scripts/probes/probe_mca_separant.py)
with assertions enabled.

```sh
python3 -B scripts/probes/probe_mca_separant.py
```

[McaSeparant](../../../ArkLib/Research/ProximityGap/Frontier/McaSeparant.lean)
checks the algebraic identity for the new coordinate, independence
of the triangular relation spaces given injective leading maps,
a contact comparison and the supplied final budgets. The geometry,
the interpolation tests and the application to MCA remain written.
Neither first failure has been determined exactly.
