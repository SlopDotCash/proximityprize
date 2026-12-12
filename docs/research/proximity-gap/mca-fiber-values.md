# Recovering the masks from repetitions of a value

The [overlap theorem](mca-rigid-projections.md) assumes that every
counted witness hits $k$ sites of a single prescribed mask. Here is
a way to remove that assumption for a larger class. It also identifies
the arithmetic issue with losing one entire fiber. The resulting
locator can have a double root. It still determines an ordinary set
of agreements, but treating it as a set during the recovery would
lose a derivative contribution.

## Statement

Keep the first hypothesis of the overlap theorem, that each received
row has a polynomial representative on each of the at most 86 initial
sets. Fix any one of the 512 phases, either padding convention, and
the BLS scalar field. Use $m=2^{22}$, $n=256m$, $k=128m$, $Y=X^m$,
padding value $\rho$ and puncture $a$ with $a^m=\rho$ as there.
Put
$$
 H=(Y-\rho)/(X-a),\qquad D(Y)=Y(Y^2-1),\qquad W=H L_{T_0}(Y)/D(Y).
$$
On the ordinary sites, excluding $a$ and the two pole fibers over
$\pm1$, the first hypothesis gives
$(u,v)=(P_0+c_0W,P_1+c_1W)$ with $\deg P_j<k$. This is the
[initial interpolation argument](mca-rigid-projections.md).
When both $c_j=0$, every witness at the agreement counts of interest
has at least $k$ ordinary hits and equals $P_0+tP_1$. Each bad label
needs at least one nonidentity agreement, leaving at most $2m+1$.

Otherwise for a witness $f$ at label $t$ examine
$$
             R(X)=(X-a)(f-P_0-tP_1).
$$
For each of the 254 nonpole values $y$ consider $R$ on $X^m=y$.
The following is the new condition on a counted witness.

> Among the nonpole fibers where $R$ is nonconstant, each individual
> value occurs at most 99,096 times per fiber.

Also allow witnesses satisfying the original overlap hypothesis and
the single exceptional label $c_0+tc_1=0$ without a restriction.
A label is counted once if it has any eligible badness witness.
Then the **exact first failures** in these models are

| Padding | First failure in errors | Last safe number of errors |
|---|---:|---:|
| Fourth root | 520,091,407 | 520,091,406 |
| Eighth root | 520,091,245 | 520,091,244 |

For instance after subtracting the affine part one can use all
polynomials for which the exponents of $R$ reduce modulo $m$ to
$\{0,1,\ldots,99096\}$. The positive residues can carry independent
polynomials of degree up to 127 in $Y$. More generally one can replace
this interval by an odd multiple of it modulo $m$, since raising to an
odd power permutes the rotations of any fiber. The pointwise condition
even allows different low-degree descriptions on different fibers.

The result is written mathematics with an
[exact verifier](../../../scripts/probes/probe_mca_fiber_values.py)
for the two new arithmetic exclusions and final counts.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaFiberValues.lean) checks
the implication from the per-fiber hit bounds to the vanishing of a
coefficient. The arithmetic, decomposition and mask recovery are external.
The repetition condition and initial interpolation conditions remain
separate restrictions.

## Forcing a polynomial in the quotient coordinate

Subtract the two affine offsets and make the invertible projective
change from the overlap theorem, allowing one exceptional label.
The pair is now $(W,0)$ on the ordinary sites. The normalized
witness $p$ has $(X-a)p=R/(c_0+tc_1)$. Nonzero scaling preserves the
repetition hypothesis. Write $g=2291$ or $2453$, respectively. It
suffices to prove safety at $132m-1+g$ hits.

A polynomial of degree at most $128m$ decomposes uniquely as
$$
                  F(Y)+\sum_{j=1}^{m-1}X^j F_j(Y),
                  \qquad \deg F_j\le127 .
$$
If any $F_j$ is nonzero there are at most 127 constant fibers, since
constancy forces every positive-residue coefficient to vanish there.
At each ordinary hit the value of $(X-a)p$ must be
$(y-\rho)L_{T_0}(y)/D(y)$, fixed within that fiber. The entire
agreement count is then bounded by
$$
           127m+127\cdot99096+2m+1 < 132m-1+g .
$$
Consequently $(X-a)p=F(Y)$, $\deg F\le128$, $F(\rho)=0$.
Any additional witness allowed under the original overlap condition
is already of the form $H(L_{T_0}-L_T)(Y)/D(Y)$ by interpolation.
In particular it too has this quotient form.

Consider the monic degree-132 discrepancy
$$
            E(Y)=(Y-\rho)L_{T_0}(Y)-D(Y)F(Y).
$$
It has at least 131 distinct nonpole grid roots by the hit count,
including $\rho$. Its constant term is a 256th root of unity,
so the remaining root also belongs to $\mu_{256}$ by Vieta.
Neither pole is a root. Divide out one copy of $Y-\rho$ to get
a degree-131 locator $L$. Its three values at $0,1,-1$ equal those
of $L_{T_0}$. It is either simple or has just one doubled root.

## Recovering the tree from the two products

Let $\zeta$ have order 256. For $1\le j\le127$ put $c_j$ equal to
the total multiplicity in the pair $\zeta^{\pm j}$, and $d_j=c_j-1$.
All $|d_j|\le1$ except possibly one $d_j=2$. Write
$$
 \Delta_j=d_j-d_{128-j},\qquad U_j=d_j+d_{128-j}\quad(1\le j<64).
$$
For odd $r$ between 1 and 63 define the path
$$
 \mathcal P_r=\{\min(2^h r\bmod128,-2^h r\bmod128):0\le h<6\}.
$$
We will prove
$$
              \sum_{j\in\mathcal P_r}U_j+2d_{64}=0,\qquad
                       \Delta_j=0.                                  \tag{1}
$$

First take the product $L(1)L(-1)$ and put $\omega=\zeta^2$.
Up to 128th roots of unity it is the product of chords $1-\omega^j$
with exponents $c_j$, since inversion of a root contributes only a
unit of that order. Relative to unit occupancy, pairing $j$ with
$128-j$ gives exponents $U_j$ for $j<64$ and $d_{64}$ at 64.
Expand even indices by
$1-\omega^{2j}=(1-\omega^j)(1-\omega^{j+64})$ and identify opposite
indices modulo the same torsion. The exponent at the primitive chord
$r$ becomes $e_r=\sum_{\mathcal P_r} U_j+2d_{64}$. The factor two
comes from the two equal branches at 64. On the reference mask
every such exponent is zero by equal sibling occupancies and path
sum seven. Thus
$$
             \prod_{r\ {\rm odd},\,1\le r<64}
                      (1-\omega^r)^{e_r}\in\mu_{128}.
$$
Each $|e_r|\le16$, including the possible excess at a single node.
The squared length is at most 8192. The first lattice certificate
below forces all $e_r=0$. In particular
$\sum_{\mathcal P_r}\Delta_j$ is even for every $r$.

Next take the ratio of the two pole values. Write
$\varphi_j=(1-\zeta^j)/(1+\zeta^j)$ and $i=\zeta^{64}$.
Inversion changes the sign of $\varphi_j$ and
$\varphi_{128-j}=-1/\varphi_j$, $\varphi_{64}=-i$. Thus comparison
with the reference ratio gives
$$
             \prod_{j=1}^{63}(i\varphi_j)^{\Delta_j}\in\{1,-1\}.
$$
Indeed $\sum\Delta_j+c_{64}$ is odd, and the reference has
$\Delta=0$, $c_{64}=1$. Here $\|\Delta\|^2\le62\cdot4+9=257$.
Using the path parities the second lattice certificate gives
$\Delta=0$, proving (1). An odd change of primitive root permutes
the inverse pairs and their sibling relation and carries the tree
to itself, so the conclusion is independent of the chosen generator.

### Arithmetic certificates

The [row bases and logarithms](../../../scripts/probes/mca_fiber_value_bases.json)
use $\zeta=7^{(p-1)/256}$ at the BLS prime. Put
$q=(p-1)/461803473600514$. The two moduli are $q/64$ and $q$.
They annihilate the required torsion on taking the indicated
projections. In each dimension the verifier checks the exact order
of the projected generator and each logarithm by powering. It then
checks membership of every basis row in the congruence kernel.

In dimension 63 the odd pivots in the path parities are distinct.
A basis for the parity kernel consists of twice the unit vector at
each odd pivot, and each even unit vector with a one at every odd
pivot whose path contains it. This has index $2^{32}$. In either
dimension the further index from the logarithm is the modulus
divided by its gcd with all images of the starting basis. Checking
the determinant gives the whole lattice. The two resulting indices
are $q/64$ and $2^{31}q$. Exact Gram–Schmidt and the
[integer enclosure](../../../scripts/probes/probe_lattice_enclosure.cpp)
return only zero in the two closed balls. The bases were obtained
by lattice reduction. The verifier does not use any reduction
quality assumption.

## Counting the double-root case

If $E$ has 132 distinct roots, then $L$ is simple and avoids $\rho$.
Its central occupancy is one by parity and (1), and every path has
sum seven. The three values give precisely the prescribed phase.
In detail, the [phase formulas](mca-phase-collisions.md#three-levels-of-identification)
hold for a reference embedding and all sign changes. Each phase
multiplier is a pair consisting of an exponent modulo 256 and a parity.
The value at $-1$ determines the exponent and then the value at $1$
determines the parity. These roots of unity remain distinct in BLS.
Equivalently one can use the sibling factorization of the products
before reduction. The mask is thus already counted in the overlap
theorem. Call these witnesses regular.

Otherwise exactly 131 distinct roots remain, and they account for
$131m-1$ ordinary hits. The witness must hit at least $m+g-1$
pole sites, even allowing $a$. We have to account both for $L$
itself having a double root and for $L$ having a simple root at
$\rho$ that became double in $E$.

At either pole the value of the normalized message divided by $H$
is an affine function of the corresponding signed derivative sum,
since the message is $H(L_{T_0}-L)/D$. For the two amplitudes together
the [mixed-line bound](mca-mixed-projections.md#lines-in-the-amplitude-plane)
extends to
$$
             255 D_0,\qquad D_0=2003302677179528193446423423 .
$$
To see this, the central occupancy is one or three and its sign
difference is still $\pm1$. Noncentral occupancies are at most two
because two sibling triples are impossible. If an occupancy of two
uses the same sign twice, subtract its fixed contribution $\pm2$
from that orientation, translating the amplitude plane. There are
at most $1+2\cdot126\le255$ choices including no translation.
Within a choice the orientation differences are in $\{-1,0,1\}$,
zero at all nonsingleton sibling nodes. The two smaller-tree digits
in the mixed-line proof are again ternary with at most one nonzero.
At pairs of leaves of that tree the occupancies agree by the equal
path sums in (1). These are the only occupancy hypotheses used in
the proof. Its two bounds are $D_0$ and $2\cdot5^{16}3^{31}<D_0$.
Also, at a *fixed* amplitude on either pole there are fewer than
$255D_0$ possible locators, since for each translation, central
choice and occupancy pattern the orientation signs are injectively
encoded by the amplitude. This uses fixed-occupancy separation as
in the [derivative certificate](mca-derivative-pole.md). There are
at most $4\cdot3^{31}$ patterns including the central choices,
as the internal 31 sibling blocks and the root determine the last
32 block occupancies.

Group the sites at each pole by identical equations on the amplitude
and the challenge. After division by $H$ these equations have the
form $c=\beta+\gamma t$. A group is active for $\gamma\ne0$.
Discard at most $2\binom m2<m^2$ labels hitting two different
equations at the same pole, since each pair permits at most one
label. Any remaining double-root witness must hit a group of size
strictly greater than $m/2$ on one pole and a group of size at
least $g-1$ on the other. There are fewer than 4000 group pairs,
including the choice of the larger side.

If either group is active, eliminating the label between the two
equations gives an affine line in the amplitude plane, and each
amplitude pair on it determines the label. If both are inactive,
the hit at $a$ must be active, since otherwise the message and zero
would jointly explain all the hits. Each locator then supplies at
most one label. Thus the double-root cost beyond the discarded
labels is at most $4000\cdot255D_0$, only when a group larger than
half a pole exists.

## Putting the two counts together

In the notation of the [overlap count](mca-rigid-projections.md#combining-the-counts),
put $w=\lfloor m/g\rfloor$, $r=m-wg$ and let $d$ be $2w$ minus the
number of active groups of size at least $g$ on both poles together.
With $K$ the [phasewise upper bound](mca-phase-collisions.md#verification-boundary)
for one pole, the regular charge including one projective exception
is at most
$$
       1+(2w-d)K+2^{111}d+\frac{(2r+gd)^2D_0}{g-2}.
$$
This decreases on $0\le d\le2w$ as in the overlap count.
If there is a group larger than half a pole, then even if it is
active that pole has at most $1+\lfloor m/(2g)\rfloor$ active
groups of size at least $g$. Thus $d\ge800$. With no such group
use $d=0$ and charge just $m^2$ more. Otherwise use $d=800$ and
charge $m^2+4000\cdot255D_0$ more. Both bounds are below budget in
each case by the [integer checks](../../../scripts/probes/probe_mca_fiber_values.py).
The translated examples already have $(X-a)p$ in $K[Y]$, so give
the claimed failures one agreement later.

This proves a restriction on any counterexample satisfying the
initial conditions. Some normalized message would have to take
one value at more than 99,096 sites of a nonconstant fiber.
In fact if it has $b\le127$ constant nonpole fibers, the largest
value multiplicity on any other nonpole fiber is at least
$$
             \frac{(130-b)m+g-2}{254-b}.
$$
Neither this local concentration nor the initial interpolation
conditions have been settled for general received pairs.
