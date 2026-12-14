# A family where generic projection loses all the visible defects

The [projected jet method](mca-projected-jets.md) puts a large
lower bound on a rank. What would it mean to take that rank all
the way to the dimension of the ambient space? One hope was that
a sufficiently large rank would let us shorten the code while
keeping most of the witnesses.

Here is a counterexample to that hope near the proposed half-rate
crossing. In fact we can compute the rank for **every subspace of
a particular 91-dimensional space of projections**. There are 91
distinguished directions. Each one measures a whole fiber of the
power map and costs $m=2^{22}$ dimensions of rank. Passing to one
hyperplane removes every one of the defects, provided it contains
none of those directions. There is no corresponding change in
the agreement masks.

## The result

Work on the order-$2^{30}$ subgroup of the BLS scalar field with
$k=2^{29}$ and $M=154095187621958656428822154526901524486$,
one more than the label budget. Use the existing
[eighth-root construction and phase estimates](mca-phase-collisions.md).
We can choose the labels, groups and messages with these properties.

| Agreements required | Number of distinct genuine challenges | Generic first moment rank for 90 projections |
|---:|---:|---:|
| 553650579 | $M$ | $90k$ |
| 553650580 | $154083968988130787595811163900052143534$ | $90k$ |

For either example, replace the two received rows and all the
challenges and messages arbitrarily. Require distinct challenges
and genuine agreement on at least the required number of **old**
hits of each retained witness. If the new code has dimension
at most $k-1$, less than **4.297%** of the witnesses can remain.
Genuineness may even come from new hits outside the retained sites.
In particular the second example reaches more than 99.9927% of
the needed population with an obstruction to saving even one degree.
It is **short** by $11218633827868833010990626849380952$ labels.

These are written results with a finite certificate. They leave open
an argument that uses the exact population and score simultaneously,
or changes the masks substantially.

## 1. The family and its measurements

Write $Y=X^m$, $\zeta=7^{(p-1)/256}$, $\rho=\zeta^{32}$, $a^m=\rho$,
$H=(Y-\rho)/(X-a)$ and $D(Y)=Y(Y^2-1)$. Use the 131-point balanced
masks $T$ omitting $1,-1,\rho$ in phase $(128,1)$, and the base $T_0$
specified below. With $L_T$ the monic locator of the quotient points set
$$
 W=H L_{T_0}(Y)/D(Y),\qquad Q_T=(L_{T_0}-L_T)/D,\qquad F_T=H Q_T(Y).
$$
Here $Q_T$ is a polynomial of degree at most 127. The ordinary
core $S_T$ consists of the fibers indexed by $T$ and the $m-1$
zeros of $H$. The received pair is $(W,0)$ on the ordinary sites,
meaning all sites except the two pole fibers and the puncture $a$.
There $F_T$ hits precisely $S_T$, of size $132m-1$.

Let $g=2452$ or $2453$. On each pole $\sigma=\pm1$ divide the sites
into $\lfloor m/g\rfloor$ groups of size $g$, putting the remainder
into one group. Give each group $j$ an invertible affine map $l_j$.
Prescribe the received pair $(u,v)$ there by
$$
                    u(x)+t v(x)=H(x)l_j^{-1}(t).
$$
Thus $F_T$ hits that group at challenge $l_j(Q_T(\sigma))$.
At $a$ receive $(0,H(a))$. The target score is $132m-1+g$.
Genuineness holds because on the ordinary core the direction
vanishes, and on the group it is nonzero.

For each pole select one mask per amplitude, the same in every
group on that pole, for
$K_0=45080154765398123930898526594514963$ amplitudes, possible
by the per-phase lower bound. Require all the certificate masks
below to be selected in every group. Truncate the population to
$M$ if needed, retaining all certificate entries. Prescribe a
puncture hit in a different group for each of two plain masks
and one mask per marker with that marker alone reversed among
the markers. This fixes one value of $l_j$ for each such group,
with all 93 prescribed challenges distinct.

We can avoid every coincidence of labels, extra group hit and
extra puncture hit. Each is a proper affine condition on the
remaining independent coefficients. Indeed an evaluation in a
group is fixed only at the prescribed amplitude, and two different
groups have distinct fixed values if both are prescribed. An
unprescribed entry in its own group has variable challenge. Include
the exclusions of zero slopes. With $b$ groups and $P$ retained
entries the number of exclusions is bounded by
$\binom P2+(b+2)P<p$.

### The small certificate used throughout

Start with the [switches](mca-rigid-projections.md) $1,3$. Orient
all singletons positively except $-32$ to give $T_0$. Of the 114
free indices, leave the following 23 unmarked and mark the other 91.
$$
 5,10,59,69,118,123,9,11,17,19,23,26,34,36,41,50,58,72,83,87,93,101,113.
$$
Call the marked set $I$. The
[finite check](../../../scripts/probes/probe_mca_marker_projections.py)
constructs 6,710 masks with the following properties.

* There is a connected family of plain masks, with no marker
  reversed, containing the base and two of its neighbors sharing
  a reversed index. Each step flips four unmarked signs and both
  signs of every unmarked index occur.
* For each $d\in I$ there is such a connected family with exactly
  $d$ reversed among the markers. Each family has at least one edge.
  For each pair of markers there is a mask reversing exactly that pair
  among the markers.
* The four missing inverse pairs $2,126,6,122$ are filled by
  changing the switches to $3,5$ or $1,5$. Each added mask contains
  just two formerly missing fibers. Both signs are covered, for
  plain masks and separately for each single reversed marker.
* All these masks have the required phase. The maps
  $T\mapsto Q_T(1),Q_T(-1),Q_T(\rho)$ are each injective on this
  set. The check uses the equivalent derivative or product at
  each point.

The connected families are grown by reversing four signed indices
with sum zero modulo 256. The starting orientations use a table
of subset sums and parities on unmarked signs.

## 2. The extra equations seen before a generic projection

For $d\in I$ use the linear functional $z_d(F)$ that evaluates $F$
at one site above $\zeta^d$ and divides by $H$ there. Thus
$z_d(F_T)=Q_T(\zeta^d)$ is zero exactly when that fiber is hit.
For the next argument write $z_d(T)$ for this value.

In the [degree-one notation](mca-projected-jets.md) consider the
annihilator of $E_1$ in syndrome coordinates. It consists of rows
$A_0,A_1,B_d$, taken modulo global codewords, such that
$$
         A_0+t A_1+\sum_{d\in I} z_d(T) B_d                       \tag{1}
$$
agrees with some codeword on the hits of each retained entry $(T,t)$.
This dual description follows by pairing a row with $P\in K[X]_{<k}$
via $\sum_{x\in G}P(x)A(x)/Z_G'(x)$. The checks for a mask are
exactly the polynomials of degree below $k$ supported there, since
$n=2k$.

**Claim.** Modulo codewords the full solution of (1) is
$$
   (A_0,A_1)=c(u,v),\qquad B_d\text{ supported on }Y=\zeta^d .
                                                               \tag{2}
$$
These solutions work directly. For necessity it suffices to use the
certificate entries.

### First determine the plain rows

For a plain mask (1) reduces to $A_0+tA_1$. It interpolates at
several challenges on the same ordinary core, so each row separately
interpolates there. Subtract the two codewords explaining the base.
On either of the two specified neighbors each interpolant is a
multiple of $F_T$, because the common sites with the base are exactly
$k-1$ and $F_T$ is nonzero. The multiplier is common to the two
neighbors for each row, by evaluating on the new fiber they share,
where both $F_T$ equal the same nonzero $W$. Write the multipliers
as $c_0,c_1$.

At each pole site $x$ the three masks in its group therefore give
three distinct $t$ satisfying
$$
 A_0(x)+t A_1(x)=(c_0+t c_1)(u(x)+t v(x)).
$$
The quadratic coefficient vanishes, so $c_1=0$. Subtract $c_0(u,v)$.
Now both rows vanish on the base and both pole fibers. Along an
edge to the next plain mask, the folded interpolant vanishes on
$k-1$ known ordinary points and on the group, hence is zero. Two
challenges give vanishing of both rows on the next core. Propagate
through the plain family, then use the plain masks filling the
holes, which have at least $132m-1-2m\ge k$ known points. Only
the negative marked fibers and $a$ remain undetermined. Two
plain puncture hits determine both rows at $a$.

### A single marker and the role of the poles

Fix $d$. On each core in its connected family the only possible
nonzero $A_0,A_1$ are on the fiber of $\zeta^{-d}$. Taking the
difference between two challenges shows that $A_1$ interpolates
on this core, so the other $131m-1$ zeros force it to vanish.
This works for every $d$, hence $A_1=0$ globally.

It follows that $A_0+z_d(T)B_d$ has one polynomial representative
on this core and **both entire pole fibers**. Indeed it is independent
of the group, and its interpolants from all groups agree on the
core. Divide by $z_d(T)\ne0$. For two neighboring masks, their
normalized representatives agree with $B_d$ on the common ordinary
sites outside the negative fiber and on both poles. This gives
$$
                (k-1)-m+2m\ge k
$$
points, so all normalized representatives in the connected family
are the same polynomial $P_d$. Moreover the values $z_d(T)$ at
two neighbors are distinct. Their message difference has $k-1$
roots at the common sites, and cannot also vanish on the positive
fiber of $d$, which both omit. On the negative fiber we thus have
$A_0+z_d(T)B_d=z_d(T)P_d$ for two distinct multipliers. This gives
$A_0=0$ and $B_d=P_d$ there.

Subtract $P_d$ from $B_d$ for every $d$. Now $A_0=0$ globally.
Each $B_d$ vanishes on its connected family, both poles and,
by its puncture hit, at $a$. The single-marker masks filling
holes give vanishing there by interpolation. The only possible
remaining sites for $B_d$ are its positive fiber and other markers'
negative fibers.

For $d\ne e$ use the mask with both reversed. The combination
$z_d(T)B_d+z_e(T)B_e$ is zero on the core outside the two negative
fibers, hence its interpolant is zero. At the negative fiber of $e$
we already know $B_e=0$, so $B_d=0$ there. This proves (2).

## 3. The complete rank function on these projections

Take $r$ independent combinations of the marker evaluations with
coefficient row space $U\subset K^{91}$. Write $h(U)$ for the
number of coordinate axes contained in $U$. Then
$$
          \dim E_1=(r+2)k-1-m h(U),\qquad
          \dim \mathcal K_1^{(U)}=rk-m h(U).                     \tag{3}
$$
Here the second space is the output on the $r$ measurements after
the constant and challenge components are required to cancel.

Indeed the induced tuple of syndrome classes $(B_d)$ satisfies
every linear relation with coefficients in $U^\perp$. Choose the
supported representatives from (2). Any such relation among them
is a codeword supported on at most $91m$ sites. It must vanish
identically, since the complement has at least $k$ sites. By
disjointness, a nonzero $B_d$ thus requires every relation to have
zero coefficient at $d$, equivalently $e_d\in U$. Conversely all
such choices occur, each worth $m$ independent coordinates.
The two original rows contribute one more dimension to the
annihilator. This gives the first formula. Taking $U=0$ gives
$2k-1$ dimensions on the first two components, proving the second.

In particular the hyperplane of coefficients summing to zero
gives full output rank for 90 projections. Its basis may be taken
to be differences from any one marker. Since a maximal minor is
nonzero here, it is nonzero for 90 independent symbolic projections
on the whole message space. The same holds with any smaller number
of projections.

## 4. The obstruction to shortening

Exclude the entries from the two oversized groups and the at most
93 puncture hits. Each remaining witness has exactly the target
number of hits and needs to keep all of them. Within a fixed
occupancy pattern the signs form an $f$-dimensional cube before
imposing the phase. The phase fixes their parity. Distance two
is impossible because the sum of two distinct signed indices
from distinct inverse pairs cannot vanish modulo 256.

Call a core repeated if it occurs at least twice among the remaining
survivors. Its two new received rows admit joint interpolation on
the core by subtraction at the two new challenges. Two repeated
cores at distance four have the same joint explanations since
their intersection has $k-1$ sites, at least the new dimension.
If both retained an entry in the same group, the two distinct new
challenges would force joint interpolation on that group as well.
This contradicts genuineness. Here genuineness on the retained
old hits is essential.

Consequently all surviving cores have disjoint one-flip neighborhoods
in the opposite parity class. Within a fixed group the repeated
cores have disjoint two-flip neighborhoods in their own parity
class. With $N_f$ the number of occupancy patterns, the surviving
population is at most
$$
  2K_0+93+\sum_f N_f\left(
     \left\lfloor\frac{2^{f-1}}f\right\rfloor+
     (b-2)\left\lfloor\frac{2^{f-1}}{\binom f2}\right\rfloor\right).
$$
The two sums before the factor $b-2$ are respectively
$106630901242251165015556505530401850$ and
$1884552779532503855847631445470773$. The verifier counts
occupancy patterns by the [binary recurrence](mca-rigid-projections.md#how-many-occupancies)
with the top block restricted to zero or one and one free root sign.
This gives the claimed bound in both rows.

### Even if the shortened code acquires new hits

There is a stronger argument when extra sites are allowed to
restore genuineness. Continue to charge the two oversized groups
and puncture labels separately. The unrepeated cores cost at most
$2K_0$, since the same representatives are used across all groups
on each pole.

In each occupancy pattern group the repeated cores by their
joint polynomial pair in the shortened code. Each class determines
a face of the orientation cube by fixing every sign on which it
is constant. Its common pair interpolates on every core in that
face, because the union of the class contains both choices at
each varying sign. Faces from different classes have distance at
least five. Otherwise two cores in those faces intersect in at
least $k-1$ sites and the pairs are identical.

Put $b'=b-2$. Count the points of the required parity within
distance two of each face. These neighborhoods are disjoint. A
singleton face takes $V_0=1+\binom f2$ points and supplies at
most $b'$ labels. A positive-dimensional face has dimension
$t\ge4$ by the original minimum distance, and takes
$$
     V_t=2^{t-1}\left(1+f-t+\binom{f-t}2\right)
$$
points. It supplies at most
$\min(n,b'\lfloor 2^{t-1}/t\rfloor)$ labels. The second term
counts one-flip neighborhoods within the face. The first holds
because the new messages are all on the affine line of the
common pair, by their old core hits. Each genuine label needs
a hit where that pair disagrees with the new received rows.
Each such site determines at most one label, even allowing new hits.

For every occurring $f\ge64$ the verifier checks that this
minimum times $V_0$ is at most $b'V_t$. Hence the whole
pattern costs at most $\lfloor b'2^{f-1}/V_0\rfloor$. For
$f<64$ charge $b'2^f$. Including the separate exclusions, the
two bounds in score order are
$6620872141253402600760645904658204996$ and
$6617103532989978487182508363309997822$.

## Verification boundary

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaMarkerProjections.lean)
checks the three-value calibration, two-value recovery, the
disjoint-support argument for one relation, the group agreement
step and the overlap inequalities. The [Python verifier](../../../scripts/probes/probe_mca_marker_projections.py)
checks the finite masks, amplitudes, field room and shortening counts.
The full rank argument and the example are written proofs, using the
existing phase and BLS separation calculations. The failure ceiling
does not change.
