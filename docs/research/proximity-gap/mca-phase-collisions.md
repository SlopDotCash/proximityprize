# Which collisions actually cost an agreement?

At length $2^{30}$ and rate one half over the BLS scalar field,
[placing the padding above an eighth root](#moving-the-padding-changes-the-answer)
gives a bad received pair at **520,091,245 errors**. In the
[overlap model](mca-rigid-projections.md) this crossing is exact in
each of the 512 phases. With the original fourth-root padding the same
model has a sharp crossing of **520,091,407 errors**. Both attacks apply
to unrestricted MCA. The converses need the overlap hypotheses.

The striking feature of the count is that most of the apparent losses
disappear when we keep an extra coordinate. A derivative forgets which
branches in an inverse-pair tree were empty. The product that we divided
out to expose the derivative still remembers some of them. We can read
it from the carries in the derivative's binary expansion. This connects
two seemingly different obstructions, equality of sums and equality of
products, by a conservation law on a tree.

## Three levels of identification

Use $Y=X^m$ with $m=2^{22}$ and the order-256 quotient. Consider the
131-point masks of the earlier construction. In the first version the
root choice is $-i$. There are $m-1$ padding zeros above $i$. Keep
one mask for each possible orientation vector $s$. This identification
costs no derivative values, even within a phase.

Indeed set $\omega=\exp(\pi i/256)$, $\zeta=\omega^2$ and
$$
 W=\sum_{j=1}^{127}j s_j\bmod512,\qquad
 P=\sum_{j=1}^{127}s_j\bmod4.
$$
For each sign the factor $1-\zeta^{\pm j}$ has argument
$\omega^{\pm j}(\mp i)$ after dividing by its positive magnitude.
Similarly $-1-\zeta^{\pm j}$ has unit factor $-\omega^{\pm j}$.
The product magnitudes from the seven occupancy levels are $2^{7/2}$
since $\prod_{j\ {\rm odd},\,1\le j<128}|1-\zeta^j|^2=2$.
Thus
$$
 (L_T(0),L_T(1),L_T(-1))
 =(-\zeta^W,\ 2^{7/2}(-i)^P\omega^W,\ -2^{7/2}\omega^W).
$$
These identities specify exactly the cyclotomic phase. We only need
equalities within each such phase after reduction. $W$ is even and $P$
is odd, leaving at most 512 possibilities.

The second identification is by the positive derivative
$A=\sum_j s_j C_j$. The negative derivative uses
$B=\sum_j s_j C_{128-j}$. Their affine normalizations have nonzero slopes
within a phase. Finally we must identify by **both** derivative and phase.
Identifying by derivative alone before averaging over phases throws away
valid witnesses. Exchanging siblings sends $(W,P)$ to $(128P-W,P)$,
so the totals over phases are the same for either pole.

For each pole the exact counts for the original padding are

| Statistic | Count |
|---|---:|
| Distinct orientations $V$ | 21600716276571514192830512895918748608 |
| Ordered pairs with equal derivative | 47231683966521691710885772291234217856 |
| Ordered pairs also in the same phase $Q$ | 21697359080157802575958322038765069872 |

The pair counts include the diagonal. A fiber of size $r\ge1$ costs
$r-1\le\binom r2$ images. Thus **some single phase** has combined
image size at least
$$
 S=\left\lceil\frac{3V-Q}{512}\right\rceil
 =84189042479603007817447688767560891.
$$
Select one representative per amplitude at each pole, and keep a total
of $S$ such pole-amplitude pairs. Use 1831 groups of 2290 sites on each
pole. We have $1831\cdot2290\le m$, $3662S^2<p$ and
$1831S=154150136780153107313746718133403991421>\lfloor p/2^{128}\rfloor$.
The [projected-list transfer](mca-derivative-pole.md#reusing-a-list)
now gives failure at $124m+1-2290$.

## The counting argument

A block indexed by even $j$ consists of the two children
$l=j/2$ and $r=128-j/2$. There are 63 blocks. When active they have
occupancy one and four choices of signs. When inactive the signs are zero,
and occupancy can be zero or two. To count orientations once regardless of
how many completions they admit, associate to each activity pattern its
**set** of possible pairs of common path deviation and total block occupancy.
Start with $\{(0,0)\}$ and use
$$
 J_e(X,Y)=\{(t+e-1,a+b+e):(t,a)\in X,\ (t,b)\in Y\}.
$$
The transitions are $J_1$ and $J_0\cup J_2$ with weights four and one.
At height $h$ discard deviations of absolute value greater than $6-h$.
At the top require $(0,65)$, since $1+2\cdot65=131$.
The verifier compresses states from the top down. Two states can be
identified exactly when, against every partner and for either activity,
the parent classes already agree. A state with no possible continuation
can be deleted. This gives input alphabet sizes $1,2,4,12,56,228$.

### Carries

For two orientations let $\Delta s=s-s'$. Equality of the two formal
positive derivatives is equivalent to ternary carries $q_j$ satisfying
$$
 2q_{64}=\Delta s_{64},\qquad
 2q_l=\Delta s_l+q_j,\qquad 2q_r=\Delta s_r-q_j,\qquad
 q_a=0\quad(a\text{ odd}).
$$
In fact duplication writes $C_j=(C_l-C_r)/2$. Propagating the residual
coefficient downwards gives exactly these recurrences. The odd columns are
independent. Working back up from zero at the leaves gives integrality,
then working down from the root gives $|q_j|\le1$. The carries are unique.
The [BLS separation certificate](mca-derivative-pole.md#why-reduction-to-bls-preserves-distinctness)
makes formal equality equivalent to field equality. In particular both
root signs are permitted in this check, since their half-difference is
integral with absolute value at most one.

Summing over the edges gives
$$
 H_*=\Delta W/2=\sum_{j\ {\rm even}}(64+j/2)q_j\bmod256,
 \qquad \Delta P/2=\sum_{j\ {\rm even}}q_j\bmod2.
$$
The parity of $q_j$ is the difference between the inactivity bits at
block $j$. Inactive blocks have deviations $\pm1$, so each orientation
has even inactivity count along every path. Total inactivity has fixed
parity by the total size. Thus $\Delta P/2=0$ modulo two. Also $H_*$ is
even. Its odd weights occur precisely at the bottom blocks, and summing
path parities counts every higher block an even number of times.
The remaining filter is $H_*/2=0$ in $C_{128}$.

### A short Fourier transform

For a transform root $\xi$ of order 256 and a frequency $f\bmod128$,
each incoming carry contributes $\xi^{f(64+j/2)q_j}$.
Averaging the products over $f$ imposes the filter by orthogonality.
For each ordered pair of states let $A_j,B_j,\bar B_j$ be the sums
for incoming carries $0,1,-1$. Negating signs reverses the frequency.
At odd leaves only $A=1$ is allowed. At an internal block, enumerate
the two activities independently and apply the corresponding transitions
on the two copies of the state space. Before the incoming twist, the
allowed child products are

| Carry | Activities | Child product |
|---|---|---|
| 0 | 00 | $A_l A_r$ |
| 0 | 11 | $(2A_l+B_l+\bar B_l)(2A_r+B_r+\bar B_r)$ |
| 1 | 01 or 10 | $(A_l+B_l)(A_r+\bar B_r)$ |
| $-1$ | 01 or 10 | $(A_l+\bar B_l)(A_r+B_r)$ |

Here activity one means singleton occupancy. At carry one the two mixed
activities give transpose matrices, since exchanging and negating the two
orientations preserves their difference. The root is enumerated separately.

For clarity, the frequency reduction also works with two simultaneous
differences. An odd dilation $g$ permutes the tree, with
$gj=\sigma_j\pi(j)+256h_j$ for $1\le\pi(j)<128$, $\sigma_j=\pm1$.
It carries $q_j$ to $\sigma_j q_j$ at vertex $\pi(j)$ by duplication.
The transformed weight differs from $g$ times the original by $128F_j$
modulo 256, where
$$
 F_j=(g-1)/2+\lfloor gj/256\rfloor\bmod2.
$$
We have $F_j=F_l+F_r\bmod2$ at every block. This follows by summing
the floors, or by checking all 128 odd multipliers and 63 vertices.
Expanding to the bottom blocks therefore gives $\sum F_j q_j=0\bmod2$
by the path parities. Hence $H_*$ transforms by multiplication by $g$.
If the fixed root sign changes, negate all the transformed signs, which
just negates the frequency. Negation of all nonroot signs preserves the
fixed-root family and reverses $H_*$ since $q_{64}=0$.
Consequently the eight frequency representatives $0,1,2,4,8,16,32,64$
suffice, with weights one at zero and $64/f$ elsewhere.

The [Python verifier](../../../scripts/probes/probe_mca_phase_collisions.py)
generates the compressed tables. The
[C++ recurrence](../../../scripts/probes/probe_mca_phase_collisions.cpp)
contracts the two children for each frequency over prime fields. The
moduli are distinct primes below $2^{23}$, tested by trial division,
and the order of each transform root is checked. Each derivative fixes
at most one orientation per occupancy pattern by binary dominance.
Hence the two-pole pair count is at most twice $V$ times the number of
patterns. The CRT modulus exceeds that bound. For the nonroot products
each activity has at most 200 preimages of a state and
$5\cdot200^2\cdot2^{46}<2^{64}$. At the root the calculation reduces
the inner sums of at most 335 field elements before taking dot products,
including the variant below.
The verifier compares with direct mask enumeration and actual locator
evaluations for three sizes on the order-32 quotient.



## Moving the padding changes the answer

The restricted crossing above suggested that the limitation might
be intrinsic to the two poles. The following modification disproves
that extrapolation. It gives a half-rate BLS ceiling of
**520,091,245 errors**.

The roots of $H$ must lie outside every mask. One might expect any
inverse pair to cost the same fraction of the choices. But the total
and path sums pull in different directions. An empty block near the
top can be offset by several doubled blocks below it, increasing the
total size. A doubled block at the top does the opposite. Since 131
is above the central size, **an eighth root is more often absent
than its fourth-root parent**.

Keep either sign at the root, and require $\zeta^{32}\notin T$.
Put the $m-1$ padding roots above $\zeta^{32}$. All the old degree,
derivative and agreement calculations still apply. At the top block
the inactive choice now admits only occupancy zero. In the active case
require $s_{32}=-1$. In the latter case the two root signs compensate
for this lost choice. In the inactive case they are an outright gain
whenever the pattern admits the empty completion.

The automaton changes only at its final step before compression. This
gives input alphabet sizes $1,2,4,12,64,335$. At the root enumerate the
allowed triples $(s_{64},s_{32},s_{96})$ in each copy. Compute $q_{64}$
from the two root signs, then $q_{32},q_{96}$ by the carry equations.
The latter choose the two child matrices, with an overall twist
$\xi^{96f q_{64}}$. For the negative derivative swap 32 and 96 in
the restriction, using the sibling permutation.

The eight-frequency calculation applies to the **sum** of the two
pole counts. Odd dilations send index 32 to 32 or 96 up to sign and
permute the two restrictions. If the omitted sign changes, invert
every selected point. This negates all orientations and reverses the
phase difference, which does not affect the frequency sum since
swapping the two copies also reverses it. In particular the zero
frequency and the zero phase-difference counts are equal between the
two poles, by dilation by three. The independent transform checks give

| Statistic per pole | Eighth-root padding |
|---|---:|
| Distinct orientations $V'$ | 23131440265375767057820509590683571008 |
| Ordered pairs with equal derivative | 49462735721237172132963394142570823608 |
| Ordered pairs also in the same phase $Q'$ | 23232242296915428592444321248512446312 |

Thus some phase permits
$$
 S'=\left\lceil(3V'-Q')/512\right\rceil
 =90160309568773188634799233444410678
$$
pole-amplitude pairs. With 1710 groups of 2452 sites on each pole,
$1710\cdot2452\le m$, $3420(S')^2<p$, and
$$
 1710 S'=154174129362602152565506689189942259380
 >154095187621958656428822154526901524485.
$$
This proves failure at $124m+1-2452=520\,091\,245$ errors for every
coset and positive width. This does not contradict the first crossing
above. The initial masks and the allowed overlaps there use a different
fiber for padding.

The [norm argument](mca-derivative-pole.md#what-survives-without-the-bls-computation)
also applies with $S'$ formal pole-amplitude pairs. For
$2^{254}\le p<2^{256}$ and $2^{30}\mid p-1$, choose $w=\lfloor m/g\rfloor$
and $d=S'-\lfloor(2^{128}-1)/w\rfloor$. At most
$\lfloor4\binom{S'}2/(128d)\rfloor$ primes can lose at least $d$
amplitudes at every primitive root. Taking $g=1101$ gives failure
by **520,092,596** outside fewer than $2^{117}$ exceptional primes.
Taking $g=809$ gives **520,092,888** outside fewer than $2^{112}$.

## The third moment settles both overlap models

The average number of distinct values need not bound the largest phase.
First, keep the third term of inclusion-exclusion to control triple
coincidences. Second, bound the variation of **each moment separately**
across phases. The argument works with both choices of padding.

For a phase $\phi$ let $V_\phi,Q_\phi$ be the orientation and ordered
pair counts at one pole, and let $T_\phi$ count ordered triples of
**distinct** orientations in that phase with common derivative. If
$K_\phi$ counts distinct derivatives at that pole, then
$$
 3V_\phi-Q_\phi\le2K_\phi,\qquad
 6K_\phi+3Q_\phi\le9V_\phi+T_\phi.
$$
The second inequality has slack $(r-1)(r-2)(r-3)$ on a fiber of size
$r\ge1$. A calculation with three copies of the full occupancy states
would be costly. Here an asymmetric relaxation works.

### One exact copy and two parity tests

Keep the first orientation feasible. For the others allow every pattern
having even inactivity count on every path and in total. Retain the
root and omitted-point restrictions in all copies. Count formal
derivatives throughout. By separation every feasible field collision
is a formal one.

For each fiber of derivative and phase write $f$ for its feasible
multiplicity and $u$ for its relaxed multiplicity. Compute
$M_d=\sum f u^{d-1}$ for $d=1,2,3$. Then
$$
 T=\sum_\phi T_\phi=\sum f(f-1)(f-2)
 \le\sum f(u-1)(u-2)=M_3-3M_2+2M_1=:T_*.
$$
The distinction between the first and the other copies matters. For
eighth-root padding relaxing all three copies gives a looser estimate
than needed for the final budget.

For a tuple $x$ write $\partial x=(x_1-x_2,\ldots,x_1-x_d)$.
Possible carry vectors belong to $\mathcal Q_d=\partial\{0,1\}^d$,
of sizes one, three and seven respectively. The scalar bound on carries
applies also to differences of any two entries. Hence entries are ternary
and $+1,-1$ cannot occur together.

At block $j$ choose the vector $b$ of inactivity bits. Let $S_b$ be the
product of the sign sets, $\{0\}$ for an inactive entry and $\{\pm1\}$
for an active one. For frequency vector $a$ and signs $u_2,\ldots,u_d$,
use the recurrence below. The index $s$ is the compressed state of the
first orientation. The vector $t$ records common path parities for the
remaining copies. Write $b'=(b_2,\ldots,b_d)$, and let $J$ denote the
compressed transition given the two children and first inactivity bit.
$$
 \begin{aligned}
 D_j(s,q,t)={}&\xi^{(64+j/2)\langle a,q\rangle}
 \sum_{b,s_l,s_r:\ J(s_l,s_r,b_1)=s} u^{b'}\\
 &\cdot\left(\sum_{x\in S_b}D_l(s_l,(\partial x+q)/2,t\oplus b')\right)\\
 &\cdot\left(\sum_{y\in S_b}D_r(s_r,(\partial y-q)/2,t\oplus b')\right).
 \end{aligned}
$$
Reject child carries outside $\mathcal Q_d$, including nonintegral ones.
At odd leaves only the initial state with zero carry and parity has
weight one. At the root enumerate the sign at 64 and both child signs
in each copy, imposing the restriction at 32 in the shifted version.
Use root carry $\partial s_{64}/2$ where $s_{64}$ here denotes the
tuple of root signs. Require acceptance of the first state and zero
path parities for the remaining copies.

Average over the $2^{d-1}$ sign choices to enforce total parity and over
$a\in C_{128}^{d-1}$ to impose phase equality. Exchange the last two
copies for triples. For the original family all odd frequency dilations
apply, since one may negate all nonroot signs without changing the root.
With the shifted family use **only** dilations congruent to one modulo
eight, fixing the omitted point. This leaves 203 and 772 triple
frequency orbits respectively. A dilation by three exchanges the two
omitted-point restrictions 32 and 96. Thus the aggregated moment is the
same at both poles, and the calculation needs only one of them.

The reconstruction bound is $V\,2^{31(d-1)}$, using the corresponding
orientation count for each family. The 31 interior activities determine
all bottom activities by path parity. At fixed activity the derivative
determines the signs by binary dominance, including either possible
root sign. The [integer transform](../../../scripts/probes/probe_mca_phase_triples.cpp)
sums at most 100,000 products of residues below $2^{23}$ before
reduction. Child sums use at most eight residues. The grouped root
transitions sum at most 125 before reduction, so even those sums fit
in 32 bits.

| Count | Fourth-root padding | Eighth-root padding |
|---|---:|---:|
| $M_1$ | 21600716276571514192830512895918748608 | 23131440265375767057820509590683571008 |
| $M_2$ | 21736546380848311546408399690604353724 | 23280058243519899283754873112512093258 |
| $M_3$ | 22016931847248638632503539481490474940 | 23586497865735734959260251074527423902 |
| $T_*$ | 8725257846732378939366201514910984 | 9203665927571223636650918358286144 |

### Passing from all phases to a single one

Use coordinates $(W/2,(P+1)/2)$ in $C_{256}\times C_2$.
For each moment take a Fourier coefficient of the distribution of the
first orientation's phase. Fix activities and carries. These fix all
relative sign differences at each coordinate. There are two choices
only if all orientations are active there, the signs agree and the
coordinate is unrestricted. The two choices at such a coordinate $j$
contribute the absolute factor
$$
 2\left|\cos\frac{\pi(aj+128b)}{256}\right|
$$
for the character $(a,b)$. All other coordinates contribute one.

Crucially, phase equality, distinctness within the tuple, and original
feasibility depend only on the fixed data. Varying a free common sign
preserves all these conditions. Summing **within** each sign cube
before using the triangle inequality makes the relaxed upper bound
valid even for distinct triples.

Now drop the distinctness and phase constraints and replace feasibility
by path and total parity in **every** copy. Use the same recurrence
without a first-copy state, with parity coordinates in all copies and
no twists. Where two sign choices give the same child carry, replace
their multiplicity by the cosine bound at the **child** index.
At the root enumerate as before, taking the two choices of any free
common sign just once with this weight.

For $z$ the distance of $aj+128b$ to $256\mathbb Z$, concavity of sine
on $[0,\pi/4]$ gives
$$
 2\cos(\pi z/256)=2-4\sin^2(\pi z/512)
 \le 2-2(z/128)^2.
$$
Thus integer weights $16384-z^2$ at scale 8192 suffice. Average over
parity signs as before. Odd multiplication permutes the indices up to
sign and preserves the free-sign condition. It permutes the two
omitted-point restrictions up to simultaneous sign reversal, which
does not change absolute weights. Thus for the sum over poles it
suffices to use $a=0$ and powers of two through 128 at both $b$.
The sum over all nontrivial characters is equal for the two poles
by dilation by three. Divide the combined bound by two.

The [verifier](../../../scripts/probes/probe_mca_phase_triples.py)
gives the following bounds on the sums of nontrivial coefficients
in absolute value, per pole.

| Error | Fourth-root padding | Eighth-root padding |
|---|---:|---:|
| $E_1$ | 9034390606027376220946 | 2022158895309363707473 |
| $E_2$ | 12322741069222077212052400153 | 19444187609300430362663823024 |
| $E_3$ | 106763447319193290600420838741458 | 235760291517398379953267011531254 |

Fourier inversion gives $|512V_\phi-V|\le E_1$,
$|512Q_\phi-Q|\le E_2$, and $512T_\phi\le T_*+E_3$, using $V',Q'$
for the shifted variant. Apply the two moment inequalities above.

| Padding | Lower bound on $K_\phi$ | Upper bound on $K_\phi$ |
|---|---:|---:|
| Fourth root | 42094521227767550615370431010556751 | 42097396258767114614912533350218219 |
| Eighth root | 45080154765398123930898526594514963 | 45083227533264090948046736858154119 |

Both lower bounds support the translated attacks in **every** phase.
Inserting the upper bounds in the [overlap argument](mca-rigid-projections.md#combining-the-counts)
gives safety one agreement earlier. This proves the restricted crossings,
including arbitrary arrangements of both reserved fibers and the single
extra site above the padding point.

## Verification boundary


[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaPhaseCollisions.lean)
checks the image bounds through the third moment, pigeonholing the two
images together, and the numerical implications of the external counts.
The [transfer](../../../ArkLib/Research/ProximityGap/Frontier/McaProjectedList.lean)
and [mixed cut](../../../ArkLib/Research/ProximityGap/Frontier/McaMixedProjections.lean)
are separate Lean results. The lattice exclusion, mask construction,
recurrences, character bounds and rigidity argument are written proofs
with external checks. There is no end-to-end Lean proof of these
numerical endpoints. The unrestricted safety question remains open.

Run the checks from the repository root with

```sh
uv run --python 3.12 --with python-flint python scripts/probes/probe_mca_derivative_pole.py
uv run --python 3.12 --with python-flint python scripts/probes/probe_mca_rigid_projections.py
uv run --python 3.12 --with python-flint python scripts/probes/probe_mca_phase_collisions.py
uv run --python 3.12 --with python-flint python scripts/probes/probe_mca_phase_triples.py
```
