# When overlap forces the two-derivative construction

There is a way to recognize the [two-derivative witness](mca-derivative-pole.md)
without specifying either received row, either pole assignment, any message,
or any challenge values. It uses at most **86 prescribed sets of sites**.
The recognition step works by interpolation on overlaps of exactly $k-1$
points. There is one site which those overlaps cannot control. We account
for it separately, because a single free site can matter at an adjacent
crossing.

This is a written result with an [arithmetic verifier](../../../scripts/probes/probe_mca_rigid_projections.py).
It uses the previously checked BLS separation certificate. The recognition
and last-site arguments do not yet have Lean proofs.

## A restricted crossing with arbitrary received values

Use the BLS scalar field and the phase classes of the
[derivative construction](mca-derivative-pole.md#building-the-projections)
and its [eighth-root variant](mca-phase-collisions.md#moving-the-padding-changes-the-answer).
Thus $Y=X^m$, $m=2^{22}$, $n=256m$, $k=128m$ and $\zeta$ has order 256.
Choose a padding value $\rho$ according to one of the following rules.

| $\rho$ | Mask constraint in addition to the size, sibling and path conditions | First failure in this model |
|---|---|---:|
| $\zeta^{64}=i$ | Keep $-i$ and omit $i$ | 520,091,407 |
| $\zeta^{32}$ | Keep either sign of $i$ and omit $\zeta^{32}$ | 520,091,245 |

Fix **any** phase. Let $a$ be one point above $\rho$, let $Z$ consist of
the other $m-1$ points there and let $H=\prod_{x\in Z}(X-x)$. Write
$$
 S_T=Z\cup\{x:Y(x)\in T\},\qquad t=|S_T|=132m-1.
$$
There is a specified collection of at most 86 masks in the phase, called
the initial masks below. The two conditions of the restricted problem are

1. Each received row has some degree-below-$k$ explanation on each
   initial $S_T$. The explanations may vary freely with the mask. It
   suffices to have two distinct folded challenges explained on each
   such $S_T$, by subtraction.
2. A counted witness has at least $k$ sites in common with **some**
   $S_T$ in the chosen phase. It can include any other sites of the
   original grid, with no special rule at either pole or at $a$.

The first failures in the table hold for every phase separately. The
second condition only asks for $k$ out of $132m-1$ old sites. The
statement does not presume that arbitrary over-budget families have
either property. In fact the second construction excludes the first
model as a universal description of all extremizers.


## A set of switches that determines the rows

Use inverse-pair indices $1,\ldots,127$. Start with all singleton
occupancies. At the padding index (64 or 32) keep the negative
orientation. Every other singleton, including 64 for eighth-root
padding, is free. For a switch indexed by $b$,
empty the pairs at $2b,128-2b$ and double their four children
$b,128-b,64-b,64+b$. Each affected path loses one and gains one, and
the mask size increases by two. Use the two switches $b=1,3$. The result
has size 131, with 114 free orientations and four missing inverse pairs.

We will need three elementary finite facts. The verifier works on indices
only. Reversing the subset $U$ from the positive orientations changes
the three locator values by
$$
 (\zeta^{-2h},(-1)^l\zeta^{-h},\zeta^{-h}),\qquad
 h=\sum_{j\in U}j\bmod256,\quad l=|U|\bmod2.
$$
These are 512 distinct multipliers. Since the whole family has at most
512 phases, any orientation pattern reaching all multipliers realizes
every phase.

* For switches $1,3$, keeping one reversing subset per residue and parity
  in increasing index order reaches all 512. Choose the resulting base
  mask $T_0$ of the required phase.
* Mark the 76th free index in increasing order. For every other free
  index one can find a set of four distinct free indices containing
  the two specified indices whose **selected signed exponents** sum to
  zero modulo 256. Reversing each such set preserves the phase.
  The verifier indexes complementary pairs by their sum. Taking the first
  admissible pair for each request gives at most 81 distinct neighbors
  for fourth-root padding and 80 for eighth-root padding in every phase.
* For switches $1,5$ one can still reach all phases while fixing the
  orientations at $6,122$ arbitrarily. For switches $3,5$ the analogous
  statement holds at $2,126$. In each case take two masks of the required
  phase, one with both fixed indices positive and one with both negative.

These are the initial masks, consisting of the base, the neighbors and
the four final masks. Write
$$
 \Delta(Y)=Y(Y^2-1),\quad
 W=H L_{T_0}(Y)/\Delta(Y),\quad
 F_T=H(L_{T_0}(Y)-L_T(Y))/\Delta(Y).
$$
Here $W$ is defined on all nonpole sites and $F_T$ is a polynomial
of degree below $k$. It fits $W$ on $S_T$. For either received row
subtract the polynomial $P$ explaining it on the base. For a neighbor
$T$ the prescribed intersection with the base has
$(131-4)m+m-1=k-1$ sites. Thus the new representative after subtraction
is a multiple of the nonzero $F_T$, which vanishes on those same sites.

The neighbors all reverse the marked index. On its newly included fiber
their $F_T$ all equal the same nonzero $W$. Consequently **one scalar
$c$ works for all those representatives**. This determines the row to
be $P+cW$ on every old site except the four missing inverse pairs and
$a$. Each final mask with switches $1,5$ has only two unknown fibers,
one each from the pairs $6,122$. The other two missing pairs are
omitted. The already determined $t-2m\ge k$ sites force the representative
$P+cF_T$ throughout that mask. Using both orientations fills both
missing pairs. The last two masks fill the pairs $2,126$ in the same way.

Thus each row has the form $P_j+c_j W$ everywhere except the two pole
fibers and $a$. This conclusion used no denominator bound. It forces the
joint representatives $P_j+c_j F_T$ on **every** mask of the phase.

## Which sites can be bad?

If both constants vanish, every eligible message equals $P_0+zP_1$ by
interpolation on its $k$ old hits. Each bad witness needs some disagreement
with the joint pair, which determines the challenge uniquely there.
There are only $2m+1$ available exceptional sites.

Otherwise subtract the two codewords and apply an invertible linear
combination to the rows to obtain $(W,0)$ on the determined sites.
This changes the challenge projectively, with at most one original label
sent to infinity. It preserves simultaneous interpolation and folded
agreement after rescaling the message. For any remaining challenge
the $k$ hits force its entire polynomial to be $F_T$.
It has exactly the $t$ old hits on the determined region. The second
row vanishes throughout that region. A bad witness must use at least
one hit where the second row is nonzero.

For the remainder take $g=2291$ or $2453$, respectively. We bound
the number of labels with at least $t+g$ hits. Such labels must hit
at least $g-1$ sites on the two poles, since only $a$ remains available
elsewhere. Call a site active if its second row is nonzero.


## The last site

Write $c_T(\sigma)=Q_T(\sigma)$ for $\sigma=\pm1,\rho$. The value at $a$
is $H(a)c_T(\rho)$, with $H(a)\ne0$. Up to an invertible affine change of
coordinates $c_T(\rho)$ is the **nonzero product** $L_T(\rho)$, whereas each
pole amplitude is an affine function with nonzero slope of an
**additive** signed sum. Three bounds control the possibilities.

### How many occupancies?

Collapse each pair of siblings into a block. There are six levels,
with a common path occupancy six, and the sum of block occupancies is
65. Use the recurrence
$$
 P_{0,t}=[t=0],\qquad
 P_{h,t}=\sum_{e=0}^2 X^e V^{2[e=1]}P_{h-1,t-e}^2.
$$
The coefficient $[X^{65} V^b]P_{6,6}=N_b$ counts patterns with
$b$ nonroot singleton orientations. Allow up to $b+1$ free signs to
include the root. The verifier gives $\sum_b N_b<2^{37}$.
On any fixed pattern each pole amplitude distinguishes all orientations
by dyadic dominance and the BLS certificate. Thus a hit at a pole site
with zero second row fixes at most $2^{37}$ masks. For each mask some
active hit must determine the label. For a fixed inactive pole site
this costs at most $(2m+1)2^{37}$ labels.

### When the last site is active

For each fixed active pole site a hit there and at $a$ imposes a relation
$L_T(\rho)=\alpha C_T+\beta$ with $\alpha\ne0$ and $C_T$ the additive sum
for that pole. Within a fixed occupancy pattern, consider the $L$ masks
satisfying this relation in the chosen phase. Group them by any first
$j$ of their $b+1$ orientations, allowing dummy fixed bits. At least $L^2/2^j$ ordered pairs have equal
prefix. For such a pair, the signed difference of the remaining bits
determines both the ratio of the products and the difference of the
sums. Off the diagonal the latter is nonzero by separation. Therefore the
ratio is different from one, and these two data determine both sums,
hence both masks. The at most $3^{b+1-j}$ differences give
$$
 L^2/2^j\le L+3^{b+1-j}.
$$
The verifier uses the slightly looser bound
$\min_j(2^j+\lfloor\sqrt{2\cdot2^j3^{b+1-j}}\rfloor)$.
Summing against $N_b$ gives fewer than $2^{86}$ masks per site.

### When the last site is inactive

Here the product $L_T(\rho)$ is fixed. In each singleton leaf block
whose smaller index belongs to $J=\{1,3,\ldots,31\}$, allow just that
orientation to vary. Reversing bit $j$ from positive to negative multiplies
the product by $(\rho-\zeta^{-j})/(\rho-\zeta^j)$. Direct multiplication
in the BLS field verifies $2^{16}$ distinct subset products for either
choice of $\rho$. Thus at most one assignment to these bits works.

Count assignments to the remaining bits by the same occupancy recurrence,
giving a singleton block weight four except at the marked leaves, where
it has weight two. In the shifted construction allow only top occupancies
zero and one, with weights one and two respectively, then multiply the
answer by two for the root signs. The bounds for the two padding choices
are respectively $800158929354444027898736747798400$ and
$835845504891098748846423010792704$. Both are below $2^{110}$.

## Combining the counts

Let $K$ be a common upper bound for either pole's projection size in the
chosen phase, from the [moment calculation](mca-phase-collisions.md).
Group the active sites on each pole by identical affine challenge
function of the pole amplitude. Write $w=\lfloor m/g\rfloor$, $r=m-wg$
and let $b_\sigma$ count groups of size at least $g$ at pole $\sigma$.
Set $b=b_++b_-$ and $d=2w-b$.

* Remove labels that hit any such full group. They cost at most $bK$.
  At most $2r+gd$ sites remain on the poles.
* If all pole hits of a remaining witness belong to a single active
  group, that group has exactly $g-1$ sites and the label also hits $a$.
  Fix one site of the group. The bounds just proved allow at most
  $2^{110}$ labels per group, since each mask determines the label at
  that site. There are at most $2(w-b_\sigma)$ such groups at a pole.
  In fact $r<g-1$, and for $d_\sigma=w-b_\sigma$ the remaining capacity
  $r+gd_\sigma$ is less than $(2d_\sigma+1)(g-1)$. Thus this case costs
  at most $2^{111}d$ labels.
* Otherwise there are at least $g-2$ pairs of pole hits lying in different
  groups, treating inactive sites as separate singletons. Take the cut
  from any one occupied group to the rest. The
  [mixed-line argument](mca-mixed-projections.md) bounds the cost per
  pair by $D=2003302677179528193446423423$ if either site is active.
  The only change for the shifted family is a factor two for the root
  sign in the constant-difference direction, and $2\cdot5^{16}3^{31}<D$.
  Two inactive sites also cost less than $D$ by the fixed inactive-site
  bound above. Thus this case costs at most $(2r+gd)^2D/(g-2)$.

Include the possible exceptional projective label. Since $2r+gd\le2m$,
$(2r+gd)^2\le4r^2+4mgd$. For both rows of the table below,
$(g-2)(K-2^{111})>4mgD$, so the bound is maximized at $d=0$.
The total is at most $1+2wK+\lfloor4r^2D/(g-2)\rfloor$.

| $g$ | $w$ | $r$ | Upper bound on qualifying labels |
|---:|---:|---:|---:|
| 2291 | 1830 | 1774 | 154076481324205640517125732994252050455 |
| 2453 | 1709 | 2127 | 154094486499720306443519146480924600486 |

Both counts are below the BLS budget
$154095187621958656428822154526901524485$.
At $g-1$ the lower bounds on each phase's projection sizes give failure
by the translated groups. All initial masks have joint representatives
on their old marks. This proves the two asserted adjacent crossings.

Run `python3 scripts/probes/probe_mca_rigid_projections.py` alongside
the [phase and separation checks](mca-phase-collisions.md#verification-boundary).
The existence of the prescribed initial interpolants and the required
overlap are additional hypotheses. Neither follows from the current
argument for arbitrary over-budget families.
