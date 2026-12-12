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

The [full phase calculation](mca-phase-collisions.md) allows every mask
of the chosen phase in condition 2 and gives first failure at 520,091,407
in that enlarged model. The derivation here keeps the smaller population
so that the geometric argument can be checked independently of that count.

## A restricted crossing with arbitrary received values

Use the BLS scalar field and the parameters, orientation constraints and
phase classes of [the derivative construction](mca-derivative-pole.md#building-the-projections).
Thus $Y=X^m$, $m=2^{22}$, $n=256m$, $k=128m$, $i=\zeta^{64}$, and $a$ is
one point above $i$. Let $Z$ consist of the other $m-1$ points above $i$
and let $H=\prod_{x\in Z}(X-x)$. The old set for a mask is
$$
 S_T=Z\cup\{x:Y(x)\in T\},\qquad t=|S_T|=132m-1.
$$
Fix any phase in which the combined projection size is at least
$S=62506624293440530117808311279234332$.

There is a specified collection of at most 86 masks in the phase, called
the initial masks below. Start with them and add masks of this phase,
in any order, until the sum of the two projected image sizes first
reaches $S$. The resulting collection $\mathcal P$ has combined size
between $S$ and $S+1$. The two conditions of the restricted problem are

1. Each received row has some degree-below-$k$ explanation on each
   initial $S_T$. The explanations may vary freely with the mask. It
   suffices to have two distinct folded challenges explained on each
   such $S_T$, by subtraction.
2. A counted witness has at least $k$ sites in common with **some**
   $S_T$ for $T\in\mathcal P$. It can include any other sites of the
   original grid, with no special rule at either pole or at $a$.

**The first failure in this model is exactly 520,091,997 errors.** In
particular the second condition only asks for $k$ out of $132m-1$ old
sites. The statement does not presume that arbitrary over-budget
families have either property. Establishing such a structural implication
or finding a different extremizer remains necessary for Grand MCA.

## A set of switches that determines the rows

Use inverse-pair indices $1,\ldots,127$ and keep the root choice $-i$.
Start with all singleton occupancies. For a switch indexed by $b$,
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
  in every phase.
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

Set $g=1701$. Among witnesses with $t+g$ hits, first count labels
with at least $g$ hits on the two poles including a nonzero second-row
hit there. The [mixed-projection argument](mca-mixed-projections.md)
applies to the arbitrary values at all pole sites. We may bound the
combined image size conservatively by $S+86$. Every other qualifying
label must hit $a$ and at least $g-1$ pole sites. To see this, if all
pole hits have zero second row the necessary nonzero hit can only be
at $a$.

## The last site

Write $c_T(\sigma)=Q_T(\sigma)$ for $\sigma=\pm1,i$. The value at $a$
is $H(a)c_T(i)$, with $H(a)\ne0$. Up to an invertible affine change of
coordinates $c_T(i)$ is the **nonzero product** $L_T(i)$, whereas each
pole amplitude is an affine function with nonzero slope of an
**additive** signed sum. Three bounds control the possibilities.

### How many occupancies?

Collapse each pair of siblings into a block. There are six levels,
with a common path occupancy six, and the sum of block occupancies is
65. Use the recurrence
$$
 P_{0,t}=[t=0],\qquad
 P_{h,t}=\sum_{e=0}^2 w_h(e)X^e V^{2[e=1]}P_{h-1,t-e}^2.
$$
With all weights one, $[X^{65} V^b]P_{6,6}=N_b$ counts patterns with
$b$ free orientations. The verifier gives $\sum_b N_b<2^{37}$.
On any fixed pattern each pole amplitude distinguishes all orientations
by dyadic dominance and the BLS certificate. Thus a hit at a pole site
with zero second row fixes at most $2^{37}$ masks. For each mask some
active hit must determine the label. Such labels cost at most
$(2m+1)^2 2^{37}$ including all choices of both sites.

### When the last site is active

For each fixed active pole site a hit there and at $a$ imposes a relation
$L_T(i)=\alpha C_T+\beta$ with $\alpha\ne0$ and $C_T$ the additive sum
for that pole. Within a fixed occupancy pattern, consider the $L$ masks
satisfying this relation in the chosen phase. Group them by any first
$j$ of their $b$ orientations. At least $L^2/2^j$ ordered pairs have equal
prefix. For such a pair, the signed difference of the remaining bits
determines both the ratio of the products and the difference of the
sums. Off the diagonal the latter is nonzero by separation. Therefore the
ratio is different from one, and these two data determine both sums,
hence both masks. The at most $3^{b-j}$ differences give
$$
 L^2/2^j\le L+3^{b-j}.
$$
The verifier uses the slightly looser bound
$\min_j(2^j+\lfloor\sqrt{2\cdot2^j3^{b-j}}\rfloor)$.
Summing against $N_b$ gives fewer than $2^{84}$ masks per site. There
are $2m$ choices of the active pole site.

### When the last site is inactive

Here the product $L_T(i)$ is fixed. In each singleton leaf block choose
the orientation of the smaller odd index $j<64$ to vary, fixing its
sibling and every other orientation. Reversing that bit multiplies the
product by
$$
 \psi_j=(i-\zeta^{-j})/(i-\zeta^j).
$$
The 32 such elements have distinct subset products over the BLS field.
The verifier projects them to a subgroup of order
$84328411438709905615902878627448385339158834613573$
by raising them to $(p-1)/q$ where $q$ is this order. It checks each
discrete logarithm by exponentiation and verifies the generator order.
The first logarithm is a unit modulo $q$, so its congruence kernel in
$\mathbb Z^{32}$ has index $q$. The supplied calculation checks a
reduced basis by membership and determinant. All exact squared
Gram–Schmidt lengths exceed 32. The last nonzero coefficient of any
integer basis combination therefore forces squared length above 32,
excluding a nonzero ternary relation.

Thus at most one choice of the varying bits works. Weight $w_1(1)=2$
and $w_h(1)=4$ for $h>1$, with the other weights one. The coefficient
of $X^{65}$ at $V=1$ now counts the remaining assignments. It is
less than $2^{96}$. Having already charged all labels with any inactive
pole hit, each remaining mask can serve at most $\lfloor2m/(g-1)\rfloor$
labels because the hits at active sites for different labels are disjoint.

## Combining the counts

With $b=\lfloor m/g\rfloor$ and $D$ the affine-line bound in the mixed
argument, the total is at most
$$
 1+b(S+86)+\left\lfloor\frac{2m^2+2m(m-bg)D}{g-1}\right\rfloor
 +(2m+1)^2 2^{37}+2m\,2^{84}+
 \left\lfloor\frac{2m}{g-1}\right\rfloor2^{96}.
$$
The verifier gives $154092618400863709604412179932636154843$,
below the BLS budget $154095187621958656428822154526901524485$.
At $g-1=1700$ the original translated groups supply failure within
this model. Indeed the initial masks all have joint representatives
on their old marks, and the subfamily supplies at least $S$ amplitudes
counted by pole. This proves the asserted adjacent crossing.

Run the [derivative verifier](../../../scripts/probes/probe_mca_derivative_pole.py)
and then

```sh
uv run --python 3.12 --with python-flint python scripts/probes/probe_mca_rigid_projections.py
```

The polynomial rigidity and the last-site calculation strengthen the
scope of the restricted converse. Neither the availability of the
initial masks nor the required overlap with the projected population
is known for arbitrary over-budget witnesses.
