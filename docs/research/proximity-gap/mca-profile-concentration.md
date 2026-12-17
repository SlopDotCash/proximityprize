# Two pole values determine the tree at high population

Take a family of 131-element sets of quotient points. Only
two facts will be prescribed about their locators. The products
at two opposite points are constant, and all sets omit a common
third point. At the BLS half-rate scale this already forces
every set to be balanced in the physical doubling tree. There
is no input pairing, abstract tree, collection of switches or even
a preferred orientation.

The idea is to pack **joint** profiles of the two products. For
one product the integer patterns left after projecting to a
profile form a lattice of rank 63. For two they have rank 32,
and 31 of those variables repeat in pairs. This makes a sharp
difference in the Gaussian sum. In the case of poles off the
grid there is an even simpler obstruction, since the two
products together detect all the occupancies.

## The result for locators

Let $p$ be the BLS scalar prime, $m=2^{22}$,
$B=\lfloor p/2^{128}\rfloor$ and
$N=\lceil B/3419\rceil=45070250839999607028026368682919429$.
Take $s^2\in\mu_{256}$, and at least $N$ distinct subsets $T$
of size 131 of $\mu_{256}$ such that

* $L_T(s)$ and $L_T(-s)$ are constant nonzero field elements,
  where $L_T$ is the monic locator of $T$,
* a single $\rho\in\mu_{256}$ distinct from both poles belongs
  to none of the sets.

Then $s\in\mu_{256}$. After dividing by $s$ the following hold.

1. Every occupancy vector has root digit one, equal siblings,
   and **sum seven on every path**. The masks have one common
   phase in the [two-pole construction](mca-phase-collisions.md).
2. The omitted point $\rho/s$ has order eight or sixteen. Both
   are possible at the level of distinct sets.
3. For the application to [constant-direction MCA](mca-moving-labels.md#a-constant-direction-forces-disjoint-groups)
   specified in Section 6 the order must be **eight**.

The result is a computer-assisted written proof. It removes
the input tree required by [the permutation argument](mca-permuted-axes.md).
The last step uses actual label incidences, so it can resolve
a choice that the number of distinct sets cannot resolve.

Normalize the sets by $s$ from now on, keeping the notation $T$.
The two evaluations are now at $1,-1$. The normalized grid is
either $\mu_{256}$ or the odd powers of a primitive 512th root.
All squared norms below are ordinary real sums of squares.

## 1. A uniform packing estimate

Consider any points of squared norm at most 128, in dimension at
most 129, with pairwise squared distances greater than 128. Any
ball of squared radius 63 contains at most 64 points, by summing
squared distances over pairs and using the variance identity.

For an integer $63\le j\le128$, consider the shell with squared
norms in $[j,j+1]$. Put $R=\sqrt{j+1}$. Embed in dimension 129
and choose a uniform unit vector $v$. Points of this shell making
angle of cosine at least $\sqrt{1-63/R^2}$ with $v$ belong to the
ball of squared radius 63 centered at $\sqrt{R^2-63}\,v$. Indeed
for length $r$ the excess squared distance over 63 is at most
$$
           (r-R)(r+R-2(R^2-63)/R)\le0 .
$$
The second factor is nonnegative since $rR\ge r^2\ge R^2-1$.

The cosine density on this sphere is proportional to
$(1-t^2)^{63}$. The normalizing integral is at most two, and
multiplying the integrand by $t$ on the positive cap gives a
lower bound for its integral. Thus each point belongs to the cap
with probability at least $(63/R^2)^{64}/256$. Averaging and
using the ball bound, the part of the weight
$\sum_x 2^{-\|x\|^2}$ at squared norms at least 63 is at most
$$
           \sum_{j=63}^{128}64\cdot256
                    ((j+1)/63)^{64}2^{-j}<2^{-37}.              \tag{1}
$$
All the scalar comparisons are in the
[integer replay](../../../scripts/probes/probe_mca_profile_concentration.py).

## 2. The two poles cannot both be outside the grid

In the odd coset put $\omega=7^{(p-1)/512}$, and let $x_j$ count
sites in the inverse pair $\omega^{\pm j}$, for odd $1\le j<256$.
Write $\ell_j=\log_7(1-\omega^j)$ and $q=(p-1)/512$. Taking
logarithms modulo $q$ forgets roots of unity. Exchanging the
poles sends $j$ to $256-j$. Thus for the difference $w$ of
two occupancy vectors, both
$$
              (\ell_j\pm\ell_{256-j})_{j<128}
                   \cdot(w_j\pm w_{256-j})_{j<128}
                          =0\bmod q
$$
hold, with consistent signs. The two kernel certificates below
exclude nonzero vectors of squared norm at most 256. If $w\ne0$,
at least one sum or difference vector is nonzero. Adding the
squared norms gives $2\|w\|^2>256$.

Consequently Section 1 applies to the centers $x-\mathbf1$.
At most one has squared norm below 32. For any occupancy, its
number of orientations is at most $2^{128-\|x-\mathbf1\|^2}$.
Thus all the other occupancies together contribute fewer than
$2^{128}(64\cdot2^{-32}+2^{-37})<2^{103}$ sets.

At most 124 orientations are free as binary choices in the
remaining occupancy. In fact there are at least three nonsingleton
pairs since the size is 131. With exactly three all three are
double, so the common omission fixes a singleton sign. Otherwise
there are at least five nonsingletons. As in the
[odd phase count](mca-permuted-axes.md#1-how-many-of-the-sparse-patterns-must-occur)
the evaluation at $-1$ fixes the sum of the reversed odd indices
modulo 512, giving at most $2^{124}/512+2^{68}$ sets. Including
the remainder still gives less than $N$.

## 3. Joint profiles when the poles are on the grid

Use the path matrix $A$ of the
[BLS profile test](mca-permuted-axes.md#2-an-arithmetic-input-and-a-sign-count)
and let $J$ exchange the siblings $j,128-j$ while fixing 64.
For the 127 inverse pairs of nonpoles put $x=c-\mathbf1$ with
$c$ the occupancies. The profile is $(Ax,AJx)$. A convenient
representative $v$ of the profile is the orthogonal projection of
$x$ off $D=\ker A\cap\ker AJ$.

Distinct profiles have representatives at squared distance
greater than 135. Indeed for the first component the logarithm
congruence and radius-135 certificate give this separation after
projection off $\ker A$. The other component gives the same
conclusion after the orthogonal sibling permutation. Either
projection has length at most the length projected off $D$.

The space $D$ has a concrete form. For a vector in it, subtract
the two path systems. The differences at siblings are opposite.
Comparing the two leaf paths with a common parent forces these
bottom differences to vanish. Continue upwards to see that
every sibling pair has equal entries. Conversely a symmetric
vector of zero path sums belongs to $D$. Collapse the 63
sibling pairs to blocks. The variables are the 63 block values
and one root, with one zero-sum constraint on each of 32 paths.
There are 32 free variables, the root and 31 interior blocks.
The squared norm counts each block twice and the root once.

### The cost of a single profile

For $E=\|v\|^2$, the total number of masks giving this profile,
even before phase or size restrictions, is at most
$$
                              2^{131-E}.                        \tag{2}
$$
Each vector $x$ gives at most $2^{127-\|x\|^2}$ orientations.
After extracting $2^{127-E}$ it remains to sum a Gaussian on a
translate of the integral kernel in $D$. Extend to all lattice
points in that translate. The 32 free coordinates just described
run independently over translates of the integers, with the leaf
blocks determined by the path equations.

Eliminate them from the bottom upwards. A leaf with incoming
path sum $t$ costs $2t^2$. If both child subtrees have remaining
cost $a$ times the incoming sum squared, the current block value
$y$ has total cost
$$
  2y^2+2a(t+y)^2
     = (2+2a)(y+at/(1+a))^2+\frac{2a}{1+a}t^2.
$$
Starting with $a=2$ retains $a\ge1$. This gives 16 coefficients
of six and 15 more of at least four. At the unpaired root the
coefficient is at least two. The one-dimensional sum at any
translate is bounded by $\theta(b)=\sum_{i\in\mathbb Z}2^{-bi^2}$.
Indeed [Poisson summation](https://math.mit.edu/classes/18.785/2021fa/LectureNotes17.pdf#page=3)
gives a Fourier series with positive Gaussian coefficients, largest
at the zero translate. The bound
$\theta(6)^{16}\theta(4)^{15}\theta(2)<16$ follows by summing
geometric tails from the second integer onward. This proves (2).

## 4. From concentration to exact equality

At most one profile has $E\le33$. By (1) and (2) the rest
supply fewer than $2^{131}(64\cdot2^{-33}+2^{-37})<2^{105}$
sets. Therefore that one profile must exist, and its mass
exceeds $2^{115}$. Thus $E<16$ by (2). The distance bound
forces every other profile to have squared norm greater than
58, because $\sqrt{16}+\sqrt{58}<\sqrt{135}$. Repeating the
tail estimate with 58 gives fewer than $2^{94}$ sets off
the dominant profile.

For a profile, the differences of sibling occupancies are
determined by subtracting two possible vectors and using the
description of $D$. Impose size 131 and the omitted site, but
temporarily forget the phases. Write $R$ for this unrestricted
orientation count **in the dominant profile**. We claim
$$
                            R>69.43\cdot 2^{118}.                \tag{3}
$$

Here are the two error estimates needed to pass to an individual
phase. At a fixed occupancy, Fourier inversion on
$C_{256}\times C_2$ gives main term $2^f/512$ for $f$ free signs.
The sum of absolute errors before dividing by 512 is bounded
for every free set by
$$
 S=\sum_{(a,b)\ne(0,0)}
     \prod_{j=1}^{127}
        \max(1,2|\cos(\pi(aj+128b)/256)|).
$$
This follows from the reversal multipliers at the two poles,
as in [the permutation proof](mca-permuted-axes.md#1-how-many-of-the-sparse-patterns-must-occur).
The verifier uses $S\le S_*<2^{69}$ where each factor is bounded
by $\max(1,2-y^2+y^4/12)$ with $y=(157/12800)$ times the
distance of $aj+128b$ from $256\mathbb Z$. This uses
$\pi>3.14$ and the alternating Taylor bound.

The number of occupancy vectors per profile is at most
$3U_6(0)$, where
$$
 U_0(t)=[t=0],\qquad U_i(t)=\sum_{a=-1}^1 U_{i-1}(t-a)^2,
 \qquad U_6(0)=2163685631571.
$$
Indeed fix the unpaired root, and choose one coordinate per sibling
block. The other coordinate differs by a fixed integer. The
six-level tree of chosen coordinates therefore has prescribed
path totals after translating the digits to $-1,0,1$ and adjusting
for the sibling differences. Ignore any additional restrictions.
For different targets on different leaves, the count is at most
the geometric mean of the constant-target counts at the leaves.
Induct by multiplying the two child bounds then applying Hölder
to the sum over the common root digit, with one factor per leaf.
The maximum is at zero, also checked by the recurrence.

We obtain $R\ge512(N-2^{94})-3U_6(0)S_*$. Using the exact rational
upper bound in the verifier gives (3). Even rounding $S_*$ up to
$2^{69}$ gives $R>69.42\cdot2^{118}$.

Now apply the [arbitrary-path envelopes](mca-all-pencils.md#counting-at-arbitrary-path-targets).
Their inputs are exactly the fixed sibling differences and fixed
symmetric path totals from the joint profile. They bound the
unrestricted count with an omission as follows.

| Possible dominant profile | Upper bound |
|---|---:|
| Any nonzero sibling difference | $209\cdot10^{35}$ |
| Equal siblings but some path total different from seven | $22024503564981021590000057315939037344$ |

Both violate (3). When siblings are equal, parity of 131 forces
the unpaired root to have occupancy one. Hence the dominant profile
has representative zero. Every competing representative would
have squared norm above 135. This is impossible since $x$ has
squared norm at most 127. **There are no exceptional masks.**

## 5. Two possible orders for the omission

The [omission counts](mca-permuted-axes.md#5-one-marginal-identifies-the-missing-root)
now exclude every order except eight and sixteen by (3).
Here we do not have an abstract indexing with which to exclude
order sixteen by the marginal argument. In fact both remaining
counts exceed $512N$. The [phase identities](mca-phase-collisions.md#three-levels-of-identification)
give at most 512 phases on each of these families, so at either
order some fixed phase supplies at least $N$ masks. This also
shows why counting masks alone stops one step short.

## 6. Passing back to actual labels

Suppose the noncentral witnesses come from the constant-direction
model with $2m+1$ exceptional sites. In the physical coordinate
$Y=X^m$ before normalizing by $s$, suppose the ordinary cores have
a common padding set $P$ of $m-1$ sites and 131 complete fibers
each. Suppose the union of the selected fibers across the family
consists of exactly 253 fibers, disjoint from the padding.
The messages after a common subtraction and
normalization have the form
$$
 F+c Z_P(X)\frac{L_{T_0}(Y)-L_T(Y)}{Y(Y^2-s^2)}
$$
with $c\ne0$ and the two nonzero pole values fixed. Here $Z_P$
is the padding locator. Assume at least one of the three omitted
sites is a nonpole. Require $2453$ supplementary hits per witness.
At each exceptional site assume the scalar message value there
determines at most one of the labels hitting it. This is exactly
what the nonzero group direction gives in
[the constant-direction model](mca-moving-labels.md#a-constant-direction-forces-disjoint-groups).
It is important that a site cannot supply simultaneous free hits
to multiple labels carrying one message.

With at most one central label, an overrun needs $B$ noncentral
labels. The supplemental hits for a fixed mask are disjoint, so
at most $\lfloor(2m+1)/2453\rfloor=3419$ labels use it. Hence
there are at least $N$ masks. Sections 1–5 apply. Since the pole
values are nonzero, the three exceptional quotient sites are
$s,-s,\rho$.

Suppose $\rho/s$ has order sixteen. At a pole the value of a
message is determined by the derivative of $L_T$ there. For the
fixed phase that derivative is determined by the orientation
vector, which forgets the distinction between an empty and a
double pair. The [orientation count](mca-all-pencils.md#when-all-deviations-on-paths-sum-to-zero)
for this omission, retaining each orientation once, is
$V=22181161480005053046035142497402080000$. At the remaining
fiber use all $C=23313226162131716706493202051994301248$ masks
before phase. With $D=2^{69}\cdot3U_6(0)$, the numbers per site
are bounded respectively by $\lfloor(V+D)/512\rfloor$ and
$\lfloor(C+D)/512\rfloor$. The first phase error applies after
forgetting empty versus double because every feasible activity
pattern admits every choice of its free signs, and the phase
depends only on those signs. There are no more activity patterns
than occupancy patterns.

At most $m$ exceptional sites can be over $\rho$. Count
label-site incidences and divide by 2453. The noncentral population
is at most
$$
 \left\lfloor
  \frac{(m+1)\lfloor(V+D)/512\rfloor+
               m\lfloor(C+D)/512\rfloor}{2453}
 \right\rfloor
 =151957947225708096761116800334285086800<B.
$$
Thus the only surviving omission in this model has order eight.
The placement of padding within the three exceptional fibers was
arbitrary. The [shifted product](mca-shifted-products.md) can
still matter in the order-eight case.

## Verification and scope

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaProfileConcentration.lean)
checks the sum and difference identity, quadratic elimination,
ball, cap and separation inequalities, and the two population
comparisons. The sphere averaging, projection geometry, Fourier
and lattice interpretations, and the deduction for MCA are written.
The finite checks include
[the packing and phase constants](../../../scripts/probes/probe_mca_profile_concentration.py)
and the existing [coefficient envelopes](../../../scripts/probes/probe_mca_all_pencils.py).
The latter use Python with `python-flint`.

The [radius-135 replay](mca-permuted-axes.md#checks) and the
following replay were run at the same downstream revision
`8756f5e9b3161aba4b1c185c3174f962105bf214`. Run this from
`scripts/probes` there with a C++17 compiler.

```sh
uv run --no-project --python 3.12 --with python-flint --with fpylll --with cysignals python -B - <<'PY'
from fourth_order_lists import quotient_escape as q
with q.TemporaryDirectory() as tmp:
    binary = q.compile_checker(q.PROBES / "probe_mu256_joint_transfer.cpp", tmp)
    logs = q.json.loads((q.PROBES / "bls_laurent_512.json").read_text())["logs"]
    q.field.field(logs)
    for sign in (1, -1):
        row = [logs[i] + sign * logs[127-i] for i in range(64)]
        basis = q.lattice.kernel_basis(row, (q.P - 1) // 512)
        q.exclude(binary, basis * basis.transpose(), 1, 256)
PY
```

For squared radius 256 the two runs visited 464,130 and 288,356
nodes respectively with no nonzero vector found. These
certificates concern this BLS prime. Neither the common quotient
nor a two-pole presentation follows here from arbitrary witnesses.
