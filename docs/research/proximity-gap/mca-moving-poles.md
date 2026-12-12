# Why moving both pole values is expensive

The [large example](mca-phase-collisions.md) holds the ordinary
interpolation problem fixed while a challenge chooses one of many
ways of extending a solution across two exceptional fibers. What
happens if the ordinary problem itself varies with the challenge?

In the two-pole setting below there is an obstruction. The product
of the two pole evaluations remembers much less than the full list
of roots. It has a description by 32 path sums on a binary tree.
As the challenge moves, that product has to follow a quadratic
equation. The equations that hold for every challenge need special
attention. They can describe either a linear family of explanations
or a family where the two linear factors are interchanged. Different
information survives in these two cases. In one case a derivative
is useful. In the other, just the parity of a root count on each
branch suffices.

## Result

Use the BLS scalar field $K$, $m=2^{22}$, $n=256m$, $k=128m$,
$Y=X^m$ and $D(Y)=Y(Y^2-1)$ on the subgroup of order $n$.
Write $p=|K|$ and $B=\lfloor p/2^{128}\rfloor$.
Choose any $a$ on the grid with $\rho=a^m\ne\pm1$.
Subtract any two codewords from the received rows, adjusting the
messages accordingly. Outside the two poles $Y=\pm1$, the puncture
$a$, and a set of at most $e$ other sites, assume that
$$
             u(x)+tv(x)=\frac{A_t(y)}{(x-a)D(y)},\qquad y=x^m,
$$
where $A_t=A_0+tA_1$ has degree at most 132 and $A_t(\rho)=0$.
No conditions are imposed on the other received values.
Let
$$
 \alpha(t)=[Y^{132}]A_t,\qquad v_0(t)=A_t(0),\qquad
 b(t)=A_t(1),\quad c(t)=A_t(-1).
$$
Assume the four linear forms in homogeneous challenge coordinates
have **rank two**. This test is intrinsic to the ordinary rational
presentation modulo quotient codewords. In fact a numerator vanishing
under all four tests has degree at most 131 and is divisible by $D$.
After division its degree is at most 128 and it vanishes at $\rho$,
so division by $X-a$ produces a codeword.

**Theorem.** At $132m+240+e$ agreements fewer than $B$ bad labels
admit a message $f$ of degree below $k$ for which, on each nonpole
fiber where $(X-a)f$ is nonconstant, the target value $A_t(y)/D(y)$
occurs at most 99,079 times. In particular this covers all messages
with $(X-a)f\in K[Y]$ and all messages with the exponents of $(X-a)f$
in residues $0$ through $99079$ modulo $m$. At the
[predecessor](mca-rigid-projections.md) of $132m+2452$ agreements
we may change up to **2,212 arbitrary ordinary observations**.
The proof charges labels using badness on the actual received pair,
even when all the original agreements are jointly explained.

The rank-one case includes the existing large example. The result
shows that within this class an overrun requires a single ordinary
direction modulo codewords. No hypothesis about an initial list of
masks, a phase or the location of the puncture among the nonpole
fibers is needed. Arbitrary ordinary words and arbitrary messages
still fall outside the conclusion.

## Reducing the challenge to a quadratic

The [fiber argument](mca-fiber-values.md#forcing-a-polynomial-in-the-quotient-coordinate)
applies to each label separately. In $(X-a)f$ every positive
residue coefficient has degree at most 127 in $Y$. If any is
nonzero, the hits after omitting the $e$ possible defects total
at most $127m+127\cdot99079+2m+1<132m+240$. Thus
$(X-a)f=F(Y)$ with $\deg F\le128$ and $F(\rho)=0$.

Put $E=A_t-DF$. Rank two prevents simultaneous vanishing of all
four tests, so $E$ is nonzero and has degree at most 132.
At least 131 distinct nonpole roots are needed, since 130 supply
at most $130m+1$ ordinary hits including the puncture. Take 131
of them including $\rho$, write $L$ for their monic locator and
$z$ for their product. We have
$$
      E=L(Y)(\alpha Y-v_0/z),\qquad
      bc=L(1)L(-1)\big((v_0/z)^2-\alpha^2\big).                \tag{1}
$$
The constant of $L$ is $-z$. These formulas still work if the
degree drops to 131 or if $E$ has a repeated root.

### Counting possible products

Let $\zeta=7^{(p-1)/256}$ and let $c_j$ count the roots of $L$
in $\{\zeta^j,\zeta^{-j}\}$ for $1\le j\le127$. For odd
$r=1,3,\ldots,63$, let $\mathcal P_r$ consist of the six indices
obtained from $2^h r$, $0\le h<6$, by folding modulo 128 under
inversion. Define
$$
       w_r=\sum_{j\in\mathcal P_r}(c_j+c_{128-j})+2c_{64}.
$$
For $h(x)=(1-x^2)(1-x^{-2})$ one has
$h(x^{-1})=h(x)$ and $h(x^2)=h(x)h(ix)$, $i=\zeta^{64}$.
Thus
$$
       \left(\frac{L(1)L(-1)}{z}\right)^2
        =(-1)^{131}\prod_{r\ {\rm odd},\,1\le r<64}h(\zeta^r)^{w_r}.
                                                               \tag{2}
$$
Indeed a root $x$ contributes $(x^2-1)^2/x^2=-h(x)$.
In the splitting step an even index $2j$ contributes to $j$ and
$64-j$. The two children of 64 coincide, explaining the factor two.
For each $z,w$ there are at most two possible products. This
argument only needs the splitting identity in the field.

There is a useful saving in counting $w$. At each vertex of the
depth-six tree the unshifted contribution ranges over $0,\ldots,4$.
Classify achievable leaf vectors modulo adding a common integer to
all leaves. Within one class the available shifts form an interval.
Initially one leaf gives one interval of width four. If two child
intervals have widths $u,v$, normalize their lower endpoints to
zero and slide the right interval by $j=-v,\ldots,u$.
Intersection gives width $\min(u,j+v)-\max(0,j)$. The new parent
increases the width by four. This counts every relative shift and
proves the interval assertion by induction. After five merges,
allow the final $2c_{64}$ shift by increasing every width once
more by four. Summing the resulting lengths gives the upper bound
$$
              P=2155615762788610795634894015020657<2^{111}.
$$
Consequently the nonidentical equations in (1) account for at most
$4\cdot256 P$ labels by the quadratic root bound.

## When the equation holds identically

In this section treat $\alpha,v_0,b,c$ as homogeneous linear forms
on a two-dimensional space. For a chosen locator both $L(1)$
and $L(-1)$ are nonzero. We split according to which factors in
(1) vanish identically.

### A canceled pole

Suppose $b$ vanishes identically. At a label with a witness, the
factor $\alpha Y-v_0/z$ must vanish at $Y=1$. In the identity
case it therefore equals $\alpha(Y-1)$ as a family, since its
value at 1 vanishes and $\alpha,v_0$ are proportional. A common
zero of $\alpha,v_0$ cannot give a witness by the factorization
of $E$. Thus $\alpha\ne0$ at the label, $v_0=z\alpha$ and $z$
is fixed. Rank two forces $c$ independent of $\alpha$. The case
of both poles identically zero has no witnesses, since $E$ would
need 133 roots.

Normalize by $\alpha$, using $s=c/\alpha$ as injective challenge
coordinate. Then $L(-1)=-s/2$. As only 131 ordinary roots are
available, at least 240 hits on the canceled pole are necessary
even if the other pole agrees everywhere. Here we count at most
$131m$ ordinary hits outside the defect set since the chosen roots
include $\rho$. Differentiating $E=A_t-DF$ at 1 gives
$$
        L(1)=(A_t'(1)-D'(1)F(1))/\alpha .
$$
At each hit, $F(1)=(x-a)(u(x)+tv(x))$, so this is a prescribed
affine function of $s$. Group identical functions. Fewer than
$m^2$ labels meet two distinct functions, by charging one pair
of sites. Every other label meets a group of size at least 240.
There are at most $\lfloor m/240\rfloor$ such groups.

For each group, $L(1)L(-1)$ is the product of its affine function
and $-s/2$. It cannot be identically equal to a nonzero constant.
Thus for this fixed $z$ there are at most $4P$ labels per group
by (2). If $c$ is identically zero, exchange the poles, using
$\alpha(Y+1)$ in place of the linear factor.
The same count follows.

### Two nonzero pole forms

If $\alpha,v_0$ were dependent, the right side of (1) would be
a constant times a square. Both $b,c$ would be multiples of that
same form, contradicting rank two. Thus $\alpha,v_0$ are independent.
The two factors $\alpha-v_0/z$ and $-\alpha-v_0/z$ are independent
as well. Unique factorization in the two challenge coordinates
matches them with $b,c$ up to scalars. There are at most two
possible $z$, corresponding to the two matchings. We can discard
at most 256 labels where the remaining linear factor has any
grid root, since $v_0/\alpha$ is injective and $z$ is a grid
element. This includes zeros of the nonzero pole forms that
could be used in the matching.

If the factors are **crossed**, $b$ is proportional to
$-\alpha-v_0/z$. Then $L(1)=b/(\alpha-v_0/z)$ is injective
in the challenge. By (1) the product $L(1)L(-1)$ is fixed.
The arithmetic lemma below implies that $w$ is fixed.
Write $\delta_j=c_j-c_{128-j}$ for $1\le j<64$. The 31 even
indices have at most five choices each. The parity of each odd
$\delta_r$ is then determined by $w_r$ and the even indices,
leaving at most three choices. At fixed $\delta$ the ratio
$L(1)/L(-1)$ is fixed up to a fourth root of unity. Indeed a root
$\zeta^j$ contributes $-(1-\zeta^j)/(1+\zeta^j)$, inversion
changes the sign, the sibling replaces the factor by its inverse
up to sign, and the central pair contributes fourth roots.
The parity of $c_{64}$ is fixed by $131-\sum\delta_j$ modulo
two, so even the central contribution is fixed up to sign.
Together with the product this leaves at most four possibilities
for $L(1)$, giving at most $4\cdot5^{31}3^{32}$ labels.

If the factors are **aligned**, both $L(1)$ and $L(-1)$ are fixed.
The arithmetic lemma gives at most $2^{120}$ such locators.
For each, (1) fixes $E$ linearly in the homogeneous challenge
coordinates and hence gives an affine family of messages.
Indeed $A_t-E$ vanishes identically at $0,\pm1$ by the aligned
identities and at $\rho$ since $L(\rho)=0$. Division by $D$
and then by $X-a$ yields the claimed family of degree below $k$.


For a fixed locator call a site active if the explanation and
the received combination there differ as affine functions of the
challenge. Each such site can supply at most one hit over the
whole line. There are at least $m+240$ pole hits, since the
remaining linear factor has no grid root. Labels using $m/2$ or
more active pole hits cost at most four per locator. For all
others more than $m/4$ hits at one pole must be identities.

At a pole $\sigma$ an identity requires
$$
 D'(\sigma)(x-a)(u(x)+tv(x))=
 A_t'(\sigma)-\alpha L(\sigma)
            -(\alpha\sigma-v_0/z)L'(\sigma).
$$
The coefficient of $L'(\sigma)$ is not identically zero.
Thus each site can permit at most one derivative value for an
identity. At most eight derivative values on the two poles
together can each permit more than $m/4$ identities. Each gives
at most $2^{85}$ locators by the lemma. For these charge at most
$n$ labels per locator. **This last step uses actual badness.**
If every hit were an identity, the two coefficients of the affine
message would be a joint explanation on the whole hit set.
A nonidentity hit can be at a defect or at the puncture. The
charge includes those sites.

Counting the two matchings conservatively, the total in the case
of two nonzero pole forms is at most
$$
   4\cdot256P+
   2\left(4\cdot5^{31}3^{32}+4\cdot2^{120}
                        +8\cdot 2^{85}n\right)+260 < B .
$$
With a canceled pole the corresponding upper bound is
$$
             4\cdot256P+m^2+4P\lfloor m/240\rfloor+4 < B .
$$
This completes the reduction to the following arithmetic statements.

## Arithmetic lemma for arbitrary simple locators

For simple degree-131 locators supported on the nonpole grid over
BLS the following statements hold.

1. A fixed product $L(1)L(-1)$ determines the **integer** vector $w$.
2. With both pole values fixed there are at most $2^{120}$ locators.
3. If additionally a derivative is fixed at either pole there are
   at most $2^{85}$ locators.

### Lifting the product

Comparing two products gives a relation modulo $\mu_{128}$ on
the 32 primitive chords $1-\zeta^{2r}$, with exponent vector
$w-w'$. This is the unsquared comparison of
[fiber values](mca-fiber-values.md#recovering-the-tree-from-the-two-products).
Write $T$ for the matrix whose rows are the indicators of the
six-element paths in the 63 blocks, augmented by a last column
of twos. Then $w-w'=Tu$ where the first 63 entries of $u$ have
absolute value at most four and the last at most two. Consequently
$$
        (w-w')^\top(TT^\top)^{-1}(w-w')\le63\cdot16+4=1012 .
$$
The odd columns of $T$ give full row rank, and the quadratic form
is the squared norm of the minimum-norm preimage. Using the
[order-128 log basis](../../../scripts/probes/mca_fiber_value_bases.json)
the [verifier](../../../scripts/probes/probe_mca_moving_poles.py)
enumerates the closed ellipsoid in exact rational arithmetic.
Only zero occurs. This proves the first statement for arbitrary
occupancies without assuming the reference is balanced.

### Controlling finite-field coincidences

Now fix both pole values. The possible integer vectors $\delta$
lie in a single translate of the [parity-constrained log lattice](mca-fiber-values.md#arithmetic-certificates)
$\Lambda$ of rank 63. Indeed the path parities are determined by
$w$ as above, and the ratio comparison fixes the product of
$(i(1-\zeta^j)/(1+\zeta^j))^{\delta_j}$ up to sign. Here
$\sum\delta_j+c_{64}$ has fixed parity. The exact check excludes
nonzero lattice vectors of squared length at most 257.
There is at most one $\delta$ with $\|\delta\|^2\le64$ by the
triangle inequality.

A separate use of the same basis bounds all the other classes
together. Let $\ell_j$ be its squared Gram–Schmidt lengths. Then
$$
 \sup_x \sum_{v\in\Lambda+x}2^{-\|v\|^2/8}
 \le\prod_j\left(1+\frac{2}{2^{\lfloor\ell_j/8\rfloor}-1}\right)<4.
                                                               \tag{3}
$$
In the orthogonal coordinates sum first over the first basis
coefficient, keeping all later coefficients fixed. Its offset is
arbitrary. A periodized Gaussian has maximum at zero because its
Fourier coefficients are nonnegative, by the Gaussian integral.
The sum at zero is bounded by the displayed geometric series
using $k^2\ge |k|$. Repeat in order. The product bound uses rational
arithmetic with the rounded lengths.

Each $\|\delta\|^2\le252$. Thus by (3) fewer than $4\cdot2^{32}$
classes occur. Given $\delta$, choose $c_{64}$ in at most two ways
by parity and each even block occupancy in at most three ways.
The odd block sums follow from $w$ and their differences are
already known. This leaves at most $2\cdot3^{31}$ occupancy patterns.
At fixed occupancy the [derivative certificate](mca-derivative-pole.md)
gives injectivity of the orientation signs. Its half-differences
are integral in this use, including zero at unchanged nodes.
The largest different binary digit on an affected path separates
the formal values. This proves the third bound since
$4\cdot2^{32}\cdot2\cdot3^{31}<2^{85}$.

### Counting all orientations efficiently

For a block $(c_j,c_{128-j})$ put $d=(c_j+c_{128-j}-2)/2$.
Count it with an indeterminate $z^d$ in both the total and each
descendant path. The local orientation enumerators at imbalance
magnitude zero, one and two are, respectively,
$$
      F=4+z+z^{-1},\qquad G=2(z^{1/2}+z^{-1/2}),\qquad 1 .
$$
The half-powers can equivalently be handled by doubling all
exponents. The target coefficient of the product specifies the
path sums and total degree. For the 63 balanced factors the
central coefficient, with all path and total exponents zero, is
$$
             C=106673471897867527514560635575389998208.
$$
The computation starts with one empty tree of uniform path sum
and total $(0,0)$. Two children with equal uniform path sums
$u$ and totals $v,v'$ contribute to $(u+d,v+v'+d)$ with weights
$1,4,1$ for $d=-1,0,1$. Six levels give $C$ at $(0,0)$.

For a fixed $\delta$ the number of masks with the path and degree
constraints, before imposing any sign phase, is at most
$$
                      2C\,2^{-\|\delta\|^2/2}.
$$
Replace every magnitude-two factor by $F/4$ coefficientwise.
On the unit circle $F\ge0$ and $|G|\le F/\sqrt2$, the latter
by $4|x|\le (2+4x^2)/\sqrt2$ for $x=\cos(\arg(z)/2)$.
Fourier inversion on all path and total variables now bounds any
coefficient by the central one with these penalties. The factor
two counts the central inverse pair, allowing two orientations at
occupancy one or the two even choices. Combining this estimate with
(3) bounds the total contribution from $\|\delta\|^2>64$ by
$8C/2^{24}$.

For the one remaining class use the sign phase. Given the
occupancies, let $J$ be the singleton indices. The prescribed
values at $1,-1$ determine the number of negative signs modulo two
and their index sum modulo 256. For any nontrivial character
$(a,b)$ on $\mathbb Z/256\times\mathbb Z/2$ the magnitude of its
transform on all orientations is
$$
         \prod_{j\in J} 2\left|\cos\big(\pi(aj+128b)/256\big)\right|
                      \ \le\ 2^{64}.
$$
For $a=0$ the bound is immediate. Otherwise replace each factor
by its maximum with one and extend to all indices modulo 256.
The enlarged product bounds the square of the original by
reflection. Translation by a solution of $ah=128\bmod256$
interchanges the absolute cosine and sine. The cycles have even
length, so the factors pair off with product at most two per pair.
Fourier inversion gives at most $2^{|J|}/512+2^{64}$ orientations.
The total over all classes is at most
$$
            2C/512+2^{64}\cdot2\cdot3^{31}+8C/2^{24}<2^{120}.
$$
This proves the second assertion.

## Verification

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaMovingPoles.lean)
checks chord duplication, the normalized square identity, the
elimination identity for a given linear factor, the quadratic
root count and both final budget inequalities from their stated
inputs. The path count, lattice exclusions, central coefficient,
theta bound and integer estimates have an
[exact verifier](../../../scripts/probes/probe_mca_moving_poles.py).
Run it with

```sh
uv run --python 3.12 --with python-flint python scripts/probes/probe_mca_moving_poles.py
```

The interpolation reduction, coefficient estimates, degeneracy
analysis and their passage to an MCA bound are written proofs.
This is a sufficient condition for safety on the specified class.
It does not determine the Grand MCA threshold.
