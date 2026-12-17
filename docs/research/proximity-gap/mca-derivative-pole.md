# Reading a list through two derivatives

At length $2^{30}$ and half rate, over the BLS12-381 scalar prime, I obtain
a single received pair with more than $\lfloor p/2^{128}\rfloor$ bad challenges
at **520,091,997 errors**. The result applies to every multiplicative coset
and every positive width. The argument below includes a computer-assisted
separation proof. It gives an upper bound on first failure. Determining
the crossing also requires a universal safety bound. The
[mixed-pole converse](mca-mixed-projections.md) proves safety one step
earlier for the prescribed projected population, allowing arbitrary
received values and mixed agreements at the two reserved fibers.
The [phase-sensitive count](mca-phase-collisions.md) strengthens this
ceiling and computes the restricted crossing when all the masks are allowed.

## Why look at a removable singularity?

There are two ways in which a large list can be useful. The
[padded transfer](padded-deep-mca.md) evaluates the list at an auxiliary
point, then uses the scalar to cancel that evaluation. Distinct evaluations
give distinct challenges. This is attractive when the list already exceeds
the budget. A list of $2^{114}$ words falls short by a factor of thousands.

Consider instead the following question. If the folded message has already
been determined by its old agreements, how many more challenges could
select that *same polynomial*? Where the second row is zero, the challenge
is invisible. On a spare group of sites, we can arrange the second row so
that exactly one challenge works. Every additional group can make a fresh
offer to the whole list. The messages must have a common shape on all those
sites, with a different amplitude for each member.

Power fibers give the shape for free. But on a fiber where the messages
are known to agree with one another, how can they possibly separate?
The idea is to start with several **equal values**, divide out their common
zeros after subtracting a reference polynomial, and read the **first
derivative** at one of the canceled points. The masks used below have
equal products at that point. Differentiation converts the product into a
signed sum. On a dyadic group the sum has a binary expansion along each
path of an inverse-pair tree. This explains both why the derivative can
carry so much information and precisely what can go wrong in a finite field.

This uses the same reciprocal pairs as the
[two-anchor construction](padded-deep-mca.md#a-second-anchor-at-half-rate).
That argument allocates different parts of a fiber to different values
of a center. Here each part accepts *all* the projected values at distinct
challenges. This distinction is the reason to count projections explicitly.
I have not established a historical priority claim.

## Reusing a list

Let $R$ be a region of the grid, with $w$ disjoint groups of $g>0$ sites
inside it. Suppose $K$ distinct $c$ in the field index polynomials $F_c$
of degree below $k$. Each agrees with the same $u$ on $t\ge k$ marked
sites outside $R$. The marks may depend on $c$. On $R$ suppose
$$
 F_c(x)=A(x)+H(x)c,\qquad H(x)\ne0.
$$
If $wK^2<q$, one received pair has at least $wK$ bad labels at $n-t-g$
errors. Indeed choose translates $c-\beta_b$ disjoint across groups $b$.
For each earlier group there are at most $K^2$ forbidden choices of
$\beta_b$. Receive $(u,0)$ off $R$, and $(A+H\beta_b,H)$ on group $b$.
Any unassigned sites can be filled arbitrarily. The label $c-\beta_b$
selects $F_c$ on its old marks and this whole group. The second row of
a joint explanation would vanish on at least $k$ old sites, yet take a
nonzero value on the group. This rules out a joint explanation on the
very same support.

The [Lean transfer](../../../ArkLib/Research/ProximityGap/Frontier/McaProjectedList.lean)
uses a group index at every reserved site, with only the selected groups
contributing labels. It concludes a lower bound on `epsMCA` for the scalar
Reed–Solomon code.

In fact each group may have *its own list*. It suffices to have the
displayed shape on the group that uses it. For $w$ groups on each of two
fibers, with respective amplitude sets of sizes $K_+,K_-$, put
$S=K_++K_-$. Packing the union of both amplitude sets into $2w$ disjoint
translates works if $2w S^2<q$. Keep only the amplitudes for the
corresponding group. This gives $wS$ distinct bad labels. The Lean lemma
allows any subset of group and amplitude pairs.

## Building the projections

Put $m=2^{22}$, $n=256m$, $k=128m$ and $Y=X^m$. Normalize the domain
to $\mu_n$ by scaling, which transports the polynomials in both directions
without increasing degree. Each power value has $m$ preimages. Use a
primitive 256th root $\zeta$ and write $i=\zeta^{64}$ and
$$
 L_T(Y)=\prod_{a\in T}(Y-a).
$$
The inverse pairs $\{\zeta^j,\zeta^{-j}\}$ for $1\le j\le127$ form a tree.
Its root is 64, and each even node $j$ has children $j/2,128-j/2$.
Let $c_j\in\{0,1,2\}$ be its occupancy and $s_j$ the indicator of selecting
$\zeta^j$ minus that of selecting $\zeta^{-j}$.

A first design doubles four pairs and chooses one orientation of each
remaining pair. Flipping $a$ to $a^{-1}$ multiplies the locator values
at $0,1,-1$ respectively by $a^{-2},-a^{-1},a^{-1}$. A phase modulo 256
and a parity therefore suffice to fix all three. This gives $2^{114}$
masks in one class, all avoiding $\pm1$. But if the padding takes one
of those two fibers we can read only one derivative. Reserving a third
fiber by fixing another orientation costs a factor two, exactly the
gain we hoped to make.

To get past this cancellation allow the occupancies to vary, as in the
[simultaneous-pole list](simultaneous-pole-lists.md). Impose just these
conditions.

* At the root choose $-i$ and omit $i$.
* Siblings have equal occupancy and every root-to-leaf path has occupancy sum seven.
* The total number of selected points is 131.

The three locator values still take at most 512 triples. Indeed for
$U_j=(1-\zeta^j)(1-\zeta^{-j})$ we have $U_{2b}=U_bU_{128-b}$.
Now $L_T(1)^2/L_T(0)=\prod_j U_j^{c_j}$. Expanding to the leaves gives
exponent seven everywhere. For $-1$ the same calculation replaces each
$j$ by $128-j$, exchanging siblings and fixing the root, with an overall
sign $(-1)^{131}$. The exponent sum of the selected points is even since
odd indices are leaves and their occupancies sum to an even number.
Hence $L_T(0)$ has at most 128 values, with at most two signs for each
remaining evaluation. We partition in the cyclotomic field, so all
equalities in a class persist under reduction to any eligible prime and
primitive root.

For one class and a reference member $T_0$ define
$$
 Q_T(Y)=\frac{L_{T_0}(Y)-L_T(Y)}{Y(Y-1)(Y+1)}.
$$
This is a polynomial of degree at most 127 by the three equalities
and cancellation of leading coefficients. Choose $m-1$ of the sites
over $i$ as $Z$ and put $H=\prod_{x\in Z}(X-x)$. Then $F_T=H Q_T(X^m)$ has
degree at most $128m-1$. Away from the two fibers over $\pm1$ receive
$$
 (u,v)=\left(H\frac{L_{T_0}(Y)}{Y(Y^2-1)},0\right).
$$
The old marks are the $131m$ sites over $T$ and the $m-1$ roots of $H$.
At either reserved fiber $\sigma=\pm1$, the amplitude is
$$
 Q_T(\sigma)=\frac{L_{T_0}'(\sigma)-L_T'(\sigma)}{2}.
$$
The common $L_T(\sigma)$ is nonzero. Logarithmic differentiation gives
$$
 \frac{2L_T'(1)}{L_T(1)}=131+\sum_j s_j C_j,\qquad
 \frac{2L_T'(-1)}{L_T(-1)}=-131+\sum_j s_j C_{128-j},\qquad
 C_j=\frac{1+\zeta^j}{1-\zeta^j}.
$$
The two sums have equal image sizes on the whole family since exchanging
sibling orientations preserves it. We need the sum of the two sizes
within one class. It is immaterial whether the *same* masks give
representatives of the two images.

## Counting values, including the carries

First work over $\mathbb Q(\zeta)$. The odd $C_a$ are independent.
For $r=\operatorname{ord}(\zeta^a)$ the geometric series gives
$C_a=\sum_{s=1}^{r/2-1}\zeta^{as}$. For odd $a$, reduce by
$\zeta^{128}=-1$ and take the coefficients at powers $1,\ldots,64$.
The resulting square minor has determinant 2 modulo 3 as checked by the
[verifier](../../../scripts/probes/probe_mca_derivative_pole.py).
The elementary identity
$$
 C_{2b}=(C_b-C_{128-b})/2
$$
expands every node down to the leaves. Give each node a sign $\eta_j$
starting with $+1$ at the root, keeping the sign on left children and
reversing it on right children. In the signed basis $\eta_a C_a$ each
parent is the average of its children after signing. Write
$u_j=\eta_j s_j$. The leaf coefficients of the first sum, multiplied
by 64, are $u_{64}+\sum_{d=1}^6 2^d u_{j_d}$ along the paths.
With root fixed it is equivalent to count the vectors
$$
 z_\ell=\sum_{d=1}^6 2^{d-1}(1+u_{j_d}).
$$

At fixed occupancy two different orientation choices are separated by
the largest differing bit on any affected path. With varying occupancies
this shortcut fails. The digits can now be 0, 1 or 2. To count each
output once, associate to an output vector the **set of all states**
that can produce it. A state $(a,t,d,r)$ records the incoming carry
$a\in\{0,1\}$, the common sum of deviations $c_j-1$ on a path in this
subtree, the root deviation $d$, and the number $r$ of selected points.

At height zero there are two terminal outputs with singleton states
$(a,0,0,0)$ for $a=0,1$. Combine two ordered child outputs. Their states
must have identical carry $b$, path sum $t$, and root deviation $d'$.
For a possible parent deviation $d$, set $u=\pm1$ if $d=0$ and $u=0$
otherwise. For each observed low bit $\epsilon$ collect the union of
$$
 (a,t+d,d,1+d+r_1+r_2),\qquad a+1+u=\epsilon+2b.
$$
There is no duplication across child output pairs or low bits, since
division of the observed integers by two recovers the child outputs.
Discard empty state sets. Aggregate equal sets by adding counts, multiplying
counts when joining ordered children. At height $h$ one may discard path
sums of absolute value above $6-h$, since the remaining ancestors could
not correct them. At height six require carry and path sum zero. Join
the two top subtrees with equal root deviations and sizes adding to 130.
Both must have the same low bit because the deviation fixes its parity.
The program stores attainable sizes in bit sets. The final join takes
a union before counting, even if several choices work.

| Low bit | Distinct outputs |
|---|---:|
| 0 | 14,606,394,233,826,227,603,889,584,601,043,888,384 |
| 1 | 1,395,301,585,294,548,106,269,343,086,440,100,424 |
| Total $N$ | 16,001,695,819,120,775,710,158,927,687,483,988,808 |

Summing within-class image sizes over the classes counts at least $N$
values for each pole. Some one class therefore permits a combined
$$
 S=\left\lceil\frac{2N}{512}\right\rceil
 =62\,506\,624\,293\,440\,530\,117\,808\,311\,279\,234\,332
$$
distinct amplitudes counted separately by pole. Retain that many in total.

## Why reduction to BLS preserves distinctness

Use the scalar prime
$$
 p=52435875175126190479447740508185965837690552500527637822603658699938581184513
$$
and $\zeta=7^{(p-1)/256}\bmod p$. Its 128th power is $-1$.
Here the tree gives coordinates in which to certify a small-vector
exclusion without trying individual masks.

For an arbitrary real coefficient vector $a$ let $t_j$ be the sum of
$\eta_l a_l$ over the subtree rooted at $j$, including $j$ itself. Use
the linear map
$$
 E(a)=\left(6t_{64},\
 \left(w_{h-1}(t_{j/2}-t_{128-j/2})\right)_{j\ \mathrm{even},\,h=v_2(j)}
 \right),\qquad w=(64,32,20,13,8,6).
$$
These are weighted Haar coordinates. The particular weights are a choice
of metric, verified below. The columns $E_j=E(e_j)$ satisfy the same
duplication identity as $C_j$, and the 64 odd columns are independent.
Thus equality of formal sums is equivalent to equality in these
coordinates. Write $\Lambda=\sum_j\mathbb Z E_j$.

For two masks set $a_j=(s_j-s'_j)/2$ for the positive pole, exchanging
siblings for the negative pole. Then $|a_j|\le1$ and **$E(a)\in\Lambda$**.
Indeed the root difference is zero, and the numerators in each sibling
pair have the same parity. Half of an odd difference at both siblings
can be replaced by their half-difference, an integral parent column,
plus integer multiples of the two siblings.

The squared norm is convex in the coefficients, so its maximum on the
cube is attained at signs. With $D_0(\pm1)=0$ the exact subtree recursion is
$$
 D_h(t)=\max_{x+y+e=t,\ e=\pm1}
 \left(D_{h-1}(x)+D_{h-1}(y)+w_{h-1}^2(x-y)^2\right).
$$
Here $e$ absorbs the path sign. This gives
$\max_t(D_6(t)+36t^2)=668020$. Any pair of distinct formal values that
becomes equal modulo $p$ therefore yields a nonzero point of squared norm
at most 668020 in the kernel of $E_j\mapsto C_j\bmod p$ on $\Lambda$.

The [verifier](../../../scripts/probes/probe_mca_derivative_pole.py)
checks the [proposed row basis](../../../scripts/probes/mca_derivative_bls_basis.json).
The first 64 columns, written as rows, form a basis of $\Lambda$.
They are independent and the verifier expresses every column in this
basis over the integers, checking every congruence image. The congruence
has index $p$ since $C_1$ is a unit. Each proposed row is in $\Lambda$
and maps to zero. Its basis determinant has absolute value $p$ times
the original one, so no kernel points are omitted. The basis was found
by integer lattice reduction followed by BKZ at block sizes 20, 30
and 36. Only the checked properties of the output matter.

Exact rational Gram–Schmidt followed by the repository's
[integer enclosure](../../../scripts/probes/probe_mu128_balanced_weight.py)
returns **only the origin**. The triangular form is a sum of squared
linear terms times positive squared lengths. At each level the
[native enumerator](../../../scripts/probes/probe_lattice_enclosure.cpp)
rounds the shifts to a grid of spacing $2^{-15}$, allowing one grid unit
per unit of absolute value of every already chosen coordinate. It rounds
the normalized squared lengths down at scale $2^{25}$. Both steps enlarge
the search region. The caller checks bounds on the integer operations and
retests returned leaves with the exact integral form. This is an external
finite verification, outside the Lean kernel.

Use $w=2466$ groups of $g=1700$ sites on each pole, $A=0$ and the
same $H$ on both. The budget is
$154095187621958656428822154526901524485$. Then $wS$ exceeds the budget,
$wg\le m$, $2wS^2<p$, and
$$
 n-(132m-1)-1700=520\,091\,997.
$$
Repeating each scalar row across columns preserves the witnesses and a
joint explanation would project to a scalar one.

## What survives without the BLS computation?

For primes $2^{254}\le p<2^{256}$ with $2^{30}\mid p-1$, all but fewer
than $2^{117}$ primes admit failure at **520,092,932 errors**.

For two retained distinct formal signatures at the same pole,
$\alpha=\sum_j (s_j-s'_j) C_j$ with the appropriate sibling permutation
is a nonzero algebraic integer by the geometric series formula.
Every embedding permutes inverse pairs up to orientation, so
$$
 |\sigma(\alpha)|\le2\sum_{j=1}^{127}\cot(\pi j/256)
 \le(512/\pi)(1+\log127)<954.
$$
Its absolute norm is positive and below $954^{128}<2^{1270}$.

Each eligible prime splits completely. Each primitive root giving a collision
contributes a separate prime ideal of norm $p$ dividing $\alpha$.
Since $5\cdot254=1270$, each pair collides at most four times across
all such primes and roots. If $K_{p,\zeta}$ counts surviving amplitudes
summed across the two poles, then
$$
 \sum_{p,\zeta}(S-K_{p,\zeta})\le4\binom S2.
$$
Indeed a class of size $s$ loses $s-1\le\binom s2$ amplitudes.
Take $w=\lfloor m/765\rfloor=5482$ and
$D=S-\lfloor(2^{128}-1)/w\rfloor$. At most
$\lfloor4\binom S2/(128D)\rfloor<2^{117}$ primes lose at least $D$ values for
each of their 128 primitive roots. Otherwise some root permits $wK\ge2^{128}$
with $2wK^2<p$, giving the claimed result with $g=765$. Taking $g=600$
instead gives failure at **520,093,097** outside fewer than $2^{112}$ primes.

## Exact common degree and scope

The [common degree](mca-common-denominator.md) of this pair is exactly $6m$.
Put $D_0=Y(Y^2-1)$. Off the poles $u=H L_{T_0}/D_0$. If $D u=A$ there
with $\deg D\le d<6m$ and $\deg A<128m+d$, cross multiplication gives an
identity since both sides have degree below $254m$. Coprimality forces
$D=D_0 C$ and $A=H C L_{T_0}$. At every pole site $D=0$, so $A=0$.
Neither $H$ nor $L_{T_0}$ vanishes there. Hence $Y^2-1\mid C$, forcing
$\deg A\ge134m-1$, a contradiction. Conversely $C=Y^2-1$ with the same
$D,A$ and second numerator zero gives a certificate at $6m$.

This explains a limitation of treating only constant cofactors at the
common-degree boundary. An entire list can acquire new bad labels
where its restrictions have dimension one. A safety argument has to
account for the number of distinct restrictions and for how often
those restrictions can be reused.

The verifier also exhausts the smaller tree with 32 power values.
Direct cotangent summation and the carry recurrence both find 132
signatures. On 128 sites in the field with 65,537 elements, direct
interpolation checks 36 distinct bad labels, each with 79 old and
two fresh agreements. Reproduce these controls and the production
arithmetic and lattice check with

```sh
uv run --python 3.12 --with python-flint python scripts/probes/probe_mca_derivative_pole.py
```
