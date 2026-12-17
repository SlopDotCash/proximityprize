# What survives a rotation of the agreement set?

An ordinary hit set can change by a hundred million sites while the
object we need to recover stays fixed. The reason is that an entire
fiber can be switched on or off without changing which *adjacent*
sites in its cyclic order disagree about membership. Take the
difference of the two membership indicators, keeping its sign.
In a polynomial this operation corresponds to a quotient by a
rotated copy. Entire fibers cancel.

Here is the useful surprise. A discrepancy polynomial with almost
all its roots prescribed can still have millions of roots we know
nothing about. Each such root costs an ordinary hit. That hit must
be recovered at a pole, where a pair of adjacent hits specifies a
derivative of the rotation quotient. This makes it possible to
reconstruct the quotient even with those unknown roots.

Recovering the quotient also changes the counting problem. The
factor common to the family can have many roots scattered across
the grid. Every complete fiber used by the varying factor wastes
all the roots of the common factor there. To avoid that waste the
varying factor must omit certain roots. The same binary tree that
makes many choices possible in the construction measures how much
each omission costs.

## A restricted crossing with arbitrary center

Use the [ordinary two-pole presentation](mca-all-pencils.md#statement)
on the BLS grid, including its allowed subtraction of codewords,
arbitrary exceptional observations and arbitrary nonpole puncture.
Thus $m=2^{22}, n=256m, k=128m$, $Y=X^m$, $D=Y(Y^2-1)$ and
$A_t$ is an affine pencil of degree at most 132 with $A_t(a^m)=0$.
For a witness $f_t$ after the subtraction put
$$
 Z_t=(X-a)f_t,\qquad E_t=A_t(Y)-D(Y)Z_t,\qquad g=2452.
$$
Let $W_t$ consist of the nonpole grid zeros of $E_t$, including $a$
even when the puncture is a miss. Fix a generator $\xi$ of $\mu_m$.
On the nonpole grid use the signed integer vector
$$
 b_t(x)=1_{W_t}(x)-1_{W_t}(\xi x),\qquad
                 d(b,b')=\tfrac12\sum_x |b(x)-b'(x)|.
$$
Choose **any one integral vector $b$ of sum zero**. Count the labels
that have a genuine badness witness at the specified score with
$$
                     d(b_t,b)\le m/2+g=2099604 .                  \tag{1}
$$
The choice of center, generator and ordinary presentation is shared
by the counted labels of the pair. Any admissible witness can be
used at each label. Neither $b$ nor the sets $W_t$ have to be sparse.

**Theorem.** Maximizing this count over pairs and the indicated
choices, the first failure is exactly **520,091,245 errors**.
At $132m+2452$ hits the count is smaller than
$B=\lfloor p_{\rm BLS}/2^{128}\rfloor$. At $132m+2451$ hits the
[eighth-root construction](mca-phase-collisions.md#moving-the-padding-changes-the-answer)
exceeds $B$ with $b_t=b=0$.

The proof gives two separate statements at the higher score.

* After at most four exceptional labels are discarded, a ball (1)
  containing at least $2^{54}$ labels has a single rotation quotient
  $E_t(X)/E_t(\xi X)$, provided the boundary rank is positive.
* Without (1), any single rotation quotient whose discrepancy
  polynomials do not belong to $K[Y]$ contributes fewer than
  $0.96B$ labels. This holds even if the signed vectors of the class
  are widely separated. The quotient one is handled by the
  [all-pencils theorem](mca-all-pencils.md).

These are computer-assisted written results. There is no proof here
that all labels of an arbitrary pair fit into one such ball or
that an arbitrary pair has the specified ordinary presentation.

## Recovering the common factor

Use the four boundary forms $[Y^{132}]A_t,A_t(0),A_t(1),A_t(-1)$.
At rank zero the ordinary family already consists of codewords.
More than $k$ ordinary agreements force the witness to be that
codeword. A nonidentity exceptional hit is necessary, leaving at
most $2m+1$ labels. Otherwise discard zeros of nonzero forms, at
most four labels. We have $E_t\ne0$. View $E_t$ as a homogeneous
polynomial of degree $132m$, counting any degree loss at infinity.
Write
$$
 e_t=132m-|W_t|,\qquad e_t+g\le 2m .
$$
At least $e_t+g$ hits at the two poles are necessary.

Let $s$ be the number of identically zero boundary forms and $r$
the number of these at the two poles. Each consumes $m$ of the
$e_t$ roots, including multiplicities. At zero and infinity this
uses the gap of length $m-1$ in the coefficients at the corresponding
end. In particular $r\le s\le1$.

### Two types of interpolation data

The rational function $J_t=E_t(X)/E_t(\xi X)$ agrees with one
at every surviving pole site. At a surviving zero or infinity this
agreement has order at least $m+1$, since the coefficient at distance
$m$ from the end is invariant under $\xi$. Take exactly
$$
                  K_0=(4-s)m+1
$$
of these value and higher-order conditions, keeping all
$M=(2-r)m$ surviving pole sites. They do not depend on the label.

At a surviving pole $x^m=\sigma$ where both $x,\xi x$ are hits the
Euler derivative $\theta=X\,d/dX$ gives
$$
 \theta J_t(x)=\frac{-m\sigma D'(\sigma)}{A_t(\sigma)}
 \big((x-a)(u(x)+tv(x))-(\xi x-a)(u(\xi x)+tv(\xi x))\big).
                                                               \tag{2}
$$
Differentiating $E_t$ proves this, with the $A_t'$ terms canceling.
At most $a_t=2(2m-e_t-g)$ surviving positions can fail the paired
hit test. One miss can spoil two pairs.

Choose a rational function $B_0$ with divisor $b$ on the nonpole
grid and no other zeros or poles, using the product of linear
factors with signed powers. For a witness in (1) the degree of
$J_t/B_0$ is at most
$$
                 D_t=e_t-sm+m/2+g .
$$
Indeed the simple roots marked by $W_t$ give precisely $b_t$ after
division by the rotated polynomial. Each of the remaining roots
costs at most one, and the $s$ full boundary factors cancel.
The distance is the degree of the positive part of $b_t-b$.

If $2D_t<K_0$, any two such small-degree answers coincide by cross
multiplication. Otherwise
$$
                2(D_t+a_t)<K_0+M .                               \tag{3}
$$
This follows on adding the two left sides and using $r\le s$.

Represent $J_t/B_0$ by a numerator and denominator of the same
homogeneous degree and multiply both by the locator of the failed
paired sites. The pair satisfies all $K_0+M$ homogeneous interpolation
equations. These prescribe the local expansion of the numerator
as the given expansion of the ratio times the denominator. At a
failed site the value condition already held, so the extra common
zero makes the first derivative equation automatic. Homogenize to
degree $L=(K_0+M-1)/2$ by a common multiplier. This is an integer
since $m$ is even. Equation (3) makes the degree sufficient.
At the constrained points $B_0$ is a unit. In particular a denominator
identically zero would force the numerator identically zero.
Any two solutions have identical ratios since their cross product
vanishes to the prescribed orders and has degree at most $2L$.

### What changes with the label?

The matrix has just $M$ rows depending on the challenge, all affine
after clearing the surviving pole values in (2). If it has full
column rank over the rational function field in $t$, a nonzero
maximal minor excludes all but $M$ labels. Otherwise a minimally
dependent set of columns and its signed minors give a nonzero
solution of parameter degree at most $M$. Discard at most $M$
specializations where that vector vanishes. At each nonpole grid
site the numerator and denominator orders can change only at
zeros of their first generically nonzero local coefficients. This
costs at most $2M$ further labels per site. Both polynomials are
generically nonzero by the value conditions and (3), using the
full jet conditions for either zero component.

All remaining large-degree answers have the same ordinary grid
divisor for $J_t$. For two of them $J_i/J_j$ has degree at most
$e_i+e_j-2sm<K_0$ because only the unmarked roots away from the
ordinary grid need now be counted. It agrees with one to the
$K_0$ prescribed orders. Thus $J_i=J_j$.

There are at most two classes so far, apart from the exceptional
labels. Since
$$
            2M(n-2m)+4M+8<2^{54},
$$
a ball containing $2^{54}$ labels has a class of size greater
than $M$.

### Separation

A fixed $J$ in a class larger than $M$ has a representative $i$
whose paired hits all use identities in (2). Each nonidentity
equation would select at most one label, and there are only $M$
positions. For any other label $j$, the quotient $J_i/J_j$ agrees
with one to an additional order at every common paired hit.
If $J_i\ne J_j$, putting $u=e_i+e_j$ gives
$$
 d(b_i,b_j)+u\ \ge\ (4+s)m+1+
                  \max\{0,2u+4g-(6+r)m\}.
$$
Indeed its degree is at most $d(b_i,b_j)+u-2sm$ and there are at
least $M-a_i-a_j$ common paired hits. This implies
$d(b_i,b_j)\ge m+2g+1$, impossible in (1). Only the chosen
representative needs to satisfy the identity condition.

Finally $J_i=J_j$ means that $E_i/E_j$ is invariant under $\xi$,
so belongs to $K(Y)$. Extract all full fibers, including at zero
and infinity, with multiplicity. The remaining homogeneous factor
has the same divisor for the entire class. Absorb scalar factors
in the varying part to obtain
$$
             E_t=R(X)C_t(Y),\qquad
    \deg_{\rm hom} R=qm,\qquad \deg_{\rm hom} C_t=132-q.          \tag{4}
$$
Here $R$ is fixed and has no full fiber factor, even over the
algebraic closure. At $q=0$ the cleared message $Z_t$ belongs to
$K[Y]$ and the all-pencils theorem applies directly. In rank one
the only possible discarded direction has zero boundary vector,
so the rank-zero argument forces its witness to fold as well.
In rank two the explicit
[moving-pole bounds](mca-moving-poles.md#two-nonzero-pole-forms)
allow four further labels with room to spare.

## Counting one class

From now on $q>0$. Then $Z_t$ does not fold, so at most 127
nonpole fibers can be complete. A nonzero positive-residue
coefficient of $Z_t$ has degree at most 127 in $Y$ and vanishes
on every complete fiber. A nonpole fiber is complete precisely
when it is a root of $C_t$.

At a surviving boundary the value of $C_t$ equals the corresponding
boundary form divided by a fixed nonzero scalar from $R$. In
particular $R(x)$ is a single nonzero constant $R_\sigma$ over each
surviving pole. At a canceled boundary $C_t$ vanishes there by
maximal extraction of full fibers. Thus the four tests for $C_t$
are again linear forms, of the same rank. Write them as
$\alpha,v,b_+,b_-$ in order of infinity, zero and the two poles.

Let $L$ denote the monic simple locator of the distinct nonpole
roots of $C_t$, called its mask. Put $r_y=\#\{x:x^m=y,R(x)=0\}$
at nonpole grid values. Then
$$
 |W_t|=m\deg L+\sum_{L(y)\ne0}r_y,\qquad \sum_y r_y\le qm .
$$
All sums over $y$ here are over the nonpole grid. This leaves two
cases, since $e_t<2m$.

| Type | $\deg L$ | $C_t$ | $e_t$ |
|---|---|---|---|
| Regular | $132-q$ | $\alpha L$ | $h$ |
| Irregular | $131-q$ | $(\alpha Y+v/L(0))L$ | $m+h$ |

Here $h=qm-\sum_{L(y)\ne0}r_y$. The table includes the homogeneous
degree loss at infinity. In particular $q\ge5$ in the regular
case and $q\ge4$ in the irregular case. Differentiating (4) at a
pole site gives
$$
 A_t'(\sigma)-D'(\sigma)Z_t(x)
       =R(x)C_t'(\sigma)+\frac{R'(x)}{m x^{m-1}} C_t(\sigma).       \tag{5}
$$
At an actual hit the left side is known affinely in the challenge.

### Omitted roots in the binary tree

For fixed degree and fixed nonzero values $L(1),L(-1)$, impose
omission of any $j$ specified distinct nonpole roots. The following
are upper bounds on the number of masks, hence also on the number
of different derivatives at either pole.

| $j$ | 0 | 2 | 6 | 8 |
|---|---:|---:|---:|---:|
| $K_j/10^{33}$ | 418 | 209 | 53 | 27 |

If a derivative is fixed there are at most $2^{85}$ masks even
without omissions. We use the
[arithmetic certificates for simple masks](mca-moving-poles.md#arithmetic-lemma-for-arbitrary-simple-locators).
Here is why they apply when the degree changes. In comparing
masks of the same degree the signs depending on degree cancel.
The two chord lattices use only the bounds of four per block
and two at the central pair. The parity of $c_{64}$ is now fixed
by $\deg L-\sum_j\delta_j$ modulo two. The derivative comparison
at fixed occupancy cancels the degree term as well. Thus the
same ellipsoid and orientation tests apply unchanged within each
degree. In the product formula the sign becomes $(-1)^{\deg L}$.
For a fixed product of roots there are still at most $2P$ different
values of $L(1)L(-1)$, where
$P=2155615762788610795634894015020657$.

For the omission saving, keep the notation of the
[orientation count](mca-moving-poles.md#counting-all-orientations-efficiently),
with balanced block $F=z^{-1}+4+z$ and central coefficient
$C=106673471897867527514560635575389998208$. On a block consisting
of two inverse pairs, omit $a$ roots from the first and $b$ from
the second. For a fixed imbalance $\delta$ the block becomes
$$
 \sum_{i-j=\delta}\binom{2-a}i\binom{2-b}j z^{(i+j-2)/2}.
$$
It is bounded coefficientwise by a nonnegative combination of
shifts of $F$ with sum of weights at most $2^{-(a+b)/2}$.
For an unmarked balanced block use $F$ itself. For a single
term use its coefficient divided by four at that shift. For
two consecutive terms of weights $u,v$ use $(4u-v)/15,(4v-u)/15$
at those shifts. These cover every other nonempty case, as
checked by the verifier. A shift changes both the total and all
the descendant paths. All coefficients of the full balanced
product are bounded by $C$ by Fourier inversion, since $F$ is
nonnegative on the unit circle. The central inverse pair with
$j_0$ omissions contributes at most $2\cdot2^{-j_0/2}$ at
fixed parity.

Use this bound for the unique possible small imbalance vector
and the [height-three occupancy bound](mca-all-pencils.md#a-small-correction-for-passing-to-one-phase)
for the sign-phase error. Ignore all omissions for the large
imbalance vectors. The resulting upper bound is
$$
      2C\,2^{-j/2}/512+
          2^{64}\cdot2\cdot3^7\cdot17^8+8C/2^{24}<K_j .
$$

### Rank one with both poles surviving

Make the same projective change as in the
[all-pencils proof](mca-all-pencils.md#the-four-linear-forms).
After normalization $A$ is fixed and the second ordinary row is
zero. Scaling discrepancies preserves the primitive class. Equation
(5) now requests a value of $C_t'(\sigma)$ given by an affine
function of the challenge at each pole site. Group equal functions
on each pole. Discard fewer than $m^2$ labels at which two distinct
functions at one pole coincide. Each remaining label uses at most
one group per pole. Choose one witness for each label.

For regular masks, $L(1),L(-1)$ are fixed and $C_t'(\sigma)$
is a nonconstant affine transform of $L'(\sigma)$. The same is
true for irregular masks once the product of their roots is
fixed, since it specifies $L(0)$ and hence the remaining linear
factor. An active group, meaning a nonconstant function, therefore
supports at most $K_j$ labels with $j$ specified omissions at
that fixed choice. An inactive group fixes a derivative, hence
also supports at most $K_j$ labels. Indeed a fixed discrepancy
gives a fixed message, paired with zero on ordinary hits.
Genuine badness requires a nonidentity hit among at most $2m+1$
exceptional sites. Thus $(2m+1)2^{85}<K_8$ suffices.

#### Small and large regular losses

Put $H=34000$. Every regular mask with $h<H$ must omit **the same
eight roots**. To see this, take one such witness. Choose 134
nonpole fibers containing its complete fibers and the seven largest
$r_y$ outside them. This is possible since at most 127 are complete.
On these fibers $Z_t$ has at most $131m-143360$ constant-template
matches by the [134-fiber theorem](mca-auxiliary-space.md).
Consequently more than $m+143360-H>120H$ roots of $R$ lie on
the other 120 nonpole fibers. Some such fiber has $r_y>H$.
There are therefore at least eight fibers with $r_y>H$.
These counts depend only on $R$, and taking any one of these
fibers in the mask would cost more than $H$.

Set $K_*=33\cdot10^{33}$. At a group of size $s'$ count
$\min(s',g)$ units per small-loss label and
$\frac{g}{H-g}(s'-g)_+$ units per remaining regular label.
Each regular label receives at least $g$ units. In the second
case it has at least $g+H$ pole hits and at most two groups.
The total paid by a group is at most $s'K_*$ since
$$
               K_8\le K_*,\qquad gK_0^{\rm mask}\le(H-g)K_* .
$$
Here $K_0^{\rm mask}=418\cdot10^{33}$ denotes the unmarked mask
bound, distinct from the interpolation count above. If all masks
are regular this gives at most $2mK_*/g$ labels before deletions.

#### Irregular masks

Every irregular witness needs at least $m+g+h$ pole hits, so
$h<m$. Its two groups have total size larger than $m$. Any two
such pairs share a group. The bipartite family is a star, since
two pairs sharing their first group but having different second
groups force every pair to use the same first group. A single
pair poses no difficulty.

Take the common group. For each fixed product of roots we can
improve its count by sampling two omitted roots. Sample two distinct
nonpole grid values in succession proportionally to $r_y$, deleting
the first chosen value before the second draw. There is enough mass
since every irregular mask leaves more than $(q-1)m$ outside it.
The mass inside any given mask is less than $m$, and one draw
removes at most $m$. Thus the chance both samples miss that mask
is at least
$$
                   \frac{q-1}q\,\frac{q-2}{q-1}=\frac{q-2}q.
$$
For example, after a successful first draw the outside mass
exceeds $(q-2)m$ and the inside mass remains below $m$. Taking
expectations of the two-omission bound gives at most
$256qK_2/(q-2)$ irregular labels, including all products.

If there are no regular masks, $q\ge4$ suffices. Otherwise $q\ge5$.
When both types occur, remove the two groups of one irregular
witness from the regular count. At most $2K_0^{\rm mask}$ regular
labels meet those groups and the remaining groups contain fewer
than $m$ sites. Thus the mixed count including deletions is at most
$$
       mK_*/g+2K_0^{\rm mask}+256(5/3)K_2+m^2+8<0.96B.            \tag{6}
$$
The pure counts are smaller. This also treats cancellation at
zero or infinity, which rules out regular masks.

### Rank one with a canceled pole

Suppose $b_\sigma=0$. The other three forms survive. Every mask
is irregular and $C_t=\alpha(Y-\sigma)L$. Both $L(0)$ and
$L(-\sigma)$ are fixed. There are $c$ roots of $R$ on the canceled
pole, so $h\ge c$. Give those $c$ sites for free and put $h'=h-c$.
The remaining two sets of pole observations must supply at least
$m+g+h'$ hits. On the canceled side (5) now requests $L(\sigma)$
by an affine function, since $R(x)\ne0$ there after the deletion.
The surviving side requests the derivative at $-\sigma$ up to a
fixed nonzero affine change.

After the same collision deletion the group pairs form a star.
For a group pair with an active canceled side the product count at
fixed $L(0)$ gives at most $2P$ labels, since $L(-\sigma)$ is fixed
and nonzero. Otherwise $L(\sigma)$ is fixed, and the bounds for
active or inactive derivative groups apply.

If $h'<H$, at least six fixed nonpole fibers have $r_y>H$ and
must be omitted. To see this, note that $Z_t$ is constant at the
$c$ root sites of the canceled pole, by (5). Thus on the nonpole
grid and this pole there are at least $131m-h'$ constant-template
matches in total. Pick 133 fibers containing the canceled pole,
all complete nonpole fibers and the largest five remaining $r_y$.
The [odd-depth bound](mca-diagonal.md#concentration-theorem)
allows at most $130m$ matches there. At least $m-h'>122H$ are
on the other 122 fibers. This proves the claim, since all
omitted counts are computed from the same $R$. In particular
each such pair of groups supplies at most $K_6$ labels of small
loss. This includes an active canceled side since $2P<K_6$.

There are at most $\lfloor m/g\rfloor$ pairs by the star argument,
and at most $\lfloor m/(g+H)\rfloor$ pairs used by labels with
$h'\ge H$, since each of their groups has at least $g+H$ sites.
The total is at most
$$
       \lfloor m/g\rfloor K_6+
       \lfloor m/(g+H)\rfloor K_0^{\rm mask}+m^2+8<0.96B.
$$

### Rank two

Here is the reduction to the [moving-pole count](mca-moving-poles.md).
If $q=132$, $C_t$ is constant and its boundary vector proportional
to a single vector, allowing at most one label. Otherwise choose
$131-q$ distinct nonpole roots of $C_t$ and use $L$ just for their
locator in this paragraph. Write $z_0=L(0)\in\mu_{256}$. Then
$$
 C_t=L(\alpha Y+v/z_0),\qquad
 b_+ b_-= L(1)L(-1)\big((v/z_0)^2-\alpha^2\big).
$$
The product count gives at most $4\cdot256P$ labels from nonidentity
quadratics. We explain the identity cases to track the common
factor and the missing padding condition.

If one pole is canceled then $C_t=\alpha(Y-\sigma)L$, $z_0$ is
fixed, and $b_{-\sigma}/\alpha$ is an injective coordinate. At
least $g$ hits are needed where $R(x)\ne0$ on the canceled side
by the same $c\le h$ argument. There (5) requests $L(\sigma)$
by an affine function of the new coordinate. Group those functions,
discarding at most $m^2$ collisions. Each remaining used group
has size at least $g$. Multiplication by $L(-\sigma)$, a nonzero
multiple of the coordinate, gives a polynomial of degree at most
two that cannot equal a nonzero constant identically. At most
$4P$ labels occur per group.

If both poles survive, the quadratic identity forces $\alpha,v$
independent by rank two. As in the moving-pole proof the two
matchings of linear factors give at most two $z_0$ values.
The crossed matching gives at most $4\cdot5^{31}3^{32}$ labels
by the same fixed-product parity argument. Discard at most 256
labels for which the remaining linear factor has a grid root,
using injectivity of $v/\alpha$. For the aligned matching both
pole values of $L$ are fixed. The discrepancy $RL(\alpha Y+v/z_0)$
is linear in the homogeneous challenge coordinates. The corresponding
message is affine as well. Indeed the four boundary conditions
hold identically, including the gap at infinity and divisibility
at zero since $R$ has those gaps at surviving endpoints. At the
puncture $R(a)L(a^m)=0$ because the last factor has no grid root.
Thus division of $A_t-E_t$ by $D(Y)(X-a)$ gives a polynomial
family of degree below $k$.

For a fixed $L$ at most four labels can use at least $m/2$ pole
hits that are nonidentities in this family. Any other label needs
more than $m/4$ identity hits on one pole, since at least $m+g$
pole hits are necessary. In (5) the coefficient of $L'(\sigma)$
is $R_\sigma(\alpha\sigma+v/z_0)$, a nonzero form. Every identity
site therefore specifies one derivative. There are at most eight
such popular choices over the two poles, each permitting at most
$2^{85}$ masks. For each mask a nonidentity somewhere is necessary
by badness, so it supplies at most $n$ labels. Using $K_0^{\rm mask}
<2^{120}$, even the sum
$$
 4\cdot256P+
 2\big(4\cdot5^{31}3^{32}+4\cdot2^{120}+8\cdot2^{85}n\big)+264
 <0.96B
$$
suffices. The canceled case costs at most
$4\cdot256P+m^2+8+4P\lfloor m/g\rfloor<0.96B$.
This completes the count and the proof.

## Verification boundary

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaPrimitive.lean)
checks the interpolation and separation inequalities, the allocation
of a group between the two loss ranges and the mixed and regular
budget inequalities given the stated capacities. The divisor,
interpolation and projection arguments are written proofs. The
[verifier](../../../scripts/probes/probe_mca_primitive.py) checks
every omitted-block majorant, the capacities and the remaining
numerical bounds using the linked tree and lattice results as inputs.

```sh
python3 scripts/probes/probe_mca_primitive.py
```
