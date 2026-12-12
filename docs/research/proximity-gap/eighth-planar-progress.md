# Large level sets of dyadic locator ratios and the eighth-rate quartet

**Written theorem.** In characteristic zero there is no saturated planar quartet of degree
$2^{27}-1$ on $2^{30}$-th roots of unity. More generally, on $n$ dyadic roots, an odd
saturated degree $d$ is $O(\sqrt n)$. The precise integer estimate
below is more useful. At the second named prime an exactly saturated quartet would force
at least **1,366 distinct complex values of one locator ratio to become equal modulo the
prime**. This is a necessary condition. It does not exclude that collapse, address
positive slack or move the numerical endpoint.

## Why use the test centres

The [six-pencil argument](p2-mca-eighth-window.md#2-lean-every-open-quartet-at-the-lower-end-yields-six-interlocking-two-full-pencils)
gives two full fibres and a test set for each edge. It need not supply a *third* full fibre.
A single antipodal defect in the numerator or denominator is enough to limit the test set.
Look at the chain of exponent residue classes containing the defect. At each step, many
tests in the other half would force that defect to disappear. The costs of the other halves
grow geometrically. At depth about half the number of binary digits, their sum and the size
of the remaining class are both of order $\sqrt n$.

The first two steps are the [three-centre lemma](quarter-dyadic-parity.md#three-equal-ratios-in-one-parity-class)
and the [five-centre lemma](dyadic-three-fiber-descent.md#the-two-frequencies-on-the-half-size-grid).
At further steps the previous symmetries make it possible to work with several different
powers of the test variable in *one* cyclotomic field. This is where having two complete
locator supports matters. An arbitrary missing root would contribute a factor whose
primitive chord exponents are unavailable.

## The multi-level lemma

Let $n$ be a power of two, $\zeta$ a primitive complex $n$-th root, $w$ integral weights on
$\mathbb Z/n$, and
$$
R(X)=\prod_s (X-\zeta^s)^{w(s)}.
$$
Take test exponents $T$ outside the support of $w$, with $R$ constant there. Let $h=2^a$
divide $n/2$. If more than $h$ tests are in one class modulo $h$, translate that class to zero.
The translation only rescales $R$ by a constant. Then for every $0\le r<a$ and odd $u$,
$$
 w(2^r u)=w(2^r u+n/2^{a-r}).
 \tag{1}
$$
In particular $w$ is unchanged by the antipode off that class.

**Proof.** For $a=0$ there is no assertion. Suppose $a=b+1$. The selected tests satisfy the
induction hypothesis at $b$. Put $M=n/2^b$ and $\theta=\zeta^{2^b}$. The selected tests are
$\theta^j$ with $j$ even. For every $r<b$, (1) at the preceding level groups the sites of
valuation $r$ into complete orbits of size $q=2^{b-r}$. An orbit has equation
$X^q-\theta^u$ for an odd $u\bmod M$, and different $u$ give different orbits. The sites
divisible by $2^b$ give ordinary factors. Thus
$$
 R(X)=\prod_{u\bmod M}(X-\theta^u)^{w(2^b u)}
       \prod_{r=0}^{b-1}\prod_{u\text{ odd}\bmod M}
       (X^{2^{b-r}}-\theta^u)^{w(2^r u)} .
$$
There are more than $2^{b+1}$ selected even indices, so $M\ge 4$. Divide each selected
value by its conjugate under $\theta\mapsto-\theta$. The centres are fixed and the resulting
quotient is constant across them. For $q=2^{b-r}$ with $0\le r\le b$, set
$$
 v_q(u)=w(2^r u)-w(2^r(u+M/2))\quad (u\text{ odd}),\qquad
 v_q(u)=0\quad (u\text{ even}).
$$
These functions on $\mathbb Z/M$ are antiperiodic under the half-turn. The quotient is
$\prod_{q}\prod_{u\text{ odd}}(1-\theta^{u-qj})^{v_q(u)}$, with $q$ ranging over
$1,2,4,\ldots,2^b$. The extracted powers of $\theta$ cancel since every $v_q$ sums to zero.
All displayed displacements are odd. By
[primitive chord independence](quarter-dyadic-parity.md#independence-within-a-real-abelian-field)
$$
 F_j(i)=\sum_q\big(v_q(qj+i)+v_q(qj-i)\big)
$$
is independent of $j$ at every $i$ (both terms vanish for even $i$). Take its Fourier
transform in $i$, writing $\widehat v(k)=\sum_i v(i)\theta^{-ki}$. At odd $k$ we get
$$
 \sum_q\left(\widehat v_q(k)z^q+\widehat v_q(-k)z^{-q}\right)=c_k,
 \qquad z=\theta^{kj}.
$$
The $z$ are distinct because $k$ is odd. Multiplication by $z^{2^b}$ gives a polynomial of
degree at most $2^{b+1}$ with more roots than its degree. All coefficients vanish, including
each distinct positive-frequency coefficient. At even $k$ antiperiodicity already gives
zero. Fourier inversion proves $v_q=0$ for every $q$, which gives (1) since
$2^r M/2=n/2^{a-r}$. This completes the induction.

## A uniform bound for a non-antipodal support

If $w(x)\ne w(x+n/2)$, split $T$ according to the first binary digit at which each exponent
differs from $x$, going from low to high. For the first $a$ digits, the corresponding
classes modulo $2,4,\ldots,h$ contain at most $2,4,\ldots,h$ tests by (1). The last class
$x\bmod h$ has $n/h$ sites. It has at most one complete antipodal pair of tests by the
[two-pair lemma](dyadic-four-centre-blocks.md#two-antipodal-pairs-over-the-complex-numbers).
Consequently
$$
 |T|\le B(n,h):=2h-1+\frac{n}{2h}.
 \tag{2}
$$
At $n=2^{30}$ take $h=2^{14}$ to get $65,535$. For a disjoint numerator and denominator
with weights $1,-1$ this means that a larger nonzero finite level set forces each support
separately to be antipodally closed. Both locators then factor through $X^2$.

## Applying the bound to the six edge classes

At saturation the six disjoint classes are $A,A',B,B',C,C'$ of respective sizes
$a,a,b,b,c,c$, with $a+b+c=2d$ and $a\ge b\ge c$. Each colour tests a constant ratio
on its own sites. In the order displayed, the signatures of rows $A,A'$ are
$(0,0,+,-,-,+)$ and $(0,0,+,-,+,-)$, up to reversing a row. Holes have signature zero.
This follows by evaluating the four signed face determinants as in
[the six signatures](quarter-dyadic-parity.md#applying-the-six-signatures).

There is a useful implication valid in any odd characteristic as well as characteristic
zero. If both $A$ and $A'$ signatures are invariant, then **all six labels are invariant**.
Indeed, together these signatures distinguish $B,B',C,C'$ individually from all other
labels. Use the same letters for the monic locators. Thus $B,B',C,C'$ are even.
The signed face identity reads
$$
 A(tBC+uB'C')+A'(vBC'+wB'C)=0
$$
with $t,u,v,w$ nonzero. Both parentheses are even and nonzero. For the latter claim,
evaluate each at a root of $B$, using $b\ge\lceil d/2\rceil>0$ and disjointness.
Hence $A/A'$ is even. Its zeros and poles give the remaining two invariant labels.

Over the complex numbers $a>B(n,h)$ suffices by (2). Therefore at odd $d$ the
[saturated triangle rotation certificate](quarter-saturated-symmetry.md#rotation-certificate-from-a-single-triple)
excludes saturation whenever $2d>3B(n,h)$, since $a\ge\lceil 2d/3\rceil$.

Over a named prime, a saturated quartet at odd $d$ must have a changed label by
the same rotation certificate. By the face identity one of the two largest opposite
classes has a non-antipodal signature. Its test size is at least $\lceil 2d/3\rceil$.
At $d=2^{27}-1$ each complex level has size at most $65,535$, so there must be at least
$\lceil89,478,485/65,535\rceil=1,366$ distinct complex values. They all reduce to the same
finite value under the specialization of the roots of unity. All denominators survive
because the corresponding supports avoid the tests. This argument does not need the heads
themselves to lift.

## A stronger finite result for both named primes on the order-128 subgroup

**Computed with written reductions.** On the 128th roots in characteristic zero or
either named field, a ratio of two disjoint equal-size monic locators that takes the
same finite nonzero value at **nine** sites has both supports antipodally closed.
In particular there is no saturated planar quartet of degree **13, 14 or 15** on
this subgroup in either field.

For the finite-field claim, use the
[order-128 comparison theorem](mu128-unit-ellipsoid-transfer.md) to lift the *ratio
comparisons*, preserving the site exponents. This step also works at orders dividing
128. Neither the polynomial heads nor their linear-system ranks are assumed to lift.

Here is the census for the nine-centre claim. If both test parities contain three
centres, the three-centre lemma finishes. Otherwise one parity has at least seven
centres. Rotate to make it even. In this parity rotate again to put the more populous
class modulo four at zero modulo four. With five or more centres in that class, (1)
at $h=4$ gives a 64-variable model for the signed weights. There are 32 independent
sites at zero modulo four, 16 antipodal pairs at two modulo four and 16 quarter-orbits
of odd sites. With only four in the first class, (1) at $h=2$ gives 96 variables,
one at each even site and one per odd antipodal pair.

In either case normalize a set of five or four centres at zero modulo four by rotations
and odd multipliers. Rotation rescales the ratio. Odd multipliers act by cyclotomic
automorphisms, so they preserve constancy in characteristic zero. Enumerate all extensions
to seven even centres followed by one further centre of either parity. In the four-anchor
case all additional even centres are two modulo four. One of the original nine centres
can thus be discarded. At each centre impose weight zero and the equality of all 32 primitive
chord exponents with those at the first centre. The column for displacement $2^v u$ with
$u$ odd comes from factoring
$$
 1-\zeta^{2^v u}=\prod_{j=0}^{2^v-1}(1-\zeta^{u+128j/2^v})
$$
and identifying inverse exponents for absolute values. These equalities and the equation of
total weight zero are necessary linear equations over the integers.

The [verifier](../../../scripts/probes/probe_eighth_mu128_centers.cpp) eliminates the
linear equations modulo a small prime. Any integral signed solution reduces to a point
of that kernel. A completely antipodal kernel excludes asymmetry because reduction is
injective on $\{-1,0,1\}$. Otherwise enumerate all ternary values on free coordinates up
to simultaneous negation, rejecting nonternary dependent coordinates and testing integer
balance. Small kernels are tested this way even before all centres have been added. This
is safe because the partial kernel contains the full kernel. The search gives no
asymmetric balanced vector. The small prime is only a filter for integer solutions.

| Filter modulus | Anchor size | Masks covered | Representatives | Enumerated kernels | Maximum nullity | Vectors up to sign | Survivors |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 101 | 4 | 4,495 | 100 | 218 | 5 | 12,178 | 0 |
| 101 | 5 | 31,465 | 454 | 5,133 | 11 | 5,967,852 | 0 |
| 103 | 4 | 4,495 | 100 | 218 | 5 | 12,178 | 0 |
| 103 | 5 | 31,465 | 454 | 5,107 | 11 | 5,967,722 | 0 |

### Excluding the saturated degrees

For $13\le d\le15$, the largest class has size $a\ge9$ and the second size $b\ge7$.
The two largest opposite classes give global invariance of both their signatures.
The face identity then makes every edge invariant. This excludes the two odd degrees.

For $d=14$ first translate head zero to zero. There is no nonzero scalar spline of
degree less than $d$ respecting all six edge constraints and this normalization.
Indeed, take the determinant of that row and each actual row on any triangle containing
head zero. Its degree is less than $2d$, and the $2d$ edge roots force it to vanish.
The two actual rows are independent on each triangle over the function field, so the
purported row vanishes. Apply this to each actual row minus its value at $-X$.
The leading term cancels because $d$ is even and the constraints are preserved.
Thus both actual rows factor through $X^2$, giving a saturated degree-seven quartet
on the 64th roots.

To rule out that last configuration in the named fields, use the
[order-64 crossing census](p2-mca-eighth-window.md#3-the-first-finite-test-of-the-quartet-bound-at-rate-18).
A class of size seven would force a full degree-seven split pencil, impossible after
comparison transfer by the [degree-seven exclusion](dyadic-seven-fiber-descent.md).
All six required ratio comparisons lift, so the four remaining patterns survive the
same crossing and ratio tests as in characteristic zero. The auxiliary modular ratio
filter in that census is also necessary because complex comparisons specialize to that
modulus. Every one of the 56 surviving candidates is present in the saved data before
any rank exclusion. To allow for rank changes in finite fields,
[the rank replay](../../../scripts/probes/probe_eighth_mu64_degenerate.py) tests each
candidate with **all 32 primitive-root choices** at each named prime. Rotations still
preserve rank by linear substitution. Write a scalar spline of degree six with head
zero fixed to zero as $f_i=Z_{0i} g_i$ for $i=1,2,3$. The three remaining classes
give 14 equations on $1+1+5=7$ coefficients. All **1,792 systems per prime** have
rank six, providing a nonzero lower-degree spline. The preceding determinant argument
forbids this at saturation. Therefore degree seven is excluded on the order-64 subgroups
in both fields.

A related consequence concerns the three-collinear-plus-one-transverse attack. A
two-full pencil of degree $m\le15$ on the 128th roots has at most 12 sites in a
third fibre. Otherwise the nine-centre result makes both full locators even.
Passing to the squared variable gives a degree at most seven pencil on 64 sites
with at least seven sites in its third fibre, again impossible. This does not cover
pencils with only one complete fibre or positive-slack quartets.

### Reproduction

From the repository root, the two small-modulus filters, the named-prime rank replay
and the earlier comparison verifier run as follows. The 64-site crossing data are
from the linked census.

```sh
c++ -O3 -std=c++20 scripts/probes/probe_eighth_mu128_centers.cpp -o /tmp/eighth128
/tmp/eighth128
c++ -O3 -std=c++20 -DSECOND_MODULUS scripts/probes/probe_eighth_mu128_centers.cpp -o /tmp/eighth128b
/tmp/eighth128b
python3 scripts/probes/probe_eighth_mu64_degenerate.py
uv run --with python-flint --no-project python scripts/probes/probe_mu128_unit_ellipsoid.py
```

## Linear twists of large minor covers at deficit five

Here we work directly over the algebraic closure of the second prime field.
This is a separate written argument at **positive slack**, conditional on
the [large minor cover description](eighth-large-minor-covers.md) and
the named residual allowances. It does not use a lift to characteristic
zero. Write $n=8k=2^{30}$, $d=k-1$, $H=\mu_n$, $t=3k$. Consider an
overrun with four noncollinear heads, deficits $(1,1,1,5)$, and at most
$R$ labels outside the four assigned populations. Assume the large cover
factorization $V=L M(X) R_0(\phi(X))$ of the head differences, with
$\deg M=1$, $M$ everywhere nonzero as a matrix and generically invertible.
Here $\deg\phi=q$, the downstairs face degree is $m$, the downstairs
row degrees are $m/2$, $mq=2(d-a)$ and $1\le a\le3$.
Below, the letter $R$ counts labels, not a matrix.

Select one fresh site per assigned label on heads 0, 1 and 2, and five
on head 3. At any given head no site can serve two distinct labels.
Write $M_3$ for the fourth population. Each of the first three has at
most $5k+1$ slots, so
$$
               k-R-2\le M_3\le k+1 .
$$
The total unselected slots on the first three heads are at most $R+3$,
by subtracting their combined population from $3(5k+1)$. This counts
one slot at each physical site outside the corresponding core, including
sites that do not yield a finite scalar.

The $2m$ marked parameters downstairs each give one colliding pair.
Each face uses $m$ of them, so the six edge counts are equal on opposite
edges and the three counts incident to any head sum to $m$. Each count
is at most $m/2$ by the degree of a nonzero vector difference. If one
is $m/2$, some difference between 3 and $i$ has constant direction
downstairs. Thus on $C_i\setminus C_3$ the fourth fresh direction is
one linear fractional function of $X$, possibly constant. This set
has at least $3k-1-d=2k$ sites by the polynomial pair bound. An injective
function permits at most $M_3$ selected slots there, and a constant one
at most five, also at most $M_3$. Thus $5M_3\le M_3+3k+5$, impossible
already for $R=20{,}607{,}410$. This excludes every $m=4$ case and
every $m=6$ case except three counts of two.

### Counting collisions between marked fibers

At least $4d-20$ physical double sites exist by the
[face count](eighth-quartet-minor-covers.md#base-points-and-the-row-degrees).
At most $2a\le6$ have a rank drop. Among the others at most $mq$
can belong to the $m$ marked fibers involving head 3. Thus at least
$4d-20-2a-mq=2k-22$ regular double sites have both owners in
$\{0,1,2\}$. On the corresponding $m$ fibers, fresh labels on head 3
are projective directions
$$
                        F_w(x)=[M(x)w]
$$
where $w$ is the fixed downstairs direction from head 3 to the common
owner value. Passing from a direction to a challenge applies the same
projective coordinate change to all of them. Constant maps contribute
at most $5m$ selected slots. Every other map is injective on its fiber.
For a label occurring $r$ times among these latter slots the excess
$r-1$ is at most $\binom r2$. Hence the sum of pair intersections on
the nonconstant fibers is at least
$$
   5M_3-(5k+5-(2k-22))-5m-M_3
            \ \ge\ k-4R-35-5m.                                    \tag{8}
$$
Equal maps on distinct fibers cannot give a collision, since their
source sets are disjoint. For distinct nonconstant maps the relative
map $F_{w'}^{-1}F_w$ is Möbius. Its fixed points are the roots of
$\det M$, because $w,w'$ are independent.

For completeness, a nondihedral Möbius graph $y=(ax+b)/(cx+d)$
meeting $H^2$ in $N$ points has the following stronger bound when
symmetries supply $J$ distinct pairs of cosets of $H$. We exclude
graphs $y=rx$ and $y=r/x$, which either preserve $H$ or have no hits.
When $ad\ne0$, the graph is stable under $(x,y)\mapsto(ry,x/r)$
with $r=-d/a$. When $bc\ne0$ it is stable under
$(x,y)\mapsto(s/y,s/x)$ with $s=-b/c$. Use the images of $H^2$
under these transformations, including the identity. For each distinct
coset pair there are $N$ points on the graph. These have disjoint
abscissas between pairs, since the ordinate is a function of the abscissa.

Take positive integers $A,B,C,D$ with $AC\le n$, $A\le n$,
$A-1+n(C-1)<p$, $D<p$, $JD(A+D-1)<ABC$. Use an auxiliary linear
combination of
$$
              X^i X^{kn} y(X)^{jn},
              \qquad i<A,\quad k<C,\quad j<B
$$
with nonnegative indices. These functions are independent. In a
putative dependence take the lowest $j$ and evaluate orders at a
nonzero finite zero of $y$, replacing $y$ by its reciprocal and
reversing the $j$ indexing if needed. Such a zero or pole exists
for a nondihedral graph. The coefficient at that $j$ would vanish
to order at least $n$, whereas its at most $AC$ distinct exponents
below $p$ give an invertible falling-factorial Vandermonde matrix.

Apply $X(aX+b)(cX+d)\,d/dX$ successively. At stage $l$, after fixing
$X^n,y^n$ the expression is a polynomial of degree at most $A-1+2l$
because both logarithmic derivatives multiplied by the prefactor have
degree at most two. Vanishing of all its coefficients for $0\le l<D$
uses at most $JD(A+D-1)$ conditions. At the counted points the prefactor
is nonzero. Thus the resulting nonzero rational function has at least
$JND$ zeros counted with multiplicity. Clearing denominators gives
$$
              N\le\left\lfloor\frac{A-1+n(C+B-2)}{JD}\right\rfloor.
$$
The [integer verifier](../../../scripts/probes/probe_eighth_mobius_twist.py)
gives caps $3{,}143{,}679$, $2{,}495{,}504$ and $1{,}980{,}875$ for
$J=1,2,4$. Compare (8) with $\binom m2$ times the applicable cap.
The following rows are impossible if every contributing relative map
is nondihedral and admits at least the stated number of coset pairs.

| $m$ | $R$ at most | $J$ at least |
|---:|---:|---:|
| 6 | 20,607,410 | 1 |
| 8 | 2,280,700 | 1 |
| 10 | 2,280,700 | 2 |
| 12 | 397,364 | 4 |

### Antipodal determinant roots in the balanced degree-six case

Use $R=397{,}364$ from the [W1 analysis](eighth-successor-tight-window.md)
and $m=6$, $q=44{,}739{,}242$. The three direction functions $d_i$
from 3 to the other heads downstairs are linear fractional after the
two corresponding common roots are removed. None is constant. Indeed
each pair agrees at the two parameters owned by that pair, where both
vectors are nonzero. A constant would force another constant equal to
it, contradicting generic noncollinearity. All six directions on these
pair marks are distinct since any two marks share an owner, whose
direction function is injective.

If the determinant roots are not $\{0,\infty\}$ then the only possible
nonidentity dihedral relative map is the inversion $\tau(x)=c/x$
having these two roots as fixed points. Thus the roots must be
antipodal and $c\in H$. Such matches form disjoint pairs of marks,
since all directions are distinct. Each supplies at most $q$ pairs.
By (8) and the single-coset bound two such pairs cannot suffice.
For the resulting three pairs, let $T$ be the sum of their selected
intersection sizes. Then
$$
       T\ge k-4R-35-30-12\cdot3{,}143{,}679,
       \qquad 2T>3q.
$$
In particular the two largest pairs give more than $q$ coincidences
together. There is a projective involution $\sigma$ exchanging both
pairs of parameters, as seen by sending the first pair to $0,\infty$
and using an inversion to exchange the other two. Both directions of
each match count. Thus $\phi\circ\tau=\sigma\circ\phi$ at more than
$2q$ distinct sites and hence identically. The third pair has positive
intersection, so it too is exchanged by $\sigma$.

The projectivity $S=M(\tau X)^{-1}M(X)$ is constant in projective
coordinates. Indeed it sends three distinct paired direction values to
their partners as an identity in $X$, by the definition of the relative
maps. For any $i$ the four marks involving $i$ map to four marks with
eight owner incidences, at least three involving some $j$. Thus
$S d_i=d_j\circ\sigma$ by equality of Möbius maps at three points.
Distinctness makes this assignment a permutation of the three owners.

There are at least $k-30$ singleton sites of head 3. Indeed the total
excess $\sum_x(\#\mathrm{owners}(x)-1)_+$ is at most $4d$ by the
face count and at least $2k-22$ of it is already used at double sites
away from 3. Discard the at most two fixed sites of $\tau$, rank drops
at either site (at most $4a$ exclusions), and sites whose partners
belong to all three other cores (at most eight by the same face count).
At each remaining singleton $x$, all three other heads are outside
their cores.
Consider the partner $y=\tau x$.

* If 3 owns $y$, pick $j$ outside its core there. The fresh slot of
  $j$ at $y$ and that of its corresponding $i$ at $x$ determine the
  same direction. Both differences are nonzero because $i,j$ are
  outside their cores. The two slots cannot both be selected. Indeed
  the populations are disjoint, and within any one of the first three
  heads each assigned label uses only one selected slot.
* If 3 does not own $y$ but $j$ does, the fresh slot on head 3 at
  $y$ has the same direction as that on $i$ at $x$. These slots again
  cannot both be selected. At most $5k+5-5M_3\le5R+15$ fourth-head
  slots are unselected.
* Partners with no owner cost at most four further sites by the face count.

Thus at least $k-30-2-4a-8-4-(5R+15)$ singleton sites force an
unselected slot on the first three heads, with at most two charges per
slot. This exceeds $2(R+3)$, a contradiction. In the balanced linear
degree-six case only determinant roots $\{0,\infty\}$ remain under W1.
No conclusion here excludes that case, higher twists, or a birational
minor map.
