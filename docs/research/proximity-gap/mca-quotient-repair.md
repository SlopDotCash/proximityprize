# Recovering challenges after the core becomes joint

There is a problem with trying to recognize a large quotient by
trimming away a few extra hits. Those hits can be the only reason
the challenge was genuine. The remaining core can admit a joint
explanation, so the challenge there is completely arbitrary.
A projection preserving failures of joint interpolation has
nothing to preserve.

But a joint core has something a nonjoint core lacks. Its entire
affine family of messages is available. One disagreement outside
the core can select a new challenge from that family. We can
project the quotient channels with a functional varying linearly
in the physical coordinate. Two different outside sites can then
be tested independently. This recovers distinct challenges even
if their old names were lost.

There is a second issue. The lift introduces blanks spread
across many fibers. It need not leave even **one** fiber
intact. A useful way to certify that the new witnesses are
genuine is to recover the old discrepancy in a basis in which
each blank damages just one coordinate. Two errors on different
fibers cannot represent the same nonzero syndrome.

## 1. Statement on a partition into fibers

Set $m=2^{22}$, $n=256m$, $k=128m$ over the BLS scalar
field $F$, and $A=132m+g$ with $g=2451$ or $2452$.
Use the [maximum of total excess](mca-excess-rigidity.md#1-total-agreement-above-the-dimension)
$W$ over up to $M=\lfloor |F|/2^{128}\rfloor+1$ distinct
genuine labels of score at least $A$. Both the labels and the
received pair can change. For this statement a starting family
need not be maximal.

Suppose $L\le M$ labels of one pair have genuine full hit sets
$S_i$ of size at least $A$ on an injective grid. Inside $S_i$
mark a core $C_i$ of size **exactly $132m$**. Suppose each core
consists of the same fixed $z<k$ sites, plus some complete fibers
of one rational map $\phi=P/Q$ of degree $d$ over $F$.
These fibers avoid the fixed sites and consist of $d$ distinct
grid points each. Assume $d$ divides $2m$ and $r$ is a positive
integer with
$$
              (n/d)r\le d-2,\qquad (124m/d)r\ge g.
$$
Then
$$
             W \ \ge\ L\left(1-\frac rd\right)
                       \left(4m+\frac{124m}{d}r\right).         \tag{1}
$$
In fact at least $L(1-r/d)$ new genuine challenges can be
obtained, each with score at least $132m+(124m/d)r$.

| $d$ | $r$ | New hits beyond $132m$ | Lower bound on $W/(mL)$ for $L>0$ |
|---:|---:|---:|---:|
| $m/4$ | 1023 | 507408 | 4.11695 |
| $m/2$ | 4095 | 1015560 | 4.23384 |
| $m$ | 16383 | 2031492 | 4.46682 |
| $2m$ | 65535 | 4063170 | 4.92991 |

At a maximum, for example, a subfamily of average score at most
$132m+m/16$ with cores of degree $m$ carries less than
$90.949\%$ of $W$. At $2m$ the corresponding fraction is less
than $82.406\%$.

## 2. Even scattered blanks preserve a scalar obstruction

Make a target change so all grid values of $\phi$ are finite.
For $u$ marked quotient values take their $u$ complete fibers.
Let $a$ be a scalar word on these values, with $u\ge\ell+2$.
Suppose a polynomial $R$ of degree below $d\ell$ equals
$$
                  Q(X)^{\ell-1} a(\phi(X))
$$
on all but at most $d-2$ physical sites of the fibers. Then
$a$ is interpolable in degree below $\ell$ on the entire set.

To see this, write the basis of the degree-below-$d$ polynomials
using the [divided differences](mca-simultaneous-correction.md#the-coordinate-system-on-a-complete-fiber)
$$
           H_x(X)=\frac{P(X)Q(x)-P(x)Q(X)}{X-x}
$$
for the erased sites $x$, extended arbitrarily. These polynomials
are independent even across different fibers. Indeed their
coefficient map on $(1,x,\ldots,x^{d-1})$ is invertible since
one complete fiber maps to a basis. The Vandermonde determinant
then applies to any at most $d$ distinct sites.

Use this basis $H_j$ to expand
$$
       R(X)=Q(X)^{\ell-1}\sum_{j=1}^d H_j(X) r_j(\phi(X)),
                          \qquad \deg r_j<\ell.
$$
The degree bound and evaluation on $\ell$ complete fibers
give the expansion by dimension. Write $1=\sum c_j H_j$.
Each $r_j-c_j a$ vanishes everywhere except possibly at the
one quotient site of its own erasure. This follows because
$H_x$ represents a multiple of the unit vector at $x$ on
its own fiber.

Modulo degree-below-$\ell$ polynomials, the unit vectors at any
two distinct quotient sites are independent. A polynomial
supported there would vanish at $u-2\ge\ell$ other sites.
So if the class of $a$ were nonzero, every nonzero $c_j$
would have to belong to an erasure over the **same** quotient
site. This would express the constant 1 by polynomials all
vanishing at a surviving point on that fiber. This proves
the assertion.

## 3. Recovering one challenge per surviving request

First subtract a polynomial pair interpolating the received rows
on the $z$ fixed sites and divide by their vanisher, transforming
each message accordingly. This shortens to dimension
$k-z=d\ell$. Jointness on any core, or on the old full set,
is equivalent before and after shortening. The number of hit
fibers on a core is $\ell+4m/d\ge\ell+2$.

In the remaining grid partition the sites into blocks of size
$d$. Each fiber used by some core is a block. Partition the
unused remainder arbitrarily, possible since $d\mid z$.
At each used fiber encode the two received rows by their
$d$ coordinates in
$$
              Q(X)^{\ell-1}\sum_{j=0}^{d-1}X^j a_j(\phi(X)).
$$
For a polynomial message in dimension $d\ell$ its coefficient
functions are polynomials of degree below $\ell$, by the basis
argument in Section 2. For arbitrary received rows take this
as a separate invertible change of coordinates on each fiber.

Classify the labels according to their shortened cores.

* A nonjoint core keeps its label and message.
* For a joint core let $P_i,R_i$ be its unique polynomial pair.
  The old message is $P_i+t_iR_i$. Choose a site $x_i$ of the
  original full hit set at which the received pair differs
  from this polynomial pair. This is possible by genuineness.
  Its second-row discrepancy is nonzero, since the fold hits.
  This site lies outside the core.

Number each block by the same $d$ slots. Choose $r$ slots
and let $B$ be the union of these slots over all blocks.
Discard joint-core labels whose $x_i$ lies in $B$. Averaging
over the slot choices leaves a choice retaining at least
$L(1-r/d)$ labels. Every core gains exactly $(124m/d)r$
new sites from $B$, independent of that choice. Also
$|B|\le(n/d)r\le d-2$.

Replace the coordinate row $(1,X,\ldots,X^{d-1})$ by
$$
                         \lambda_0+X\lambda_1
$$
with $\lambda_0,\lambda_1\in F^d$ free. Apply this change
linearly to every polynomial message or explaining pair and
to both received rows on used fibers. On unused sites keep the
shortened received values. Call this operation projection.
Each projected polynomial has degree at most $d(\ell-1)+1$.
At a joint core use the **projected pair** to form the message
at the new challenge, chosen to give a hit at $x_i$. Thus if
the two projected discrepancies there are $a_i,b_i$,
the challenge is $-a_i/b_i$.

We can make these choices simultaneously.

1. At a nonjoint core, at least one original received channel
   on one row has no explanation of degree below $\ell$.
   Otherwise the channels combine to a joint pair. Projection
   with $\lambda_1=0$ onto such a channel cannot give even a
   single-row explanation in dimension $d\ell$ off $B$, by
   Section 2. Thus the projections giving a joint explanation
   off $B$ lie in a proper linear subspace. Use one nonzero
   linear test for each such core.
2. At $x_i$ the projected discrepancies are affine in the
   projection parameters. For a used fiber, prescribe
   $\lambda_0+x_i\lambda_1=(1,x_i,\ldots,x_i^{d-1})$.
   This reproduces the original discrepancies. At an unused
   site the received values are already correct and this
   prescription reproduces the explaining pair as well.
   Thus $b_i$ is not identically zero.
3. For any two requests at different sites the two prescriptions
   can be met simultaneously by linear interpolation. At the
   same site a single prescription works. In either case the
   determinant of the two discrepancy pairs is nonzero for
   this choice since the old labels are distinct. The same
   argument separates one moving label from a fixed label.

These are nonzero polynomial tests of total degree in aggregate
at most $L+2\binom L2\le M^2<p$. Their product is nonzero at
some choice over $F$, by successive univariate interpolation.
This argument only prescribes two evaluations **to check one
factor at a time**.

Multiply by the vanisher of $B$ and restore the fixed sites
as zeros using their vanisher too. The resulting messages have
degree at most $d(\ell-1)+1+d-2+z=k-1$. A joint explanation
on the new hits would divide by both vanishers. For a nonjoint
core this contradicts test 1. For a joint core the divided
polynomial pair agrees with the projected pair at more than
$d\ell$ surviving core sites. Hence it equals that pair and
cannot explain the nonzero discrepancy at $x_i$.
This proves (1).

## 4. One core can supply many challenges

A finer count is possible if we need only the new challenges.
The following test starts from the two received rows on the
quotient fibers after shortening. Fix a collection of cores,
including their specified common sites. Designate all the
fibers used by these cores as blocks with prescribed received
channels. Other blocks are free. The rows on the free blocks
may be chosen afresh.

Let $G_0$ count distinct projective challenges with a
nonjoint core and a folded message there. For a joint core
and a **prescribed** fiber $y$ outside that core, form the
linear map
$$
                D_{iy}:(F^d)^*\longrightarrow F^2
$$
given by testing the two discrepancy columns at $y$ against
the same functional. The columns are the received channels
minus the channels of the joint polynomial pair. Use the
same basis of channels at every fiber.

* A rank-one map gives one projective challenge, the fold
  annihilating its image. Include every distinct such challenge
  not already counted in $G_0$. Write $G_1$ for this count.
* At each $y$ let $b_y$ count rank-two maps up to common
  nonzero scalar among all the joint cores. These give
  **$(d-r)b_y$** challenges from this fiber.
* For each nonblank site $x$ of a free block, put $a_x$ equal
  to the number of distinct pairs of explaining channel vectors
  evaluated at $\phi(x)$, among the joint cores. These give
  **$a_x$** further challenges.

There is one pair with at least
$$
       \min\left(M,\ G_0+G_1+(d-r)\sum_y b_y+\sum_x a_x\right)   \tag{2}
$$
genuine challenges at the higher score in Section 1.
Here any fixed blank pattern with $r$ slots per block works.
One may use repeated cores with different nonjoint challenges.
For a joint core the polynomial pair is unique.

Indeed, take any up to $M$ of these requests. Use the same
projection and reselect challenges by one discrepancy each.
We work projectively, requiring a nonzero output by a single
nonzero component test when needed. For a rank-one request
choose one surviving site of the given fiber. A rank-two
request uses each surviving site separately. At different
sites the two test functionals can be chosen independently.
A rank-two output can then avoid any one prescribed direction.

At a shared site, two rank-two matrices $D,D'$ giving
proportional outputs for every test must be proportional.
Take two inputs mapped by $D$ to the two coordinate vectors.
Their sum shows the scalars for $D'$ on those inputs agree.
Adding either input to a kernel vector shows $D'$ kills
$\ker D$ too. Thus the determinant test for two different
classes is nonzero. A rank-two and rank-one request at that
site can be separated by surjectivity and the nonzero test
for the rank-one output, or by the same matrix argument.

On a free site take its two received values as additional
independent variables before the common vanisher is applied.
If two explaining channel pairs differ there, some choice of
test functional separates their evaluations since $Q(x)\ne0$.
The free received point can avoid the line through the two
resulting points of $F^2$. At distinct free sites the received
values can be chosen independently. This proves nonvanishing
of each new determinant test. The total degree bound and the
genuineness proof of Section 3 apply verbatim. Finally use a
single invertible change of the two rows to make all selected
challenges finite, possible since there are fewer than $p$.
The resulting linear combinations preserve agreement and
joint interpolation.

For example, at $d=m$ every rank-two class at a prescribed
fiber contributes **4,177,921** requests to (2). Any hypothesis
excluding failure at the higher score forces the entire
expression inside the minimum, apart from $M$, below $M$.
There is no corresponding multiplication for rank-one
discrepancies.

## 5. Recovering the partition from arbitrarily trimmed masks

Suppose now the grid is $\mu_n$ and $W\ge M(A-k)$.
Take any subfamily of $L$ labels as in Section 1, but initially
only mark sets $T_i\subseteq S_i$ with $|T_i|\ge132m$.
Their sizes can differ. With $K=\overline F$ let
$$
       \mathcal L=K(Z_{T_i}/Z_{T_j}:i,j),\qquad
       d=[K(X):\mathcal L].
$$
If $d\ge6m/7$ then
$$
                           W\ge4.46682m L.                       \tag{3}
$$
In particular at a maximum a subfamily with average full score
at most $132m+m/16$ and weight at least $90.949\%$ of $W$
cannot have such a quotient, **even after the trimmings**.

Here are the details. Whenever at least $k$ sites are common
to a group of marked sets, its labels lie on one affine line
of messages and number at most $n-k$. Indeed, interpolate
the two received rows on $k$ of the sites. Each full witness
needs at least one hit where these two polynomials disagree
as a pair with the received rows. Each of the $n-k$ remaining
sites can supply this for at most one label.
This handles the constant field case, and allows us to assume
the common set has size below $k$.

As in [the full-locator proof](mca-excess-rigidity.md#5-the-full-hit-locators-generate-the-rational-function-field),
Lüroth gives a degree-$d$ map. Every varying fiber is complete
except possibly the fiber containing infinity. Split the
labels by inclusion of that fiber's finite grid points. Inside
each of at most two classes keep the common sites and trim to
the same minimum number $j$ of complete fibers sufficient to
reach $132m$.

If the pair correspondence has an independent component,
[equation (4) of the fiber bound](mca-fiber-compression.md#from-ratios-to-complete-fibers)
gives at most $2n/(7d)+34$ complete fibers for $d\le n/6$.
For larger $d$ there are at most five. In the three successive
ranges ending at $m$, $4m/3$ and $n$, take respectively
$$
             (t,q)=(119,4),\quad (107,3),\quad(88,0)
$$
where $t$ bounds the number of fibers and $q$ is the number
we can forget since $qd\le4m$. If $j<q$ the common sites
alone suffice. Otherwise each $(j-q)$-subset lies in at most
$n-k$ selected $j$-subsets, counting multiplicities. The
[shadow bound](../../../ArkLib/Research/ProximityGap/Frontier/McaFiberCompression.lean)
therefore gives
$$
      L\le2(n-k)\binom{t+q}{\lfloor(t+q)/2\rfloor}
                          \bigg/\binom{t+q}{q} < 0.584 M .
$$
This suffices for (3).

In the remaining case, if no complete fiber varies then the
same two-class argument suffices. Otherwise every deck map
preserves the grid and we have a cyclic or dihedral quotient
of dyadic degree, defined over $F$ by the
[group argument](mca-fiber-compression.md#when-the-curve-has-only-group-components).
The infinity fiber is disjoint from the grid. For $d\ge4m$
there are at most 64 complete fibers, giving $L\le2^{64}(n-k)$.
That leaves $m$ and $2m$. Round the common set down in size
to a multiple of $d$ by deleting common sites. Since $132m$
is divisible by $d$, there are still enough complete fibers
in each mask to give a core of exactly this size. Apply
Section 1. At $d=2m$ in the group case we get the stronger
$W\ge4.92991mL$.

## 6. Where the method stops

The [eighth-root construction](mca-concurrent-lines.md#2-one-scale-per-group)
has ordinary cores of size $132m-1$. After shortening, a
dimension of the form $d\ell+1$ can leave a single coefficient
polynomial of degree $\ell$ in the quotient coordinate.
Its pullback uses all the available physical degree already.
Deleting that channel can cause **every** joint-core projection
test to vanish. No step here excludes this case, nor does the
argument force an arbitrary family to have large quotient index.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaQuotientRepair.lean)
checks the interpolation repair from its coordinate hypotheses,
the two-site test and determinant criterion, the common-slot
averaging lemma, proportionality of maps for a shared test, the
field budget and the two main numerical weight implications.
The construction of the basis, polynomial avoidance, assembly
of the projection, and geometric reduction are written proofs.
