# When three errors determine a direction

## Why keep the vector alphabet?

For an agreement set made of whole fibres, the useful information at a
missed fibre is often discarded. It might have one fewer hit than a full
fibre. It might have no hits. In either case interpolation gives an entire
polynomial describing the error there. Two proportional errors share a
single supply of roots. They also create a degeneracy when sampled
together. The trick is to charge for that degeneracy only in the samples
where it occurs.

Here is the resulting bound for **arbitrary received words**, with a
restriction on the messages counted. It uses the
[cubic ratio theorem](list-ratio-height.md) and two further finite
calculations. It is a written proof with executable checks. The window
argument and the two enumerations have no Lean verification.

Use any prime $p\ge p_{\rm BLS}$ with $2^{30}\mid p-1$,
with $n=2^{30}=256h$, $h=2^{22}$ and
$k=32h$. Rescale a smooth coset to the group and set $Y=X^h$. At any
positive width, write $V$ for the space of vector polynomials in $X$ of
degree below $h$. Interpolation on each fibre $Y=a$ gives a received
value $w(a)\in V$ on the 256th roots. Grouping the coefficients into
blocks gives a bijection from messages to $F\in V[Y]$ of degree below
32. A fibre is **complete** if $r_a=w(a)-F(a)=0$. At every other
label the direction is the one-dimensional subspace spanned by $r_a$.

**Theorem.** For each received word the following two classes together
have size at most $153125267583328368870608141843230550881$.

* Messages with at least 34 complete fibres.
* Messages with exactly 33 complete fibres and at most 26 other fibres
  in any one direction.

There is no condition on the physical hits in this theorem. The upper
bound is below $0.994B$ for
$B=\lfloor p_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.
An overflow at $34h$ physical hits therefore needs at least
$969920038630287558214012683670973605$ messages with at most 32
complete fibres or with exactly 33 and a direction occurring at least
27 times. The distinction matters. The known construction at $34h-1$
can have every missed fibre in the same direction.

## 1. Moving a pencil between fields

For $d\le3$ the [ratio theorem](list-ratio-height.md) gives transfer
for every prime in the theorem. Only this range is needed for both
the complete and sparse results. Here is the stronger statement
available at BLS.

Write $L_A(Y)=\prod_{a\in A}(Y-a)$. Suppose at BLS that
$L_A(u)L_C(v)=L_A(v)L_C(u)$ for $|A|=|C|=d\le5$ on the grid and
$u,v$ outside both sets. This equality survives any common rotation
and any common odd power of the labels. It also holds at corresponding
complex roots and after reduction to the 256th roots modulo 65537.

To see this, divide both sides by $u^dv^d$. The factors now have form
$1-z$, and the products of the $z$ on the two sides are identical.
Squaring and using $(1-z)^2=-z(2-z-z^{-1})$ gives a relation among
inverse-pair chords. The signed count vector $x$ has positive and
negative masses at most $2d$ each. Its squared norm is at most
$2(2d)^2\le200$. By the path metric certificate at radius 272 the
path vector $Px$ vanishes. Expanding each chord in its two children
is a cyclotomic identity, so the squared equation holds over the
complex roots. The negative sign in the unsquared equation is
impossible by reduction back to BLS, since both sides are nonzero
there and $p$ is odd. Apply a Galois automorphism and reduce the
integral equation. Rotation also preserves it by homogeneity.

A pencil here is a two-dimensional linear space of polynomials of
degree at most $d$. Any three distinct monic degree-$d$ members lie
on one affine line in coefficient space. For disjoint split members
$L_A,L_C,L_D$, the displayed ratio equation holds at any two roots of
$L_D$. Conversely constancy of the ratio $L_A/L_C$ on all of $D$
puts the three polynomials in one pencil. Indeed the difference after
scaling vanishes at $d$ roots and cannot be zero identically. Its
leading coefficient is necessarily nonzero.

### Two finite consequences

1. Four or more disjoint pairs whose monic quadratics are in a pencil
   are all antipodal or all have a common product.
2. The number $N$ of unordered triples of disjoint three-sets whose
   monic cubics are in a pencil is at most $\lfloor13554688/6\rfloor$.

Here are reproducible details for the
[enumeration](../../../scripts/probes/probe_list_cubic_pencils.cpp).
Fix a nonantipodal pair of roots of a base member. By rotation and
odd powering their exponents can be taken to be $0,v$ for
$v=1,2,4,8,16,32,64$. There are $16384/v$ unordered pairs of this
type, since the number of possible oriented differences is $128/v$.
The switched configuration satisfies the ratio equations over
the complex roots. Its path differences vanish by the
[odd chord independence test](list-uniform-anchor.md#4-counting-the-exact-coincidences)
after taking squared magnitudes.

Assign fixed unsigned 64-bit weights to the 64 odd leaves and assign
each parent the sum of its children modulo $2^{64}$. The singleton
at 128 has twice the weight at 64. Extend by inversion. Thus each
weight is a linear functional of a column of $P$. Bucket the other
members by the sum of weights of their exponents minus the sum for
the exponents shifted by $-v$. Equal ratios require equal keys.
Collisions can only enlarge the search.

For pairs include the actual ratio over $\mathbb F_{65537}$ in the
key, using the root $3^{256}$. Every bucket of size at least three
has every exponent sum equal to $v$ modulo 256. This property gives
claim 1 upon undoing the normalization. If no base pair is available
all are antipodal.

For cubics take every unordered pair $A,C$ in a bucket with disjoint
roots. In the small field put $x=L_A(1)$ and $y=L_C(1)$. The only
possible monic base is $(yL_A-xL_C)/(y-x)$. Equal $x,y$ is impossible
by the degree argument. The quadratic coefficient determines the
third root once the first two are specified. Test distinctness,
membership, vanishing and the path weights in all three roles.
The candidate counts in order of $v$ are

$$244,\quad600,\quad584,\quad584,\quad584,\quad588,\quad604.$$

Weighting by $16384/v$ gives $13554688$. Each actual configuration
occurs for each of its three base members and at least two
nonantipodal pairs per base member, proving claim 2.

## 2. Price of a triple of errors

Fix a 36-subset $S$ of labels. Consider messages agreeing with $w$ on
exactly 33 of its labels. Their error triples are distinct and two
triples share at most one site by interpolation on 32 labels. Form the
linear map on polynomials of degree at most three

$$
\sigma(Q)=\sum_{a\in S}\frac{w(a)Q(a)}{L_S'(a)}.
$$

The message contributes zero by the leading coefficient formula for
interpolation, since $31+3<35$. Thus the map can be computed from
the errors on any such triple. Interpolation on its three sites shows
that the image is the span of its three error vectors. Its monic
locator lies in the kernel. The following weights are chosen so that
each window spends at most two units, plus an explicit pencil count.

| Directions on the triple | Weight |
| --- | ---: |
| Three distinct | $1$ |
| Exactly two | $2/17$ |
| One, ordinary | $2/45$ |
| One, flat | $1/105$ |

**Rank at least two.** If two errors have one direction and the third
at $u$ another, every kernel polynomial must vanish at $u$. Hence
all triples contain $u$ and there are at most 17, by disjointness of
the remaining pairs. Whenever two triples share one site the two
messages have 31 common correct labels. Their difference is a fixed
vector times the monic vanisher on those labels, so the two exclusive
errors on either triple are proportional. Consequently all triples
in this case have exactly two directions. Their total weight is at
most two.

Otherwise every triple has three distinct directions and the triples
are disjoint. The kernel has dimension at most two, so any three
locators form a pencil. With $j$ triples the total weight is bounded
by $2+\binom j3$.

**Rank one.** Identify the image with scalars and put
$\mu_i=\sigma(Y^i)$. Call this case flat if $\mu_1=\mu_2=0$.
There are at most $\binom{36}2/3=210$ triples by pair packing, which
pays for the flat case.

In the ordinary case fix $u$ and consider triples $\{u,a,b\}$. Their
remaining disjoint pairs satisfy

$$
(\mu_3-u\mu_2)-(\mu_2-u\mu_1)(a+b)+(\mu_1-u\mu_0)ab=0.
$$

If all coefficients vanish, the functional is a multiple of
evaluation at $u$, impossible with three nonzero errors by
interpolation on the triple. Thus these pairs lie in a quadratic
pencil. Four or more imply either a common product, forcing
$\mu_2-u\mu_1=0$, or antipodal pairs, forcing both
$\mu_1-u\mu_0=0$ and $\mu_3-u\mu_2=0$. In each case at most one $u$
is possible since the window is ordinary. The number of triples is
therefore at most $\lfloor(2\cdot17+34\cdot3)/3\rfloor=45$.

Rank zero allows no triple. Each disjoint pencil configuration uses
nine labels. Summing the above inequalities bounds the total weight by

$$
M=2\binom{256}{36}+\lfloor13554688/6\rfloor\binom{247}{27}
=203841376613121628669095696171762977247005256.
$$

## 3. Adding the windows for one message

For exactly 33 complete fibres all $\binom{223}{3}$ triples of other
labels give windows. In units of $1/1785$, a direction of size $s$
costs at most

$$
D(s)=(1785-17)\binom s3+(1785-210)\binom s2(223-s)
$$

relative to full weight. Each triple with two directions is counted
only by its repeated direction. With $A(0)=0$ and
$A(i)=\max_{1\le s\le\min(i,26)}(A(i-s)+D(s))$, each message of the
second class earns at least

$$
G=\binom{223}3-A(223)/1785=158413593/119.
$$

For $34\le r\le253$ complete fibres the number of windows is
$\binom r{33}\binom{256-r}3$. At most $1/34$ of these are flat. Fix
the three errors and **34** complete labels, with union $U$, and omit
one complete label $x$. The error weights in the new moments are
$r_a(a-x)/L_U'(a)$. If two different omissions gave flat windows,
subtraction followed by substitution would give vanishing moments of
orders 1, 2 and 3 for the three vectors $r_a/L_U'(a)$. The three
distinct nonzero error sites give an invertible Vandermonde matrix,
a contradiction. Each original window occurs $r-33$ times in this
averaging. The resulting credit is at least

$$
\frac{2}{45}\frac{33}{34}\binom r{33}\binom{256-r}3
\ \ge\ 7915336/3>G.
$$

At most one message has $r\ge254$ by interpolation. The claimed bound
is $\lfloor M/G\rfloor+1$. Run
[the integer replay](../../../scripts/probes/probe_list_fibre_directions.py)
with the following command. It compiles and runs the pencil enumeration
and checks the weights. The [height replay](list-ratio-height.md#3-integer-verification)
checks the transfer in Section 1 through degree three.

~~~sh
python3 -B scripts/probes/probe_list_fibre_directions.py
~~~

## 4. What a repeated direction buys

Suppose a message with 33 complete fibres has $d$ errors in direction
$H$, represented by a nonzero polynomial vector of degree below $h$.
On $33+d$ labels the projection of $w$ modulo $H$ agrees with the
projection of $F$. The maximal set of these labels, the direction and
the projected polynomial can be recovered from **any** 33 of them
which fail degree-below-32 interpolation. Indeed their leading divided
difference is nonzero and spans $H$. Interpolating 32 of the labels
modulo $H$ now recovers the projected polynomial. Such a witness exists
by taking 32 correct labels and any one of the $d$ errors.

After choosing a lift $g$ of this polynomial, the data on these labels
take the form $g(a)+Hc_a$, with $c_a$ arbitrary scalars. Candidate
messages projecting to it take the form $g+Hf$, with $f$ scalar of
degree below 32. All partial hits on these labels are roots of $H$.
At most $h-1$ physical sites on the entire grid are common zeros of
its components. Hence reaching $34h$ requires a hit outside these
labels where $H$ is nonzero. On any one external fibre $b$, the
received values prescribe at most $h$ possibilities for $f(b)$ at
such a hit.

For example, if the span of the high coefficients of the vector
interpolant of $w$ (degrees 32 through 255) has dimension one, projecting
modulo this line makes $w$ a polynomial of degree below 32 everywhere.
Every message with at least 32 complete fibres has this same projection
by interpolation. Thus only messages with at least 34 complete fibres
from that group can reach $34h$. In dimension zero the same conclusion
follows directly from interpolation.

The scalar data in the general case need not have any prescribed
Laurent form. Bounding the size of the scalar lists that meet these
external sets of values, and accounting for how their label sets
overlap, are still open steps. Fewer than 33 complete fibres also
requires a separate argument.

## 5. Erasing the missed sites together

There is a version of the argument in which **none** of the selected
fibres need be complete. The right objects to remember are the possible
errors of interpolation on a fibre. For a physical site $x$ write

$$
A_x(X)=\frac{X^h-x^h}{X-x}.
$$

Call a member of $V$ supported on $s$ atoms if it can be written as a
sum of at most $s$ such polynomials with vector coefficients. This is
a global definition allowing all $n$ sites. A fibre with $s$ physical
misses has residual supported on $s$ atoms by the Lagrange formula,
since the fundamental interpolant at $x$ is $A_x/(hx^{h-1})$.

**Sparse version.** Fix $0\le d<h/3$. For a collection of distinct
messages choose one 33-set $T$ per message, subject to the following
conditions.

* The $33h$ sites over $T$ contain at most $d$ misses in total.
* On the 223 exterior labels join $a,b$ if some combination
  $u r_a+v r_b$, with $(u,v)\ne(0,0)$, is supported on $3d$ atoms.
  The mean number of edges per message is at most 2752.

Then the collection has size at most
$154094699209435107900114994603637113949<B$. The mean is over
messages, so the second hypothesis allows vertices of arbitrarily high
degree up to the size of the graph. At $d=0$ the nonzero errors form cliques of
proportional errors and any extra complete labels are joined to
every other vertex. This bound and Section 3 use the same
window budget and cannot simply be added to cover a union of classes.

### A different quotient for each comparison

Mark a vertex whenever its residual is supported on $3d$ atoms.
Since a combination may use a zero coefficient, every marked vertex
has degree 222. In a fixed 36-set $S$ consider messages whose chosen
$T$ lies inside $S$, and let $E=S\setminus T$ be the corresponding
triple. **Discard a message from this window** if its triple contains
any marked vertex. This prevents a collision of projected messages.
The cost of discarding it will come from the large degree of the
marked vertex. For **any one, two or
three** retained messages project $V$ modulo the span of all the
missed-site atoms on their respective selected fibres, with all vector
coefficients allowed. Every vector in that span uses at most $3d$
atoms. Each projected message now has exactly the specified three
errors in $S$. Any proportionality between two of its errors in the
quotient gives an edge of its graph.

Two distinct messages cannot have the same $T$, since they would agree
at $33h-2d>32h$ physical sites. Distinct triples cannot share two
labels by the two-message projection and interpolation on 32 common
correct labels. Give each triple weight $1,2/17,2/17,1/105$ when its
induced graph has respectively $0,1,2,3$ edges.

Consider the dimension of the span of the **scalar** monic cubic
locators $L_E$ in the original polynomial space. This span does not
depend on the choice of quotient.

* In dimension at least three, extend any one locator to an
  independent triple of locators from the collection. Project using
  these three messages. The syndrome kills three independent cubics,
  hence has rank at most one. All three errors of the first message
  are nonzero and proportional in this quotient. Its triple is
  therefore a triangle in its graph. Repeating separately for each
  locator gives total weight at most $210/105$.
* In dimension two with an intersecting pair, both locators vanish at
  their common label, hence every locator does. There are at most
  17 triples. Comparing any two in their own quotient, the 31 common
  correct sites force proportionality of the two exclusive errors.
  Each triple contains an edge and the total weight is at most two.
* In dimension two with disjoint triples, the original pencil count
  pays for the excess above two. Dimension at most one costs at most
  one because the locators are monic.

Thus $M$ from Section 2 is still an upper bound. A single projection
for the entire list would have no reason to preserve any errors.
The fact that three messages suffice is important here.

### Counting edges across the whole collection

Count a discarded triple with zero weight. Each message now
contributes one window for every triple of its exterior labels. Multiply the weights by 5355. For a triple with $j$ induced
edges, discard indicator $z$ and scaled weight $w$, direct evaluation
at $j=0,1,2,3$ gives

$$
w \ge 5355-4725j+2957\binom j2-51z.
$$

Indeed $z=1$ requires $j\ge2$. Each edge is in 221 triples. Each pair of edges meeting at one vertex
belongs to just one triple. A vertex of degree $b$ supplies
$\binom b2\ge24b-300$ such pairs, since $(b-24)(b-25)\ge0$ for
integers. At each marked vertex this inequality has slack at least
19000. Each such vertex is in $\binom{222}2=24531$ triples and
$2957\cdot19000>51\cdot24531$. Thus the slack pays for every discard
even when a discarded triple is paid for several times. With $L$
messages and $e$ edges in total the scaled weight is at least

$$
5355\binom{223}3 L-4725\cdot221e+2957(48e-300\cdot223L).
$$

The coefficient of $e$ is negative. At $e=2752L$ the expression is
$7083764577L$, giving the stated bound by division into $5355M$.
Raising 2752 to 2753 loses the comparison with $B$ by this estimate.
The [Lean checks](../../../ArkLib/Research/ProximityGap/Frontier/ListSparseWindows.lean)
cover the projection identities and the population inequality given
the incidence identities and the total weight bound. The
[integer replay](../../../scripts/probes/probe_list_fibre_directions.py)
checks the numerical threshold independently.

### A way to recognize an exterior residual

If a nonzero residual on $Y=a$ is supported on $s<h$ atoms, let $u$
of them be on that fibre and $v$ elsewhere, after combining duplicates
and dropping zero coefficients. If $v=0$ there are at most $s$ misses.
Otherwise, away from the $u$ sites the value is a rational function
with denominator of degree $v$ and numerator of degree below $v$,
because $A_x(X)=(a-x^h)/(X-x)$ there for off-fibre atoms. It is
nonzero as a rational function by its residues at distinct poles.
There are at most $u+v-1\le s-1$ hits, including the $u$ exceptional
sites. Thus a label with at least $3d$ hits and more than $3d$ misses
is automatically unmarked.

Dispersion remains a real condition. For example, start with the zero
message, introduce one miss in each of 33 selected fibres and on all
other fibres use the same nonzero polynomial vector with $h-1$ roots
in one exterior fibre. Change 34 of its nonzero values on another
exterior fibre to zero. This gives exactly $34h$ hits and no complete
fibre. The unchanged exterior residuals form a clique of size 222.
This example concerns one message. It says nothing about the number
of such messages that can occur together.
