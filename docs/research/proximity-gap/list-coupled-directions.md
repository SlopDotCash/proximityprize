# What two neighboring messages remember

Suppose someone shows us just the sets of 33 places where each message
agrees with a word. They conceal every field value. How much of the
word have they already revealed?

There are two freedoms we can never detect. Adding a polynomial of
degree at most 31 to the word adds it to all messages. Scaling the
word scales them all. One way to find every remaining freedom is to
put *all possible words* side by side. Each label now carries a vector.
If a substantial part of this vector word can be explained by a
single scalar function, every possible reconstruction on that part
is determined up to these two freedoms.

This gives an inverse question about interleaving. Why should a large
list force one-dimensional data on most labels? The first indication
comes from sampling three errors. A repeated direction costs us in
this sample, so a large list needs repetitions. The difficulty is that
each message can group its errors in a different way.

Here is a way to compare the groupings. Keep 31 agreements and move
to another message that also has them. Dividing by the polynomial
vanishing on these agreements makes the move a **translation** of all
the remaining error vectors by the same vector. Imagine drawing lines
through two origins, one before the translation and one after. Two
points on the same ray from both origins must coincide, unless they
lie on the line joining the origins. Thus two coarse partitions force
many actual coincidences. A single coincidence can persist for very
few choices of the 31 agreements. Moreover one can make this move
in a way that leaves the distribution of messages unchanged.

The second ingredient treats the line joining the origins. A direction
that works at many sites becomes an exceptional scalar in a line
proximity problem after projection. We can count these scalars even
though the sets of sites overlap. The combination of these two counts
is the proposed contribution. The interpolation and resultant methods
themselves are classical. I have no evidence of priority for the
combination.

## 1. Result

Take $n\in\{254,255,256\}$ labels $S$ in the 256th roots of unity.
Every eligible prize prime $p$ exceeds $2^{254}$ and admits these roots. Write $B=154095187621958656428822154526901524485$.
Take a word $w$ with values in a finite dimensional vector space over
the field. Suppose a collection of at least $B$ distinct vector
polynomials of degree at most 31 each has at least 33 hits on $w$.

**Theorem.** There are a vector polynomial $G$ of degree at most 31,
a nonzero constant vector $H$, a set $A\subseteq S$, and scalar data
$c$ on $A$ such that
$$
 w(x)=G(x)+Hc(x)\quad(x\in A).
$$
The function $c$ does not interpolate in degree at most 31 on $A$.
More than the indicated number of the *given* messages have the
form $G+Hg$, $\deg g\le31$, with exactly 33 hits, all in $A$.

| $n$ | Minimum size of $A$ | Number of such messages exceeds |
|---:|---:|---:|
| 254 | 227 | $0.075B$ |
| 255 | 223 | $0.050B$ |
| 256 | 211 | $0.013B$ |

These bounds require no restrictions on predictions. The proof is
written mathematics using [exact calculations](../../../scripts/probes/probe_list_coupled_directions.py).
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListCoupledDirections.lean)
verifies several parts of the neighboring-message argument. The
theorem as a whole is not formalized.

**Reconstruction corollary.** Suppose the original word $w_0$ and
messages are scalar. Choose one 33-set of agreements for each. Let
$U$ consist of all scalar words that interpolate in degree at most
31 on each chosen set. The definition is linear since the leading
coefficient of the degree-at-most-32 interpolant must vanish.
On one set $A$ as large as in the table, *every* $w'\in U$ satisfies
$$
 w'|_A=(\lambda w_0+q)|_A,\qquad \deg q\le31.
$$
The dimension of $U$ modulo the degree-at-most-31 code is at most
28, 33, 46 respectively. The table's sublist of messages transforms
by the same formula, including at any common query outside $A$.

Indeed stack a basis of $U$ containing $w_0$. It is nonzero since
the zero word has only one message with 33 hits. Interpolate each
component on the chosen sets. The first component ensures distinct
messages. On the resulting $A$ the first component of $H$ must be
nonzero, since otherwise all first-component messages in the
sublist would be equal. Eliminate $c$ using this component. The
result determines each message in the sublist by interpolation.
The dimension estimate follows by allowing all $n-|A|$ other
entries arbitrarily. It also shows that the matrix of the selector
constraints has rank at least $|A|-33$. In fact the restriction of
$U$ to $A$ has dimension **exactly 33**, since $U$ contains the
code and $w_0$, whose restriction cannot be in the code. For
$\lambda\ne0$ the entire pattern of coincidences between the
sublist predictions is therefore intrinsic to the selected sets.
This concerns the interpolating messages. The word values off
$A$ are not determined by this argument. A hit in the original
scalar word can disappear upon stacking.

One cannot simply extend this conclusion to all labels. On any 240
labels there is a product $b$ represented by at least
$\binom{240}{33}/256>B$ selectors. For each such $T$, put
$L_T(X)=\prod_{x\in T}(X-x)$. The scalar word $X^{32}-b/X$ has
distinct messages $X^{32}-b/X-L_T/X$ of degree at most 31.
The remaining labels are completely free. In particular at $n=254$
the quotient dimension can be at least 15.

## 2. Which directions have to be counted?

Write $T$ for the full hit set of a message $f$ with exactly 33 hits.
Group the other $t=n-33$ labels by the line spanned by
$r_x=w(x)-f(x)$. For one line $D$ of class size $s$ let
$$
 A=\{x\in S:w(x)-f(x)\in D\},\qquad |A|=33+s.
$$
Call $(D,f\bmod D)$ a patch. Its support is the entire set $A$.
It includes every message equal to $f$ modulo $D$, with all its
hits necessarily in $A$. We count only patches witnessed this way
by at least one exactly-33 message. As $w$ agrees with $f$ at 33
sites and disagrees elsewhere in $A$, it does not interpolate on
$A$. The direction can be recovered as the span of a nonzero
leading divided difference on 33 labels in $A$, and then the
projected polynomial by interpolation. Each support of size $m$
contains at most $\binom m{32}/33$ exactly-33 messages because
their 32-subsets of hits are disjoint.

We first bound the union of the following two groups.

* All messages with at least 34 hits.
* Exactly-33 messages belonging to no patch of size 153 or more.

Call this union the remaining list. Its size will be below
$0.742B,0.848B,0.968B$ respectively. The cutoff 153 separates
the two methods of counting patches.

## 3. A budget from 36 sites

Use the [three-error calculation](list-fibre-directions.md#2-price-of-a-triple-of-errors)
on each 36-set, keeping only messages with exactly 33 hits there.
The proof uses the quadratic and cubic pencil counts on the full
grid, so deleting up to two sites causes no difficulty.
Normalize by $\binom t3$. Charge a message with at least 34 global
hits the original ordinary or flat rank-one weight in rank one,
and just $2/45$ in higher rank. By the
[omission argument](list-fibre-directions.md#3-adding-the-windows-for-one-message)
each such message earns at least one unit unless it has more than
$n-3$ hits. At most one message can be exceptional.

For a message with exactly 33 global hits use weights $1,1/3,0$
for three, two, one distinct directions, with the following
correction to $1/3$. In a window having two directions all triples
contain the exceptional site. The other two sites of each triple
form a member of a matching of pairs in one quadratic pencil.
For seven or more triples these pairs all have one product or are
all antipodal, by the [pair classification](list-ratio-height.md).
For each of these 257 special matchings containing the repeated
pair of our triple, let $i$ count its pairs inside $T$. Subtract
$$
 d_i=\max(0,1/3-2/(1+i)).
$$
Indeed the other triples' pairs are contained in $T$, so if there
are $j\ge7$ triples the resulting weight is at most $2/j$. Every
other message in that window has weight at most $2/j$ as well,
since $j\le17$. For $j\le6$ no correction is needed. A pair can belong to both types of matching. Subtracting
both corrections is safe since we pay both back.

Here is how to pay back these corrections globally. Give a
32-subset with $i$ pairs in the matching price $p_i$ where
$$
 p_0=0,\qquad p_i=\frac{(d_i-2i p_{i-1})_+}{33-2i},\quad 1\le i\le16 .
$$
Deleting one of the $2i$ paired sites decreases the pair count by
one. The 33 prices thus pay at least $d_i$. For a matching of size
$k$ on $S$ and a 32-subset with $j$ pairs, at least
$32-(n-2k)-j$ edges meet that subset. There are at most
$\min(\lfloor t/2\rfloor,k-32+n-2k+j)$ choices for the exterior
pair and $n-35$ for the exceptional site. There are
$$
 \binom kj\sum_{u=0}^{32-2j}
   \binom{k-j}u2^u\binom{n-2k}{32-2j-u}
$$
such 32-subsets. Sum over all of them, since no subset is used by
two messages. Use the worst allowed $k$ after deleting $256-n$
sites from each full matching. There are 128 of size 127 and 129
of size 128 on the full grid, counting the antipodal matching.

Write $P_n$ for this total correction before normalization. There
are at most $13554688/6$ unordered configurations of disjoint cubic
locators, hence at most 2259114 since the count is an integer.
By the window argument the available budget including this
correction is
$$
 W_n=\frac{2\binom n{36}+2259114\binom{n-9}{27}+P_n}{\binom t3}.
$$
Thus $W_n/B$ is below $0.561216,0.643865,0.738508$ respectively.
Each exactly-33 message earns at least $1-\sum_s D(s)$ in this
budget, summing once per class, where
$$
 D(s)=\frac{\binom s3+(2/3)\binom s2(t-s)}{\binom t3}
     =\frac{s(s-1)(2t-s-2)}{6\binom t3}. \tag{1}
$$
These estimates apply to any subcollection.

## 4. Translate the origin

Retain exactly $B$ messages at the outset. The same argument works
with at most $B$. In the remaining list take only the $M$ messages
with exactly 33 hits. If $M=0$ the window bound suffices. From a
uniform message $f$, delete a uniform pair $Q$ of its hits to get
$I=T\setminus Q$. Choose uniformly a *different* one of these $M$
messages containing $I$, or stay put if none exists. Call the result
$g$. Each transition is symmetric, since the number of choices
depends only on $I$ and the original deletion has probability
$1/528$. Thus $g$ too is uniform. In units of total mass $M$, the
self-transitions cost at most
$$
 J=\binom n{31}/528 ,
$$
since a self-transition requires an $I$ with a unique extension.

For distinct $f,g$ write $g-f=L_I v$, $v\ne0$. This follows by
division and degree. On the exterior of $I$ work in the coordinates
$\rho_x=(w(x)-f(x))/L_I(x)$. The new residuals in these coordinates
are $\rho_x-v$. The two messages have the same patch for the line
of $v$. If its class size is $h$ for $f$, it is also $h$ for $g$,
since each has 33 hits there. Off this patch there are $t-h$
labels. Partition them into rows by direction from 0 and columns
by direction from $v$. Let $P$ count pairs of sites in the same
cell. Such sites have identical $\rho$, since a line through 0 and
a line through $v$ intersect in at most one point off their common
line. Put $P=0$ on self-transitions.

### How many times can the same pair be charged?

Fix $f$ and an exterior pair $x,y$ in one direction. For inclusion
in $P$ we must have
$$
 r_x L_Q(x)/L_T(x)=r_y L_Q(y)/L_T(y).
$$
Thus $L_Q(x)/L_Q(y)$ is fixed independently of the choice of
neighbor after deleting $Q$. The possible $Q$ are a matching
since the fractional linear map $a\mapsto(x-a)/(y-a)$ is injective.
With at least three such pairs, their locators and the locator of
$\{x,y\}$ lie in a common pencil, the kernel of the ratio equation.
By the four-pair classification above they have the same product
or are all antipodal. Writing $t_c$ for the number of pairs in $T$ of product
$c$ and $u_T$ for the number of antipodal pairs there, we get
$$
 528\,\mathbb E[P\mid f]\le
  2\sum_s\binom s2+111\left(\sum_c(t_c-2)_++u_T\right).
$$
Indeed at most 111 exterior pairs can have any one product, and
at most 111 are antipodal.

For all integers $i\ge0$, $3(i-2)_+\le\binom i2$. By the
[second moment on 32-subsets](list-exchange-cycles.md#2-a-second-moment-on-the-32-subsets)
the sums over $f$ of $\sum_c\binom{t_c}2$ and $u_T$ are at most
$543.1B$ and $6.3B$ respectively. This step only uses the full
256-grid. For $M<B$ enlarge the disjoint collection of 32-subsets
to $33B$ arbitrary distinct ones before applying the moment estimate.
All statistics being bounded are nonnegative and each pattern on
$j$ sites in $T$ occurs in $33-j$ of its subsets.

Define
$$
 a(s)=\min(1,s/38),\qquad A_f=\sum_s s\,a(s),\quad
 V_f=\sum_s(s-38)_+,\qquad E_f=\sum_s s(s-38)_+ .
$$
Use $A,V,E$ for their sums over these $M$ messages and
$\mathcal P=M\,\mathbb E P$. Since $\sum_s s^2=38A_f+E_f$,
$$
 528\mathcal P\le38A+E-tM+21120B. \tag{2}
$$

### A failed inequality and its repair

It would be convenient if $A_f+A_g\le280+P/3$ whenever $h=38$.
Consider a $5\times37$ rectangular array with one site per cell.
At $n=256$ it uses exactly the 185 sites off the patch. Then
$$
 A_f+A_g=76+(5\cdot37^2+37\cdot5^2)/38=280+9/19,\quad P=0 .
$$
This is realizable. Take distinct parallelism classes for five
lines through 0 and 37 through $v$ in a plane, all avoiding the
direction of $v$. Use their intersections as the $\rho$ values.
On the common patch outside $I$, take twice 0, twice $v$ and
36 other nonzero multiples of $v$ different from $v$. Set
$w=f$ on $I$ and recover $w$ elsewhere from $\rho$. Both messages
have exactly 33 hits. The error in one proposed proof was to use
the sum of *squares* of row weights to pay for the *sum* of row
weights.

The correction is to treat the first site of a cell separately.
For row and column weights $a,b\in[0,1]$ and integer occupancy $z$,
$$
 \binom z2\ge 3z(a+b-1)-3ab-3a^2b^2. \tag{3}
$$
Indeed $a+b-1\le u=ab$. For $z=0,1,2,3$ check
$3(z-1)u-3u^2\le\binom z2$ directly. The right side then
increases by $z$ while the left side increases by $3u\le3$.

Use weight $a(s)$ on each line of size $s$. The sum of row weights
is at most $(t-h)/38$ and the sum of squared weights is at most
the row score divided by 38, since $38a(s)\le s$. The same holds
for columns. Let $U$ be the combined score off the patch, so the
product of the two sums of squared weights is at most $U^2/5776$.
Put $y=\min(h,38)$ and $b=U+h-y$. Sum (3) over **all** cells to get
$$
 P\ge 3(b-223+y)-3(223-y)^2/1444-3b^2/5776 .
$$
Here $b\le446$. This implies $b+2y\le293+2P/5$.
Indeed if $b+2y>293$, then $217<b\le446$. Subtract
$5(b+2y-293)/2$ from the lower bound on $P$. The resulting
expression decreases with $y$ on $[0,38]$ and is concave in $b$.
At $y=38$ both endpoints in $b$ give a positive result. Hence
$$
 A_f+A_g\le293+2P/5+(h-38)_+.
$$
Here $2h a(h)\le2h$ and $(h-38)_+\le V_f$ for every choice of
neighbor. Use $2t$ instead for the self-transitions. Summing by stationarity
gives $2A\le293M+2\mathcal P/5+V+(2t-293)J$. With (2) this gives
$$
 2602 A\le(386760-t)M+E+1320V+21120B+1320(2t-293)J. \tag{4}
$$

The large numerical constants in (4) serve a simple purpose. They
stop one coarse partition from costing us its full price again at
every neighboring message. Only the classes larger than 38 still
need a separate count.

## 5. Count directions by following a line of words

Here is the interpolation estimate used for the intermediate sizes.
Work over an algebraically closed field $k$ of the given characteristic.
On $N$ distinct sites take scalar data $v_x+T u_x$. A pair
$(\alpha,g)$ is bad if $g$ has degree at most $K$, has at least
$\tau$ hits on $v+\alpha u$, and $u$ fails degree-at-most-$K$
interpolation on the hit set. We count **pairs**, so several
polynomials at the same parameter have to be paid for.

Choose $1\le K<\tau$ and a positive integer $r$. Put
$$
 D=r\tau-1,\quad b=\lfloor D/K\rfloor,\quad
 A_0=(b+1)(D+1)-K b(b+1)/2,\quad R=Nr(r+1)/2 .
$$
Assume $D<p$ and $A_0>R$. Define
$$
 L=\left\lfloor\frac{N\big(br(r+1)/2-(r^3-r)/6\big)}{A_0-R}\right\rfloor .
$$
Then the number of bad pairs is at most
$$
 b\max\{(4K+2)L,N\}. \tag{5}
$$

**Interpolation.** Weight $X,Y$ by $1,K$. We seek a nonzero
$Q(X,Y,T)$ of weighted degree at most $D$ and $T$-degree at most
$L$, vanishing to order $r$ at every $(x,v_x+Tu_x)$ over $k(T)$.
The coefficient of degree $i,j$ after translation has $T$-degree
at most $L+b-j$. For $i+j<r$ these impose at most
$R(L+1)+N(br(r+1)/2-(r^3-r)/6)$ conditions, strictly fewer than
the $A_0(L+1)$ unknowns. Here $b\ge r$.

For a bad pair, sum the orders over its hit set. This gives at
least $r\tau>D$. Factor $Q$ over $k[X,Y,T]$. Orders over $k(T)$
and weighted degrees add under products, so some irreducible factor
$F$ has sum of orders greater than its own weighted degree $d$.
A pure parameter factor has order zero. Every other irreducible
factor has nonzero specialization at $\alpha$, since otherwise
$T-\alpha$ divides it. The translated coefficients that are zero
generically remain zero after specialization. Consequently
$F(X,g(X),\alpha)$ has more roots with multiplicity than its
degree bound $d$, hence is identically zero. In particular
$b_F=\deg_Y F>0$. Write $L_F=\deg_T F$.

**Following a branch.** Set
$$
 \delta=F_Y\partial_X-F_X\partial_Y,\quad P_1=-F_X,\qquad
 P_{i+1}=F_Y\delta P_i-(2i-1)P_i\delta F_Y .
$$
On a simple branch $Y=y(X)$, $P_i=F_Y^{2i-1}y^{(i)}$.
This identity also holds on a specialized polynomial root $g$ even
if $F_Y(X,g,\alpha)$ vanishes identically. Indeed the chain rule
gives $\delta H=F_Y(d/dX)H(X,g,\alpha)$ on the root. Induct in
the recurrence without dividing by $F_Y$. In particular $P_{K+1}$
vanishes there. Its $Y,T$ degrees separately are at most $2K+1$
times the corresponding degrees of $F$ by the same recurrence.

If $F$ does not divide $P_{K+1}$, their resultant in $Y$ is
nonzero by primitivity and has degree in $T$ at most
$(4K+2)b_F L_F$. Use the Sylvester matrix over $k(X)[T]$ with
its generic sizes. At $\alpha$ each distinct common polynomial
root gives an evaluation functional on the target of the Sylvester
map killing the image. There are at most $b_F$ such roots, so
the functionals are independent by Vandermonde. Constant invertible
row operations over $k(X)$ make that many rows vanish at $\alpha$.
The determinant therefore counts at least that many factors
$T-\alpha$, even when the degrees drop on specialization. This
bounds the number of pairs assigned to $F$.

**When the derivative vanishes identically.** Suppose instead that
$F$ divides $P_{K+1}$. It is separable in $Y$ over $k(T,X)$,
since $0<b_F<p$ and it is irreducible there. Choose $x_0\in k$
away from the zeros of the leading coefficient and discriminant
over $k(T)$. At a simple root of $F(x_0,Y,T)$ construct a power
series branch by solving for one coefficient at a time using the
nonzero derivative. Its coefficients lie in a finite separable
extension of $k(T)$. The ordinary derivative of order $K+1$
vanishes, so the coefficients of orders $K+1$ through $p-1$ are
zero. Truncating to degree $K$ gives a polynomial $g_*$ for which
$F(X,g_*,T)$ vanishes to order at least $p$ at $x_0$. Its degree
is at most $d<p$, so it is zero.

Take a finite Galois closure of that coefficient extension.
Irreducibility over $k(T)(X)$ makes the roots of $F$ precisely
the coefficientwise conjugates of $g_*$. At any site of positive
generic order, $F(x,Y,T)$ is nonzero as a polynomial in $Y$,
since $X-x$ cannot divide $F$. Thus the order is at most $b_F$.
As the sum exceeds $d\ge Kb_F$, there are more than $K$ such
sites. At each the leading coefficient cannot vanish, since
all roots are polynomials and $F(x,Y,T)$ is nonzero. One root
takes the value $v_x+Tu_x$. This value belongs to $k(T)$,
so all conjugates take it. They agree on more than $K$ sites
and are identical. Interpolation there gives
$F=Y-g_0(X)-Tg_1(X)$ up to a constant unit, with both degrees
at most $K$. Every assigned pair must have some hit at which
$u_x\ne g_1(x)$, and that site determines $\alpha$ and hence $g$.
This gives at most $N$ pairs for the factor. Summing the two
factor bounds using $\sum b_F\le b$ and $L_F\le L$ proves (5).

### Where shortening enters

Project the vector word to two scalar words $u,v$ over the infinite
field $k$. Choose the projections so $u$ is nonzero on every
direction being counted and the projection to the plane is
injective on each span of two distinct such directions. This
only excludes finitely many proper polynomial zero sets. We
include all nonzero residual directions of the witnessing messages.
Each patch then has a unique scalar $\alpha$ killing its direction
under $v+\alpha u$. The projection of its message gives a polynomial
with hit set exactly the support. The first projection $u$ fails
interpolation there, since it agrees with the projected message
on 33 sites and disagrees on at least one other.

Fix $j\le30$ sites in the support. Subtract from each projected
word its interpolant on those sites of degree below $j$ and divide
the remaining values by the $j$-site vanisher. Use zero and one
respectively for $j=0$. This gives a bad pair at
$N=n-j,K=31-j,\tau=m-j$. Interpolation of the shortened $u$
would undo to interpolation on the original support. For fixed
deleted sites the shortened pair determines the entire support by
its hit set, so different patches give different pairs.
Double count choices of the deleted sites. A bound on the number
of incidences of patches of size $m$ with exactly-33 messages is
$$
 U_m=\left\lfloor\frac{\binom m{32}}{33}\right\rfloor
 \min_{j,r}
 \left\lfloor \frac{\binom n j}{\binom m j}\,
 b\max\{(4K+2)L,N\}\right\rfloor . \tag{6}
$$
We use only admissible choices with $1\le r\le64$. There is no
assumption of disjointness between different supports.

## 6. Combine the charges

Put $x=(2t-57)/(6\binom t3)$ and $z=(786-2t)/(6\binom t3)$.
Then $D(s)\le s(z+xs)$ by $s(s-28)^2\ge0$. For $s\le38$ this
is $zs+38x\,s\,a(s)$. For $s>38$ use the exact excess in (1).
Substitute (4) for $A$ and put $\mu=38x/2602$,
$\beta=1-zt-\mu(386760-t)$. In the remaining list $s\le119$.
Every message with 34 or more hits, except possibly one, earns
at least $1>\beta>0$. The whole remaining list has size at most
$$
 1+\frac1\beta\left[
 W_n+\mu\big(21120B+1320(2t-293)J\big)+
 \sum_{s=39}^{119} U_{33+s}
 \left(D(s)-s(z+38x)+\mu(s+1320)(s-38)\right)_+
 \right]. \tag{7}
$$
The bounds in units of $B$ are $0.741888,0.847207,0.967599$
rounded up. Denote the exact expression (7) by $C_n$.

## 7. The larger patches

Suppose for a contradiction that every patch meeting the size
threshold in the theorem contains at most the indicated number
of exactly-33 messages, rounded down to an integer $P_*$. We
count the other messages in addition to (7).

Two distinct patches meeting in at least 32 sites have distinct
directions. Indeed equal directions would make the projected
polynomials equal. The polynomials agree modulo the sum of their
directions by interpolation, hence their affine families have a
unique common polynomial $G$ by direct sum decomposition. The
intersection of their supports is **exactly** the hit set of $G$.
Conversely a polynomial having at least 32 hits in the support of
a patch belongs to that family by interpolation. Different patches
through $G$ thus have disjoint sets of sites beyond its hits.

For clarity, a set of supports of sizes at least $l$ with
intersections at most $z$ has size at most
$$
 J(n,z,l)=\left\lfloor\frac{n(l-z)}{l^2-nz}\right\rfloor
 \qquad(l^2>nz).
$$
Trim them to size $l$. For $q$ supports the squared sum of site
degrees divided by $n$ is bounded by the sum of squares, which is
at most $ql+q(q-1)z$. This also applies to hit sets of distinct
degree-at-most-31 vector polynomials with $z=31$.

### No polynomial has 144 hits

For each triple
$$
 (l,u,z)=(153,158,90),(159,166,96),(167,175,105),(176,181,117)
$$
consider patches of sizes in $[l,u]$. Those through no polynomial
with more than $z$ hits have intersections at most $z$. The
others have at most $J(n,31,z+1)$ choices of such a polynomial.
For a polynomial with $a\le143$ hits the number of patches through
it is at most $(n-a)/(l-a)\le(n-143)/(l-143)$ by disjointness.
Multiply the resulting bound on patch count by $\lfloor\binom
u{32}/33\rfloor$.

Any three patches of sizes at least 182 have at least
$3\cdot182-2n\ge32$ common sites. The three pairwise common
polynomials then agree on at least 32 sites and coincide. The
union would have at least $3\cdot182-2\cdot143>n$ sites, impossible.
Thus there are at most two. If two, their sizes sum to at most
$n+143$. Maximize the sum of the one or two population bounds
$\lfloor\binom m{32}/33\rfloor$, capped at $P_*$ when $m$ meets
the size threshold. Adding all four intervals and (7) gives the
first column of bounds below.

### A polynomial $G$ has $a\ge144$ hits

Let $Z$ be its hit set. Every patch of size at least 153 contains
$G$ in its family, since $144+153-n\ge32$. Treat separately all
exactly-33 messages for which $f-G$ is a polynomial in a fixed
vector direction, allowing the direction to vary with $f$.

For any such direction the maximal support is $Z$ together with
$d$ sites where the nonzero error from $G$ has this direction.
The 33 hits of $f$ lie there and at most 31 are in $Z$. Consequently
$d\ge2$ and this is a patch witnessed by $f$. At least 31 of the
33 subsets obtained by removing a hit still have at least two
sites outside $Z$. Thus the population for this direction is at most
$$
 c_d=\min\left\{
 \left\lfloor\frac{\binom{a+d}{32}}{33}\right\rfloor,
 \left\lfloor\frac{\binom{a+d}{32}-\binom a{32}-d\binom a{31}}{31}\right\rfloor
 \right\}.
$$
Again cap it at $P_*$ if $a+d$ meets the threshold. Take
$c_1=0$ to allow unused sites. Disjointness gives the upper
bound $F(n-a)$ where $F(0)=0$ and
$F(i)=\max_{1\le d\le i}(F(i-d)+c_d)$.

The remaining messages in this case are already bounded by $C_n$.
There is another bound when $a$ is large. For an exactly-33 message
in this remaining group let $j$ count its hits in $Z$. Divide
$f-G$ by the locator of these $j$ sites. The result has degree at
most $31-j$ and its coefficients span at least two dimensions.
Hence $j\le30$ and any direction can occur at most $31-j$ times
on the $a-j$ sites of $Z$ where $f$ misses. Indeed apply a linear
functional killing that direction and leaving a nonzero polynomial.
The other $n-a-33+j$ exterior sites are unrestricted.

The loss in (1) is discretely convex up to $m=n-a-2$ for the
feasible range here, as checked by second differences. A partition
maximizing its sum can put all unrestricted sites into one class
with $31-j$ sites of $Z$ and pack the other $a-31$ sites in classes
of size $31-j$ with one possible remainder. To see this, the sum
of the largest $k$ classes is at most
$\min(t,k(31-j)+n-a-33+j)$, attained simultaneously by this
partition. Moving units from smaller to larger classes as allowed
by these bounds can only increase the convex sum. Thus with
$(r,b)=\operatorname{divmod}(a-31,31-j)$ the credit is at least
$$
 q_j=1-D(m)-rD(31-j)-D(b).
$$
By removing a hit outside or inside $Z$, the number of such
messages at this $j$ is at most
$$
 R_j=\min\left\{\left\lfloor\frac{\binom a j\binom{n-a}{32-j}}{33-j}\right\rfloor,
 \left\lfloor\frac{\binom a{j-1}\binom{n-a}{33-j}}j\right\rfloor\right\},
$$
omitting the second term for $j=0$. Each feasible $q_i$ gives
the bound
$$
 1+\frac{W_n+\sum_j(q_i-q_j)_+R_j}{q_i}
$$
on the remaining messages including those with 34 or more hits.
The indices run from $\max(0,33+a-n)$ through 30. If empty use
$1+W_n$. Take the minimum with $C_n$, add $F(n-a)$ and maximize
over $a$.

| $n$ | No polynomial with 144 hits, total divided by $B$ below | Some polynomial with 144 or more hits, total divided by $B$ below |
|---:|---:|---:|
| 254 | 0.904557 | 0.988476 |
| 255 | 0.936629 | 0.983032 |
| 256 | 0.983915 | 0.995008 |

Both cases contradict the choice of $B$ messages. This proves
the theorem.

## 8. What this means for physical hits

Use $h=2^{22}$ here, with $Y=X^h$. On the 256 labels the alphabet
of polynomials of degree below $h$ gives exactly the
[complete-fibre formulation](list-fibre-directions.md).
Take any physical word, of any positive width. If $B$ distinct messages of degree below $32h$
each have 33 or more complete fibres and at least $34h$ physical
hits, then more than $0.013B$ of them have the form
$$
 G(X)+H(X)g(X^h),\qquad \deg H<h,\qquad\deg g\le31
$$
with the same $G,H$, exactly 33 complete fibres, and a common
support of at least 211 labels. In particular $H$ is a nonzero
vector polynomial. Among the hits beyond the 33 complete fibres,
at most $h-1$ are at a zero of $H$. Within the support every other
hit would complete the fibre. Hence at least one hit with $H$
nonzero must be on one of **at most 45 external fibres**. Each
physical site there specifies at most one scalar prediction for
$g$ at that label. This also rules out support of size 256 in
this physical application.

The theorem does not bound a scalar list against this union of
arbitrary prediction sets. A physical message can also have many
agreements spread among incomplete fibres. Neither issue is resolved
by the reconstruction corollary. These are two barriers to using
this result for an exact Grand list threshold.

### Reproduction

From the repository root run the following checks.

~~~sh
python3 -B scripts/probes/probe_list_ratio_height.py
python3 -B scripts/probes/probe_list_fibre_directions.py
python3 -B scripts/probes/probe_list_coupled_directions.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ListCoupledDirections.lean
~~~

The first two are the inputs for the small-pencil count. The third
checks the matching corrections, the moment estimate used in (2),
the finite parameter choices for (6), the populations and the
counterexamples. The last checks local vector identities, cell and
score inequalities, and symmetry of the transition. The proofs
connecting these pieces, including line interpolation, are written
here.
