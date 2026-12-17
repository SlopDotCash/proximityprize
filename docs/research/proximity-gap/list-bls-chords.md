# The cost of changing a path at a split prime

## What the tree measures

Take two very different descriptions of an agreement set. One records
the roots selected on each circle. The other records what a product of
linear factors looks like from one more point of the circle. Over the
complex numbers, the latter description reveals the ancestor counts on
a binary tree of inverse pairs. In the prime fields of the prize this
conclusion is dangerous. An entire set of conjugates has collapsed to
one value. Even very small supports can acquire new
[modular identities](list-cyclic-inverse.md#6-reduction-at-a-single-prime).

The important question turned out to be how expensive a new identity
is **in sites**. An ancestor near the root appears in every path. Using
the ordinary squared length of the path vector charges that one choice
64 times. Instead ask for the cheapest real occupancies producing a
specified change of path counts. The answer is an inverse Gram matrix.
On this tree it has a particularly simple description. Split the leaves
in halves, contrast the halves, and repeat within each half. The price
of each contrast depends only on its depth.

This is enough to perform a finite calculation at the actual BLS scalar
prime. It proves an inverse theorem for all sets through size 68 on
the order-256 quotient. It also limits **every** size to at most five
path vectors for fixed product and one nonzero evaluation. The next
step uses the signs of the chosen roots to control the number of ways
of realizing each path vector. Finally, comparing the high and low
terms of the residual recovers a common rational function for a family
with scattered misses.

The inverse-pair tree and the site allocation problem originate in the
[existing pole construction](pole-palette.md). The new ingredients here
are the cost of a relation in the path metric, the finite certificate
for that metric, and their combination with a two-layer estimate for
the orientation signs and a rational reconstruction argument. These
claims describe the changes from the repository's previous treatments.
They do not assert priority over the literature.

## 1. Production consequences

Let $p$ be the BLS12-381 scalar prime and $B=\lfloor p/2^{128}\rfloor$
its budget. Use $n=2^{30}=256h$, $h=2^{22}$, a smooth multiplicative
coset normalized to $\mu_n$, and $Y=X^h$. Write $k=mh$ and $t=m+1$.
The statements allow arbitrary positive interleaving width. Interpreting
the received symbols and polynomials as vectors suffices throughout.

| Rate | $t$ | Hits tested | Bound on messages in the class below |
|---|---:|---:|---:|
| Eighth | 33 | $34h$ | $256n\cdot4\,096\,292\,960\,370\,091\,111\,390$ |
| Quarter | 65 | $66h+h/2$ | $117\,801\,512\,387\,592\,376\,656\,515\,024\,270\,630\,191\,104$ |

Both bounds are below
$B=154\,095\,187\,621\,958\,656\,428\,822\,154\,526\,901\,524\,485$.
These are the agreement counts one site above the corresponding
[over-budget examples](grand-list-experiments.md).

**Class bounded in the table.** Let $W$ be any received word. Fix
arbitrary vector polynomials $g,H,G$ of degrees below $k,h,h$,
respectively, and use the reference word
$$
 W_0(X)=g(X)+H(X)Y^m+G(X)/Y.
$$
Count messages that have the indicated number of agreements with $W$
and also have at most $h/2$ misses against $W_0$ in some union of
$t$ fibres of $Y$. Each message can choose its fibres and its missing
sites separately. The reference word need not equal $W$.
In particular, a word obtained by up to $h/2$ arbitrary symbol changes
from $W_0$ cannot give an over-budget sublist at the indicated hits
using $t$ full agreement fibres per message.

The table also applies directly to the rational families in Section 5.
At eighth rate the first failure **within the ordinary reserved-fibre
construction** is exactly $n-34h+1=931\,135\,489$ errors, even if the
received symbols are chosen independently at every site. This means
that the construction achieves a failure there, and the preceding
error count is safe within that family. At quarter rate the same method
bounds the extra agreements beyond $66h-1$ in the indicated class by
$1\,603\,214$, below the $2\,097\,152$ needed even to tie the cubic
witness.

**Open step.** The table does not show that an over-budget list on an
arbitrary word has the required concentration. Even the elementary
statement that $34h$ hits must contain a complete fibre is false as a
statement about sets. The unrestricted first-failure integers remain
open.

## 2. The arithmetic of a change in the tree

Take $\zeta=7^{(p-1)/256}$ and
$U_j=(1-\zeta^j)(1-\zeta^{-j})$. For a subset $T$ of the quotient
group write $L_T(Y)=\prod_{a\in T}(Y-a)$. First exclude $1$ from
$T$. The $127$ inverse pairs have representatives $1\le j<128$.
The root of the tree is 64 and the children of $2b$ are $b,128-b$.
There are 64 odd leaves. Write $x_j\in\{0,1,2\}$ for pair occupancies
and $x_*\in\{0,1\}$ for membership of $-1$.

Let $P$ map these 128 numbers to the 64 path sums, including each
leaf itself, with an additional $2x_*$ in every sum. Indeed
$U_{2b}=U_b U_{128-b}$ and $U_{128}=4=U_{64}^2$. Therefore
$$
 \frac{L_T(1)^2}{L_T(0)}
 =\prod_{j\ {\rm odd},\,1\le j<128} U_j^{(Px)_j}.
$$
There is no unknown sign in this formula. For a single factor the
ratio is $(1-a)^2/(-a)=(1-a)(1-a^{-1})$.

All the $U_j$ are squares. Write $M=(p-1)/2$ and choose the logarithms
$\lambda_j$ with $7^{2\lambda_j}=U_j$. Let
$$
 \Lambda=\{v\in\mathbb Z^{64}:\textstyle\sum_j\lambda_jv_j=0\bmod M\},
 \qquad D=(PP^\top)^{-1}.
$$
When the constant terms and values at one agree, $v=P(x-x')$ belongs
to $\Lambda$. The same test applies at any other nonzero quotient
label $y$ with $L_T(y)\ne0$. Rotate all sites by $y^{-1}$, using the
fact that the sets have fixed size.

**Certificate.** Every nonzero $v\in\Lambda$ has $v^\top Dv>272$.
The proof by exact finite calculation is in Section 3.

**Why this gives an inverse theorem.** Put $z=Dv$. Then
$P^\top z$ is a preimage of $v$ orthogonal to the kernel of $P$.
The squared norm of any preimage therefore dominates $v^\top Dv$.
For two sets of size $t$,
$$
 v^\top Dv\le\sum_i(x_i-x'_i)^2\le
 2\sum_i(x_i+x'_i)=4t.
$$
Here the singleton is counted once in the cost of the input. Thus
the path vector is uniquely determined through $t=68$. By taking
complements among the 255 permitted roots, this holds also for
$t\ge187$.

**All sizes.** Centre the pair coordinates at one and the singleton
at $1/2$. The maximum squared projected length over this box is
$43180/383$. Here is an integer recurrence for the bound. A convex
quadratic takes a maximum at a corner. For subtrees of $s$ leaves
tabulate the maximum contribution from all internal Haar contrasts,
indexed by the sum of the $s$ centred path values. Start at
$s=1$ with $A_1(\pm1)=0$. For child sums $l,r$ update the entry at
$l+r\pm s$ by taking the maximum with
$$
 A_{s/2}(l)+A_{s/2}(r)+(l-r)^2/(s(s-1)).
$$
Finally maximize $A_{64}(x)+(|x|+64)^2/(64\cdot383)$ over $x$.
Section 3 derives the weights. For $a\ge2$ different paths in one
label, sum the pair distances and subtract their squared centroid.
This gives
$$
 272\binom a2 < \sum_{i<j}\|v_i-v_j\|_D^2
 \le a^2\frac{43180}{383}.
$$
It fails at every $a\ge6$. This argument counts distinct paths only.
It does not bound each path's population by five.


## 3. Replaying the certificate

Run the [verifier](../../../scripts/probes/probe_list_bls_chords.py)
with its [basis](../../../scripts/probes/list_bls_chords_basis.txt)
and [integer enumerator](../../../scripts/probes/probe_list_chord_radius.cpp).

    python3 -B scripts/probes/probe_list_bls_chords.py --wide

Without the flag a Python-only replay checks squared radius 136 and
the eighth-rate estimates. The larger calculation uses a C++17 compiler
with 128-bit integer support. The compiler writes to a temporary directory.

**Basis.** The verifier uses prime-power lifting and baby-step giant-step
to find the logarithms, checks each by modular exponentiation, and
checks that the logs and $M$ have gcd one. It checks the stated
factorization of $p-1$, the generator tests and the order of $\zeta$.
We use the given BLS prime, as in the
[existing field certificates](full-prize-review.md).
Consequently the kernel has index $M$. Every basis row is tested in
the kernel and the determinant of the ordinary Gram matrix is verified
to be $M^2$ by exact fraction-free elimination. Those two facts certify
equality with the kernel. Lattice reduction was used to find short
basis rows. Any algorithm giving rows passing these tests suffices.

**Metric.** Order the leaves by visiting the first child before the
second. Each column of $P$ except the last is the indicator of one
complete block of leaves, and the last is twice the constant column.
For a block of $s=2,4,\ldots,64$ leaves, put $+1$ on its left half
and $-1$ on its right half. This vector is an eigenvector of $PP^\top$
with eigenvalue $1+2+\cdots+s/2=s-1$. The larger blocks see sum zero.
The constant vector has eigenvalue $1+2+\cdots+64+4\cdot64=383$.
All these vectors are orthogonal. Thus the cost is the sum of squared
contrasts divided by $s(s-1)$ plus the squared total divided by
$64\cdot383$. This also proves the recurrence of Section 2.

**Enumeration.** For basis coefficients $u_i$ the exact squared cost is
$$
 \sum_i d_i\left(u_i+\sum_{j>i}\mu_{ji}u_j\right)^2 .
$$
The positive $d_i$ and the triangular coefficients come from symmetric
fraction-free elimination on the scaled metric Gram matrix. In the
wide check set $A=2^{24}$, $d'_i=\lfloor A d_i\rfloor$ and
$c_{ji}=\lfloor A\mu_{ji}\rfloor$. Before enumeration, bound $|u_i|$
in descending order by
$$
 b_i=\left\lfloor
 \frac{\sqrt{272 A^3/d'_i}+\sum_{j>i}(|c_{ji}|+1)b_j}{A}
 \right\rfloor .
$$
The bound follows by ignoring all other nonnegative summands. Taking
the integer square root before the final floor is exact here.

At a search node put $e=\sum_{j>i}|u_j|$ and
$q=\max(0,|A u_i+\sum_{j>i}c_{ji}u_j|-e)$.
The true summand is at least $d'_i q^2/A^3$. The C++ loop charges
$\lfloor d'_i q^2/2^{56}\rfloor$ in units of $2^{-16}$. This rounds
in the safe direction. On either side of the nearest integer interval
the charges are nondecreasing, so after the first overrun the rest of
that side can be skipped. The first nonzero coefficient may be taken
positive by symmetry. The test $q\ge16A$ already costs at least 512
in ordinary units, since $d'_i\ge2A$. Input checks enforce
$\sum b_i<2^{30}$, $|c_{ji}|\le A$ and $d'_i<1024A$. All signed
accumulations fit within 64 bits, and the product before the shift
fits in 128 bits. The only surviving full vector was zero. The wide
run visited 1,355,708,509 nodes. A separate directed-rounding
calculation at a different precision visited 1,365,304,753 nodes
with the same conclusion.

## 4. How many selectors can one extra symbol serve?

Fix a size, product and a nonzero locator value at a fixed quotient
point $y$. Rotate to $y=1$. Below size 69 the path vector is now
fixed. The following count works for an arbitrary, possibly very
nonuniform vector.

Give a selection weight $z^{|T|}$, $0<z<1$, and let
$$
 F_0(v)=[v=0],\quad
 F_{j+1}(v)=F_j(v)^2+2z F_j(v-1)^2+z^2 F_j(v-2)^2 .
$$
For a constant path target $v$ on a seven-level tree the weighted
mass including the optional opposite point is
$F_7(v)+zF_7(v-2)$. Denote its maximum by $M(z)$. For any path target
the mass is at most $M(z)$, by the following slightly more general
form of the [tree Hölder argument](new-quotient-limits.md).

At each node allow arbitrary nonnegative local weights for
occupancies $0,1,2$. For each leaf take a regular tree with the weights
on that leaf's own path copied across each corresponding level.
Use the leaf's prescribed target everywhere on that regular tree.
The actual total is at most the geometric mean of those regular
totals. Indeed at a node first condition on the root choice. Each
child contributes the geometric mean bound on its leaves, with
the target reduced by the root occupancy. Together the two child
bounds give the geometric mean over all leaves with their regular
child contributions squared. Sum over root choices by Hölder with
one exponent per leaf, all equal to the leaf count. The optional
opposite point uses one final Hölder step with contributions for
shifts zero and two. This proves the claim also for varying weights.

At $z=3/10$, size at most 33 for the mass calculation, this gives a cap
$$
 C_{33}=\left\lfloor M(z)z^{-33}\right\rfloor
 =4\,096\,292\,960\,370\,091\,111\,390
$$
for each fixed size, product and nonzero value.

### The orientation signs at quarter rate

At $t=65$ a count ignoring signs is too expensive when pooling all
256 products. For a fixed occupancy pattern, changing the orientation
of a singleton pair $j$ multiplies the locator value at one by
$(1-\zeta^j)/(1-\zeta^{-j})=-\zeta^j$. The orientation choices thus
solve one subset-sum equation modulo 256. This uses the cyclic group
in the prime field itself. If the target ratio is outside that group
there are no solutions.

Apply Fourier inversion on that group and take absolute values before
summing over occupancy patterns. At frequency $f$, the singleton
weight $2z$ becomes
$$
 2z\left|\cos\frac{\pi f(128+j)}{256}\right|.
$$
Other weights are unchanged. The initial phase, which depends on
the occupancy, has absolute value one. We only use this discount on
the bottom two levels. For $d$ the distance of $f(128+j)$ to a
multiple of 256, use the respective upper bounds
$2,1.85,1.42,0.77,0$ on intervals with left endpoints
$0,32,64,96,128$. Squaring and using the half-angle identities
justifies the rational rounding.

For a leaf $j$, let $M_j(f)$ be the regular-tree maximum with its own
two discounted weights at $j$ and $\min(2j,256-2j)$, using $z=23/50$.
The verifier checks, for each $1\le f<256$, the rational inequality
$$
 \prod_{j\ {\rm odd},\,j<128} M_j(f)
 \le \big(M(z)/4096\big)^{64}.
$$
The geometric mean argument makes the discount uniform over all path
vectors. Including frequency zero and dividing by 256 gives
$$
 C_{65}=\left\lfloor\frac{1+255/4096}{256}\,M(z)z^{-65}\right\rfloor
 =898\,754\,214\,382\,876\,408\,817\,405\,885\,853\,807.
$$
The factor 256 here comes from the nonzero **value** constraint,
after fixing the path vector separately by product and value.
It does not charge the product twice. The same cap applies at any
one smaller fixed size by monotonicity of the weight estimate.


## 5. Recovering the common rational function

This step works over any field containing the grid, with characteristic
prime to $n$. For each message choose one witnessing $t$-set of fibre
labels $T$. Write $c=L_T(0)$ and work in a fixed $c$ class. There are
at most 256 classes, since $-1$ belongs to the quotient group. In the
following polynomial identities $Y=X^h$ and $L=L_T(X^h)$.

Clear the pole of the reference word and write
$$
 R=Y(W_0-f)=H Y^t+G-Y(f-g).
$$
Let $E$ be the monic locator of the $d\le h/2$ missed sites in the
selected fibres relative to $W_0$. Then $ER=LQ$ for a polynomial
vector $Q$. The high and low blocks give
$$
 Q=EH+A,\qquad \deg A<d,\qquad cQ\equiv EG\pmod{X^h}.
$$
Indeed $\deg(R-LH)<th$ since $L$ is monic and is a polynomial in $Y$.
Multiply by $E$ and divide by $L$. At the low end reduce the original
identity modulo $Y$. A strict degree bound below zero means the zero
polynomial.

For a second message in the class use $F,S$ in place of $E,Q$.
The difference $FQ-ES$ has degree strictly below $\deg E+\deg F$
by the high blocks, and is divisible by $X^h$ by the low blocks and
$c\ne0$. Therefore it vanishes. In fact the pairwise sum constraint
on misses is enough. This is rational reconstruction with the
denominator supplied by the actual sites of the errors.

Consequently there is a common rational vector $B_0/D_0$ with
$$
 R=L_T(X^h)B_0/D_0,\qquad
 \deg B_0\le h-1+\deg D_0 .
$$
Use a least common monic denominator, so that no irreducible factor
of $D_0$ divides every component of $B_0$. The degree bound follows
from $Q/E=H+A/E$. Every $D_0$ divides every $L_T(X^h)$ because
each $R$ is polynomial. In particular the denominator has distinct
grid roots, all in selected fibres. The same $T$ determines at most
one message. If $B_0$ is identically zero the entire class has at
most one message.

### Counting all the additional hits

The argument from here on only needs the common rational representation,
one per product. It allows the reference formula to differ between
products. Let $a=\deg D_0$ and assume $B_0$ nonzero. Exempt the
$th-a$ selected sites outside the roots of $D_0$ and all common
zeros of $B_0$, of which there are at most $h-1+a$. Even if all
these sites are hits we have counted at most $(t+1)h-1$.

Now fix a physical site $x$ and put $y=x^h$. At an unexempt hit
against the actual received word $W$ we know
$R(x)=y(W_0(x)-W(x))$. There are two cases determined by $x$ alone
within each class.

* If $D_0(x)\ne0$, then $y\notin T$, and a nonzero component of
  $B_0(x)$ determines $L_T(y)\ne0$.
* If $D_0(x)=0$, then $y\in T$ for the **entire** class. Cancel
  the simple factor $X-x$ in the rational formula. The remaining
  multiplier of $L_{T\setminus\{y\}}(y)$ is
  $B_0(x) h x^{h-1}/D_0'(x)$, a nonzero vector. The product of the
  remaining roots is fixed since $y$ is fixed. The same bound thus
  applies to the size $t-1$ problem.

In either case the site serves at most $C_t$ candidates in this class,
where $C_t$ is from Section 4. This handles the cancelled poles without
assuming any of their symbols are prescribed in advance. At $b>0$
hits beyond $(t+1)h-1$, double counting bounds the list by
$256 n C_t/b$. For a degenerate class the bound $n C_t/b\ge1$ is
automatic for $b\le n$.

For $t=33$ use $b=1$. For $t=65$ even the weaker requirement $b=h/2$
gives the table. Using $b=h/2+1$ tests the first extra site beyond
the quarter-rate witness. For a list of size at least $B+1$ one needs
$b\le\lfloor256n C_{65}/(B+1)\rfloor=1\,603\,214$. These calculations
use the [exact integer verifier](../../../scripts/probes/probe_list_bls_chords.py).

### Attainment at eighth rate

Choose $a\in\mu_{256}$, $u^h=a$, and $H=(Y-a)/(X-u)$.
Take the largest constant-term class of 33-subsets of
$\mu_{256}\setminus\{a\}$ and denote its constant by $c$. It contains
at least
$$
 \left\lceil\binom{255}{33}/256\right\rceil
 =1\,345\,286\,033\,375\,195\,479\,436\,072\,851\,227\,590\,347\,643>B
$$
sets. Use $W=W_0=H(Y^{33}+c)/Y$ and the polynomials
$f_T=H(Y^{33}+c-L_T(Y))/Y$, of degree below $32h$. The numerator
inside the parentheses has zero constant and degree at most 32 in
$Y$. Each message has the 33 selected fibres and the $h-1$ zeros
of $H$, giving exactly $34h-1$ hits. All messages are distinct.
Repeat a scalar row to get any positive width. This is the familiar
[reserved-fibre construction](prescribed-product-list-thresholds.md).
The new upper bound covers any $W$ tested against all those messages.

### A larger miss allowance at eighth rate

One can prove the sharper estimate
$$
 C'_{33}=65\,877\,121\,868\,173\,175\,444
$$
by the two-level calculation of Section 4 at $z=33/100$. Here the
verified nonzero-frequency discount is $1/128$ in place of $1/4096$.
Consequently a cover of an over-budget list at $34h$ hits by reference
words as in Section 1 requires at least
$\lfloor B/(256n C'_{33})\rfloor+1=8\,509\,708$ references.

There is a useful distinction between counting misses separately and
counting their union. In the reconstruction let $J=\gcd(E,F)$.
Divide the cross difference $FQ-ES$ by $J$. Since $J$ is a product of
nonzero-site factors, divisibility by $X^h$ is unchanged. Its degree
is strictly below the size of the **union** of the two miss sets.
Thus the same rational function works whenever the misses are confined
to a common set of at most $h$ sites, even when a message has more than
$h/2$ misses.

For arbitrary miss positions, fix one product. Choose one witness per
distinct rational function and pad its miss set to size $d$ within
the grid. Two such sets have intersection at most $2d-h-1$. For $a$
witnesses, the sum of the squared site multiplicities is at least
$a^2d^2/n$ by Cauchy–Schwarz and at most $ad+a(a-1)(2d-h-1)$ by
pair counting. Hence whenever the denominator is positive,
$$
 a\le\left\lfloor
 \frac{n(h+1-d)}{d^2-n(2d-h-1)}
 \right\rfloor.
$$
At $d=h/2+2052=2\,099\,204$ this gives $a\le2\,054\,934$.
Counting the rational classes one at a time gives at most
$256 a n C'_{33}<B$ messages. The next integer makes the denominator
negative. That ends this packing argument, leaving the actual maximum
miss allowance open.

### Extracting a reference from three nearby choices

One can sometimes find a reference directly from an arbitrary received
word. Take $m=32$ and a set $S$ of 35 quotient labels. Let three distinct
messages agree almost everywhere on $T_i=S\setminus P_i$, where the
$P_i$ are different pairs with a common product $c$. Suppose that the
sum of the three physical miss counts on their respective unions is
at most $h$. Then the three messages belong to one reference family
as in Section 1.

Indeed, the pairs are disjoint. Write $Q_i=Y^2-s_iY+c$ for their
locators and $L_i=L_S/Q_i$. Choose nonzero $\lambda_i$ such that
$\sum_i\lambda_i=\sum_i\lambda_i s_i=0$. The $s_i$ are distinct,
so this is possible. The polynomial
$\sum_i\lambda_i Q_i(X^h) f_i(X)$ has degree below $34h$ and vanishes
on at least $35h-h$ sites. Every missing term outside its own selected
fibres has multiplier zero, and every surviving term uses the same
received symbol. Hence the polynomial vanishes identically.

The three points $(L_i,Yf_i)$ are collinear over the rational function
field. To check this, multiply the collinearity determinant by
$Q_1Q_2Q_3/L_S$ and use $Q_i-Q_j=(s_j-s_i)Y$. Thus
$Y f_i=A-L_i B_1$ with common rational functions $A,B_1$. The
denominator of $B_1$ divides each vanisher of $T_i\cap T_j$, since
$L_j-L_i$ is a nonzero scalar times $Y L_{T_i\cap T_j}$.
It therefore divides the vanisher of the 29 common fibres, and
$A$ is polynomial. The difference formula gives numerator degree
below $h$ plus the denominator degree, so $\deg A<34h$. At each
denominator root the three messages take pairwise distinct values by
simple cancellation in their differences. Each such site consumes
at least two misses. The denominator degree is at most $h/2$.
Now $W_0=A/Y$ has the required three blocks, and the only possible
misses against it on the original fibres are those denominator roots.

Triples sharing two labelled messages determine the same rational
functions by uniqueness of the line. Any connected collection obtained
by this gluing rule has fixed product and one reference. This does
not force an arbitrary list to contain enough such triples.

## 6. What has been verified

* [ListPathMetric](../../../ArkLib/Research/ProximityGap/Frontier/ListPathMetric.lean)
  proves the occupancy inequality, the dual estimate, the inverse
  Gram bound given a solution of the Gram equation, the union bound
  for additional hits and an eighth-rate numerical comparison.
* [ListFiberRecovery](../../../ArkLib/Research/ProximityGap/Frontier/ListFiberRecovery.lean)
  proves the high and low block implications and rational uniqueness
  for the polynomial equations in Section 5, component by component.
* The lattice exclusion, box bound, weighted counts and final
  comparisons are reproducible computations. The reduction from list
  decoding, the Haar calculation and the Hölder argument are written
  mathematics. The combined result is not a kernel-checked production
  theorem.

The open issue is how to pass from many agreements to a short collection
of reference words of the indicated kind, or how to control lists that
avoid such concentration. The proof uses no restriction on the positions
of the misses once the reference word and selected fibres exist.
