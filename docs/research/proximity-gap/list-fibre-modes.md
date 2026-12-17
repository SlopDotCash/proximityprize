# Where must two messages be right together?

## Why count coincidences inside a disagreement?

The [36-fibre test](list-fibre-directions.md) compares messages
through sets of near-complete fibres. What if every fibre is mixed?
There is a way to ask essentially the same question without selecting
any complete fibres.

Imagine writing down all the proposed answers for one entire fibre.
The most popular answer can be wrong at every site of that fibre.
Nevertheless its popularity is useful. We can choose one such answer
independently on each fibre, assemble a new word, and count how many
messages predict that new word on many whole fibres. Interpolation
bounds this count, even though the assembled word may have very little
connection with the received word.

Now return to an actual received symbol. If more messages get it right
than the population of the largest class, some of them must get it
right in different ways. Their predictions on the fibre are distinct
polynomials that coincide at this site. Thus a failure of list
decoding forces many common zeros of differences **after deleting all
fibres where the difference is identically zero**.

This gives a necessary condition on an oversized list at all four
rates, even with arbitrarily dispersed agreements. It also bounds any
part of a list whose differences are multiples of a single polynomial
vector over the quotient variable. The proof uses familiar interpolation
and pair counting. The step explored here is optimizing over a word
of most frequent whole-fibre predictions and retaining the excess
pointwise coincidences. I make no claim of historical priority.

## 1. Results at the production length

Take a smooth domain of size $n=2^{30}$, prime field of order
$p\ge p_{\rm BLS}$, budget $B=\lfloor p/2^{128}\rfloor$ and positive
interleaving width. Normalize the domain by scaling. Put $h=2^{23}$,
$Y=X^h$ and $m=k/h$. Consider a list of distinct messages with at
least the indicated number of physical hits at a common word.

For an ordered pair sampled independently and uniformly from the
list, let $D$ count the sites at which both messages are correct
and their predictions on the entire fibre are different. Equality
of the sampled messages is allowed and then $D=0$.

| Rate | Physical hits | If the list exceeds $B$, $\mathbb E D$ exceeds | Maximum allowed by the line bound in Section 3 |
| --- | ---: | ---: | ---: |
| $1/2$ | 549,453,824 | 711,119 | 15,967,429,425,641,443,388,786,676,082,529,387,865 |
| $1/4$ | 278,921,216 | 437,807 | 1,182,245,424,454,114,834,276,495,654,582 |
| $1/8$ | 142,606,336 | 296,941 | 93,343,010,073,908,261,957 |
| $1/16$ | 71,303,168 | 155,986 | 2,859,404,623,064 |

The last column is below $B$ in every row. The first hit count is
slightly *lower* than the hit counts on the failing side of the
half-rate examples in the [list ledger](grand-list-experiments.md).
The other three hit counts test one more hit than the corresponding
construction. There is no conclusion here that all lists meet the
last column, or that the indicated hit counts are safe.

## 2. A bound for every partition

In this section let $n=Nh$, $k=mh$. Partition the sites into **any**
$N$ blocks of $h$ sites. Let $\mathcal L$ be the list with
$L=|\mathcal L|>B$. Let $u_y$ be the fraction of messages in the
most numerous class of identical predictions on block $y$. Choose
one most frequent prediction on each block, breaking ties arbitrarily.
If $a_F$ is the number of matching blocks for a given message, then

$$
\sum_y u_y=\frac1L\sum_F a_F,\qquad
\sum_F \binom{a_F}m\le\binom Nm.
$$

Indeed two messages matching the same $m$ predictions agree at
$mh=k$ distinct sites. For $m\ge1$ the inequality
$a\le m-1+\binom am$ gives

$$
\sum_y u_y\le U=m-1+\binom Nm/B.
$$

A stronger version can help with a finer partition. Choose
$r\ge m-1$ with $\binom rm\le\binom Nm/B<\binom{r+1}m$ and take

$$
U=r+\frac{\binom Nm/B-\binom rm}{\binom r{m-1}}.
$$

This uses the supporting line through $r,r+1$ of the discrete convex
function $a\mapsto\binom am$. The consecutive differences are
$\binom a{m-1}$. In the table $r=m-1$ at every rate.

At a site $x$ of block $y$ let $s_x$ be the probability that a
uniform message hits there. Let $c_x$ be the probability that two
independent messages both hit there with distinct block predictions.
If the classes hitting at $x$ have masses $p_i$, then
$s_x=\sum_i p_i$ and

$$
 c_x=s_x^2-\sum_i p_i^2\ge s_x(s_x-u_y),\qquad c_x\ge0.
$$

For $0\le t\le1$ we have the affine lower bound

$$
 c_x\ge 2t s_x-t^2-(2t-t^2)u_y.
$$

For $s_x\le u_y$ the right side is nonpositive. Otherwise
$(1-u_y)c_x\ge(s_x-u_y)^2$ because
$(1-u_y)s_x-(s_x-u_y)=u_y(1-s_x)\ge0$. Complete the square with
$s_x-u_y-t(1-u_y)$.

If there are at least $Th$ physical hits per message, summation gives
$\mathbb E D\ge h(2tT-Nt^2-(2t-t^2)U)$. For $U<T\le N$, choosing
$t=(T-U)/(N-U)$ proves

$$
\boxed{\displaystyle\mathbb E D\ge h\frac{(T-U)^2}{N-U}.}
$$

The same proof works with a lower bound on *mean* hits. The result
holds simultaneously for every partition. At eighth rate with 256
blocks, the supporting line through 33 and 34 gives
$\mathbb E D>2266$ at the same physical hit count. At sixteenth
rate with 256 blocks the lower bound is $69615$. These coincidences
are a subset of the coarser ones if the partitions are nested, so
the two bounds must not be added.

## 3. An obstacle to a single rational direction

Return to $N=128$ and the actual fibres of $Y=X^h$. Group a message's
coefficients in blocks of length $h$ to get a polynomial $F(Y)$ of
degree below $m$ with values in the vector space $V$ of interleaved
polynomials in $X$ of degree below $h$. At a fixed $Y$ this is exactly
the interpolant of the block prediction.

Suppose a sublist lies on an affine line over $\mathbb F_p(Y)$ in
these coefficient coordinates. Choose a message $F_0$ in it and,
from a nonzero difference, obtain a polynomial vector $H$ with
coprime coordinates by dividing by the coordinate gcd. Every member
has the form

$$
 F=F_0+Hf,\qquad e=\deg_Y H<m,\qquad f\in\mathbb F_p[Y],\quad
 \deg f<m-e.
$$

To see this, express 1 as a polynomial combination of the coordinates
of $H$ and apply this combination to $F-F_0$. This recovers its
rational multiplier as a polynomial. A coordinate of degree $e$
gives the degree bound. A sublist of size at most one already meets
the claimed bounds.

After substitution the physical vector $H$ has degree at most
$(e+1)h-1$. Its blocks have disjoint exponent ranges, so a nonzero
coordinate polynomial survives. There are at most $(e+1)h-1$ common
zeros. Away from these zeros a single physical hit determines a
unique value of the scalar $f(y)$, if any. The fraction of the
sublist hitting there is at most the most frequent mass for $f(y)$.
Applying the first modal bound with dimension $m-e$ and the actual
sublist size $L'$ gives

$$
 Th\le(e+1)h-1+h\left(m-e-1+\binom N{m-e}/L'\right).
$$

In particular, when $T>m$,

$$
 \boxed{\displaystyle L'\le
 \left\lfloor\frac{h\binom N{m-e}}{(T-m)h+1}\right\rfloor.}
$$

The largest numerator occurs at $e=0$ for the four rates. This is
the last column of the table. Every possible choice of received word
and every partial hit pattern is allowed here.

There is an intrinsic way to detect the line. For each triple
$F_0,F_1,F_2$ ask where the two differences from $F_0$ are dependent
as vectors in $V$. Every two-coordinate minor has degree at most
$2m-2$. Dependence on $2m-1$ labels forces all minors to vanish.
If this holds for every triple, fix two distinct messages and apply
the conclusion to every third one. Thus any list above the line cap
has a triple affinely independent on at least $130-2m$ fibres.
More precisely, for **each** distinct pair at most the line cap
members can fail this independence test with that pair.

## 4. A rank-three theorem for every rational function

The extra structure in the line proof is multiplication by elements of
a smaller field. It is possible to keep this structure even after
conditioning on a physical hit at a single site. The key is to allow
the smaller field to be generated by **any** high-degree rational
function. Its generator need not be defined on the evaluation domain.

**Theorem.** Take $n=2^{30}$ distinct evaluation points in a field
$\mathbb F$, $h=2^{23}$ and $k=8h$. Fix a received word of any
positive width. For any nonconstant $R\in\mathbb F(X)$ of degree at
least $h$, consider an affine subspace of dimension at most three over
$K=\mathbb F(R)$ inside $\mathbb F(X)^\ell$, where $\ell$ is the
width. The number of degree-below-$k$ polynomial messages in this
subspace with at least $17h/2$ physical hits is at most

$$
 46544348388964008076884190342279993165.
$$

This is less than $0.303$ times the minimum budget in Section 1.
Consequently any oversized list at sixteenth rate has rational affine
dimension at least four **for every such choice of $R$**. No choice
of a smooth subgroup or favourable characteristic was used.

### 4.1 Why dividing by common roots helps

Start with a finite list whose differences span a space of dimension
at most $r$ over $K$. Take its affine hull over $\mathbb F$, with
direction space $V_0$ of ordinary dimension $j\ge1$. Let $c$ count
the physical sites where this entire hull is constant. All
differences vanish at these sites, even if the common value disagrees
with the received word. Divide by their vanisher. This operation is
an invertible $K$-linear map on the ambient rational vectors. The
ordinary dimension is unchanged and the resulting polynomials have
degree below $k-c$.

Write $R=A/D$ in lowest terms, $d=\max(\deg A,\deg D)$, and
$s=\lceil(k-c)/d\rceil-1$. The polynomials

$$
 X^i A^a D^{s-a},\qquad 0\le i<d,\quad 0\le a\le s
$$

form a basis of the polynomials of degree below $(s+1)d$. Indeed
$1,X,\ldots,X^{d-1}$ are independent over $K$. One proof is to use
$A(Z)-U D(Z)$ with a new indeterminate $U$. It is irreducible in
$\mathbb F[Z,U]$ since it is linear in $U$ and $A,D$ are coprime.
It stays irreducible over $\mathbb F(U)$ by Gauss's lemma and has
$Z$-degree $d$. Identifying $U$ with the transcendental $R(X)$ proves
the assertion, including for inseparable extensions. Dividing the
displayed polynomials by $D^s$ now proves independence, and their
number gives the basis claim.

After the extra division by $D^s$, each coordinate in the residue
basis over $K$ is a polynomial in $R$ of degree at most $s$. Choose
at most $r$ such coordinates, across the interleaving components,
whose projection is injective on the rational span. Thus
$j\le r(s+1)$. This proves both $j\le rm$ and

$$
 c\le C_j=k-1-h\left\lfloor\frac{j-1}{r}\right\rfloor.
$$

It applies also to every positive-dimensional direction subspace of
$V_0$, regardless of whether its translate contains any listed
messages. This last detail makes it possible to intersect directions
of incompatible hit constraints.

### 4.2 Why charging every site the maximum fails

Denote the target number of hits by $t>k$ and let $P_j$ bound lists
of ordinary affine dimension at most $j$ under the rank restriction.
Start with $P_0=1$. At a nonconstant site, having the prescribed value
cuts the parent affine space in a proper affine subspace or the empty
set. For parent size $L$ this gives

$$
 Lt\le c L+(n-c)P_{j-1},\qquad
 L\le\left\lfloor\frac{(n-C_j)P_{j-1}}{t-C_j}\right\rfloor.
$$

This is the [affine dimension recurrence](saturated-list-pencils.md#what-a-low-dimensional-list-can-contribute)
with a new bound on constant sites. Iterating this alone at rank
three and dimension 24 gives
$316616688219120527051974856903805432915$, which exceeds the BLS
budget. The inequality permits every child to acquire a new block
of $h$ constant sites as soon as its dimension allows it. Those
new sites are shared resources. Two different hyperplanes have
different new constant sites, but the intersection of their
directions inherits **both** sets.

### 4.3 Charging groups of hyperplanes

Assume $r\ge2$ and $j=ur+1$ with $u\ge1$. Write

$$
 a=C_j,\qquad w=C_{j-1}=C_{j-r}=a+h,\qquad b=a+\lfloor h/r\rfloor.
$$

Each physical evaluation restricts to a linear map on $V_0$. For
each hyperplane $H\subset V_0$ that occurs as a kernel, group the
sites with kernel exactly $H$. Include sites with no successful hit.
A translate of $H$ has exactly $c$ plus the size of its group as
constant sites. Indeed the kernel of any evaluation vanishing on
$H$ either equals $H$ or is the whole parent direction.

Any collection of at most $r$ such hyperplanes has intersection of
dimension at least $j-r\ge1$. The parent constants and all their
groups are constant on that intersection. By Section 4.1 this costs
at most $w$ sites. Therefore the groups of size strictly greater
than $(w-c)/r$ number at most $r-1$ and together occupy at most
$w-c$ sites.

Every other hyperplane inherits at most
$c+\lfloor(w-c)/r\rfloor\le b$ constant sites. A successful slice
in it has size bounded by

$$
 Q=\min\left(P_{j-1},
   \left\lfloor\frac{(n-b)P_{j-2}}{t-b}\right\rfloor\right).
$$

This follows by counting once more in the hyperplane. If the listed
points span a smaller affine space, or the evaluation had kernel of
codimension at least two to begin with, $P_{j-2}$ suffices.

Give the larger price to at most $w-c$ nonconstant sites. We obtain

$$
 Lt\le cL+(w-c)P_{j-1}+(n-w)Q.
$$

For $L>P_{j-1}$ the right side increases with $c$. Replace $c$ by
$a$ to obtain the additional bound
$\lfloor(hP_{j-1}+(n-w)Q)/(t-a)\rfloor$. At each step take the
minimum of the available bounds, then the maximum with $P_{j-1}$
to include every lower dimension. The last value $P_{24}$ is the
claimed number. Section 4.4 further reduces this cap to less than
10.44% of the minimum budget.

The proof also gives the following ordinary dimension limits in
the other rows. Each entry is a sufficient upper bound on ordinary
affine dimension to ensure safety when the rational rank is at most
the column heading. Some limits equal the largest possible dimension.

| Rate | Rational rank 2 | Rational rank 3 | Rational rank 4 |
| --- | ---: | ---: | ---: |
| $1/2$ | 44 | 36 | 32 |
| $1/4$ | 34 | 29 | 26 |
| $1/8$ | 30 | 26 | 24 |
| $1/16$ | 16 | 24 | 22 |

### 4.4 The second grouping

At $r=3$ the same calculation can be used inside each ordinary child.
Its own constant-site count is at most $b$. Two hyperplanes of this
child meet in dimension at least $j-3$, so the combined allowance
for constant sites is still $w$. Put

$$
 z=b+\lfloor(w-b)/2\rfloor,\qquad
 E=\min\left(P_{j-2},
 \left\lfloor\frac{(n-z)P_{j-3}}{t-z}\right\rfloor\right).
$$

Applying the preceding argument with two groups gives the improved
price

$$
 Q'=\max\left(P_{j-2},\min\left(Q,
 \left\lfloor\frac{(w-b)P_{j-2}+(n-w)E}{t-b}\right\rfloor
 \right)\right).
$$

Use $Q'$ in place of $Q$ at each change of $C_j$. At $t=71303168$
the last bound becomes

$$
 \boxed{16072218845821514122178939817681527922}.
$$

It fits nine times inside the smallest budget in Section 1. The
same recurrence still fits once at $69546231$ hits, and exceeds
that budget at $69546230$ hits. The latter comparison concerns the
recurrence alone. It provides no example list.

This gives a simultaneous consequence. Prescribe any nine rational
functions of degrees at least $h$. From a list exceeding $B$ at the
target, one can select five messages affinely independent over all
nine corresponding subfields at once. After choosing at most four,
each of their nine affine spans has dimension at most three and
excludes at most the boxed number from further selection. The union
leaves a choice. Including $X^h$ among the maps, the four difference
vectors in block coordinates have a nonzero four-row minor of
degree at most 28. These same five messages are therefore affinely
independent on at least 100 of the 128 fibres.

The individual bounds on $C_j$ cannot explain this improvement on
their own. For $j=3u+1$, $0\le u\le7$, and $R=X^h$, choose a
locator $Z$ with exactly $C_j$ distinct evaluation roots. Multiply
by $Z$ the scalar space generated by $X^{ah+i}$ for $0\le a<u$,
$0\le i<3$, and $X^{uh}$. The largest resulting degree is $k-1$,
the dimension is $j$, and the rational rank is at most three. The
constant monomial before multiplication ensures exactly $C_j$
common roots. The saving is in which subspaces can realize their
individual bounds **together**.

### 4.5 A version without a rational map

Suppose the direction space of the whole sixteenth-rate list has
restriction rank at most three on each of 36 disjoint sets of $h$
physical sites. The rank means ordinary linear dimension of the
image of restriction to all sites of that set. The blocks can be
chosen after seeing the list. Every eight blocks determine a message,
so the ordinary dimension is at most 24.

For a $j$-dimensional direction subspace with $c$ common zeros set
$u=\lfloor(j-1)/3\rfloor$. Among $M=36$ blocks choose the $u$ with
fewest common zeros. Their union contains at most $uc/M$ of them.
Restriction has rank at most $3u<j$, so some nonzero vector vanishes
on those blocks as well as all $c$ sites. It follows that
$c+uh-uc/M\le k-1$. Replace $C_j$ in the argument by

$$
 \left\lfloor\frac{M(k-1-uh)}{M-u}\right\rfloor .
$$

At each jump take $w=C_{j-3}$, use $b=a+\lfloor(w-a)/3\rfloor$
and replace $hP_{j-1}$ in Section 4.3 by $(w-a)P_{j-1}$. The
second grouping now gives
$149570470473784936339248817339964152271<B$. Thus an oversized
list leaves a set of at least $93h$ sites on which every $h$-subset
has restriction rank at least four. To find it, greedily remove
disjoint blocks of rank at most three. At most 35 can be removed.

### 4.6 Why a general rank-four theorem needs field information

Keep the *numerical* BLS budget $B_0$ but allow a different base
field. In the prime field of order $p=3\cdot2^{30}+1=3221225473$
use the smooth domain of order $2^{30}$. Put $d=h/4=2^{21}$ and
$Z=X^d$. Reserve two labels $a,b$ among the 512 possible $Z$ values.
Take $H(X)$ to have degree $d-1$ with all its roots on fibre $a$.

Among 33-subsets $T$ of the remaining labels at least
$\binom{510}{33}/512$ have a common value $c=L_T(0)$, since these
constants lie in the group. Use the messages

$$
 F_T=H(X)\frac{Z^{33}+c-L_T(Z)}{Z}.
$$

The quotient is a polynomial of degree at most 31. The messages have
degree below $32d=k$ and lie in the rational span of
$H,HZ,HZ^2,HZ^3$ over $\mathbb F_p(X^h)$. On ordinary fibres use
the word $H(X)(Z^{32}+c/Z)$ and on $a$ use zero. Every message has
at least $34d-1$ hits. On $b$ prescribe the $d$ most frequent values
of the scalar quotient, one per physical site, multiplied at that
site by $H(X)$. At least a $d/p$ fraction of the messages get the
last hit. There are at least

$$
 \left\lfloor\frac{d\binom{510}{33}}{512p}\right\rfloor
 =11375728814252214872275636109849077826523498156>B_0
$$

such messages. This refutes a field-independent extension at rank
four with the same numerical cap. The prime is far smaller than the
production primes, and $B_0$ is not the budget attached to this
smaller prime. The example isolates the role of the alphabet in the
last hit.

### 4.7 What remains

The rational rank restriction is substantive. At eighth rate an
affine rational plane at the 128-label scale permits ordinary
dimension 32. For example, with $Z=X^{h/2}$ one can write a scalar
polynomial of degree below 32 in $Z$ as
$f_0(Y)+Z f_1(Y)$ with $Y=Z^2$. Multiplying by a polynomial in $X$
of degree below $h/2$ preserves the degree requirement. This is
already a plane over $\mathbb F(Y)$ and includes the freedom to
specify arbitrary scalar data on the 256-label grid. At sixteenth
rate the analogous refinement to four parts has rational rank at
most four. Hence the rank-three theorem still permits the geometry
of the known high-agreement construction. Neither the overlap
inequality nor the rank bound gives a universal first failure.

## Verification

Run the [exact arithmetic replay](../../../scripts/probes/probe_list_fibre_modes.py)
with the following command.

~~~sh
python3 -B scripts/probes/probe_list_fibre_modes.py
~~~

[Lean checks the modal packing and collision inequalities](../../../ArkLib/Research/ProximityGap/Frontier/ListFibreModes.lean)
given the indicated interpolation and probability hypotheses. The
[rank recurrence file](../../../ArkLib/Research/ProximityGap/Frontier/ListRationalCuts.lean)
separates the exceptional-group count, the two-price calculation,
the dimension step and the integer recurrence at rank three. The
rational function argument, the passage from the evaluation kernels
to the groups and the complete list theorems above are written
proofs.
