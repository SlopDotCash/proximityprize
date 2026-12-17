# Exchanging three marked agreements at lengths 64 and 128

Let $p$ be prime, $n\mid p-1$, and $B=\lfloor p/2^{128}\rfloor$.
Use any multiplicative coset of size $n$ in $\mathbb F_p$, in any
coordinate order and at any positive interleaving width. The **first
failure** is the least integer number of errors for which some closed
ball contains more than $B$ codewords.

The table gives the exact first failures throughout the indicated
inclusive budget intervals. The dimension at rate $1/r$ is $n/r$.

| Length | Minimum budget | Maximum budget | $1/2$ | $1/4$ | $1/8$ | $1/16$ |
|---:|---:|---:|---:|---:|---:|---:|
| 64 | 172485915256866 | 488526937079579 | 31 | 48 | 57 | 61 |
| 64 | 488526937079580 | 27767032438524098 | 31 | 49 | 57 | 61 |
| 128 | 218670697233063495179375049609398 | 184239584937908329739504521356773474 | 63 | 97 | 113 | 121 |

If an entry is $e_*$, the safe nonnegative real radii are precisely
$[0,e_*/n)$. The list size at the last safe radius need only be bounded
above to establish this crossing. The proof leaves open the exact maximum
list size at $n/2+2$ agreements and the smallest sufficient budget.

This is a computer-assisted written proof. It extends the ranges of
[the length-64 bound](../../../ArkLib/Research/ProximityGap/Frontier/WeightedList64.lean)
and [the length-128 bound](two-error-cyclotomic-transfer.md).
The new finite calculation counts the possible exchanges of three
marked hits between two members of a list.

The Lean theorem
[ExchangeMarkings.bound](../../../ArkLib/Research/ProximityGap/Frontier/ExchangeMarkings.lean)
takes marked sets of size $h+2$, their separation and the neighbor
bound (4). It derives the [column counts](../../../ArkLib/Research/ProximityGap/Frontier/ExchangeSubsets.lean),
[shared-column bound](../../../ArkLib/Research/ProximityGap/Frontier/ExchangePairs.lean)
and [weighted double count](../../../ArkLib/Research/ProximityGap/Frontier/ExchangedColumns.lean).
[ExchangeBudget.at64 and at128](../../../ArkLib/Research/ProximityGap/Frontier/ExchangeBudget.lean)
supply the two rounded weight calculations. Deriving (4) from the
polynomial list in §§2–4 remains a written argument with a finite verifier.

## 1. Marked sets and common columns

Divide the sites by the coset representative and write $G=\mu_n$,
the group of powers of a primitive $n$th root $z$. Substitution of a
nonzero scalar times $X$ preserves the message degree bound. Pack a
vector of message polynomials into a single polynomial over
$\mathbb F_p(Z)$ using the entries as coefficients of successive powers
of an indeterminate $Z$. Pack the received values the same way.
This preserves distinctness, degrees and all joint agreements.
Every scalar example embeds in the first component with the others zero.

For now take $k=n/2$, $t=k+2$ and $e=n-t$. Fix any centre $y$. For
each message $f$ with at least $t$ hits, mark exactly $t$ of them as
a set $A$. Two distinct messages can agree on at most $k-1=t-3$
sites, so marked sets identify their messages. Call two members
neighbors when their marked sets intersect in exactly $t-3$ sites.

Use all $(t+1)$-subsets $U$ of $G$ as columns. A marked set $A$
occupies $U$ when $|A\cap U|\ge t-1$. Each member occupies exactly
$$
                       W=e+t\binom e2                      \tag{1}
$$
columns, obtained by adding one site or replacing one mark by two
outside sites. If $A,A'$ occupy the same column, their intersection
inside it has size at least $2(t-1)-(t+1)=t-3$. Thus they are neighbors
and the column contains their whole intersection. For neighbors write
$$
 C=A\cap A',\qquad D=A\setminus A',\qquad T=A'\setminus A .
$$
Then $D,T$ are disjoint triples. A common column contains $C$, two
sites of $D$ and two of $T$. Hence each neighbor pair shares exactly
nine columns.

## 2. A constraint for each pair of new hits

Fix a base member $f$ with marks $A$ and outside set $E=G\setminus A$.
For $S\subseteq G$ put $L_S(X)=\prod_{s\in S}(X-s)$.
A neighbor $g$ has $g-f=\lambda L_C$ for some nonzero scalar
$\lambda$ because the difference has $k-1$ roots and degree at most
$k-1$. At $u\in T$ the residual $r_u=y(u)-f(u)=\lambda L_C(u)$ is
nonzero. In particular an extra unmarked hit of $f$ cannot serve as
one of the new marks of a neighbor.

For an ordered choice of the two sites of any pair $\{u,v\}\subset T$,
$$
 \prod_{x\in D}\frac{x-u}{x-v}
     =\frac{L_D(u)}{L_D(v)}
     =\frac{L_A(u)r_v}{L_A(v)r_u}.                           \tag{2}
$$
The right side depends only on $f,A,u,v$. For a fixed removed triple
$D$ and outside pair there is at most one neighbor. Indeed $C=A\setminus D$
is fixed and the residual at $u$ fixes $\lambda$. This uses the single
marking already chosen for each message.

### Allocating at least two units per neighbor

Call the pair reflected if two distinct $a,b\in D$ satisfy $ab=uv$.
Give the pair the following charge for this neighbor, with the
antipodal case taking precedence.

| Outside pair | Test on $D$ | Charge |
|---|---|---:|
| $v=-u$ | Any | 0 |
| Nonantipodal, reflected | Contains an antipodal pair or contains both $-u,-v$ | 1 |
| Nonantipodal, reflected | Otherwise | 0 |
| Nonantipodal, nonreflected | Some distinct $a,b$ have $a/b\in\{u/v,v/u\}$ or $ab=-uv$ | 2 |
| Nonantipodal, nonreflected | Otherwise | 1 |

Suppose first that $T$ contains no antipodal pair. If at least two
pairs are nonreflected, each gives at least one unit. If only
$\{v,w\}$ is nonreflected, the two other products $uv,uw$ are distinct,
so their realizing pairs in $D$ share one vertex. Write $ab=uv$ and
$ac=uw$. Then $b/c=v/w$, giving two units on the nonreflected pair.
If all pairs are reflected, the three pair products of the triples
coincide as sets. Matching the edges of two triangles induces a vertex
matching by taking opposite vertices. The ratios of matched vertices
have pairwise products one, so they are all equal to a common sign.
Disjointness forces $D=-T$, giving one unit on each pair.

If $T=\{u,-u,w\}$, consider just the two products $uw,-uw$.
Two nonreflected pairs give at least two units. With one reflected
pair the other contributes two by the negative-product test. With
both reflected, their realizations $ab=uw$, $ac=-uw$ imply $b=-c$.
Both reflected pairs then contribute one. This proves the claimed
allocation without a charge on any antipodal outside pair.

## 3. Transfer and finite charge maxima

Divide by $u$ so the outside pair becomes $1,z^d$. Define
$$
             F_d(i)=\frac{z^i-1}{z^i-z^d},\qquad i\ne0,d .
$$
All removed triples for this pair have equal products of the three
$F_d(i)$ by (2). Although the packed residuals live in a rational
function field, the products themselves belong to $\mathbb F_p$.
When there is a contributing triple, compare every other contributing
triple with that one. No transfer of an arbitrary residual is required.

Here are the details of the [cyclotomic transfer](two-error-cyclotomic-transfer.md#lifting-equalities-of-products).
For two exponent triples $I,J$, clear denominators to obtain
$$
 Q(X)=
 \prod_{i\in I}(X^i-1)\prod_{j\in J}(X^j-X^d)
 -
 \prod_{j\in J}(X^j-1)\prod_{i\in I}(X^i-X^d).
$$
The equality holds at $z^{-1}$ as well as $z$ because inversion
multiplies each ratio by $z^d$. Multiplication by $Q$ in the integer
power basis of $\mathbb Z[X]/(\Phi_n)$ has determinant equal to the
cyclotomic norm of $Q$. Modulo $p$, evaluation at the two distinct
roots gives two independent left null vectors. Thus $p^2$ divides
the determinant, for instance by Smith normal form.

At each primitive complex root the two products have six factors of
absolute value at most two. The absolute norm is at most
$2^{7\varphi(n)}$. It is strictly below $p^2$ if $p>2^{112}$ at
length 64 or $p>2^{224}$ at length 128. The table's lower budgets
imply these inequalities by $p\ge 2^{128}B$. Hence the norm vanishes,
$\Phi_n$ divides $Q$ in $\mathbb Z[X]$, and the equality holds at
every primitive $n$th root in the auxiliary field below. The relevant
denominators are units because the sites are distinct.

Use
$$
             P=167772161,\qquad z_{128}=370529,\qquad
             z_{64}=z_{128}^2\pmod P .
$$
The congruences $3^{(P-1)/2}=-1$ and $z_{128}^{64}=-1$ modulo $P$
certify primality as in §6 and order 128 respectively.
If $d=2^j u'$ with $u'$ odd, choose an odd multiplier inverse to $u'$
modulo $n/2^j$. Using the corresponding power of the auxiliary root
in the transfer sends the separation to $2^j$. Rotation and odd
multiplication preserve all charge tests, including the half-period
that represents negation.

For each listed separation $d$ enumerate all $\binom{n-2}{3}$ unordered
triples of distinct exponents outside $0,d$. Use the product of the
three ratios as a key and sum the integer charges for each key.
Reflection is a pair sum $d$ modulo $n$, the negative-product test
uses sum $d+n/2$, and the ratio tests use differences $\pm d$.
Antipodes differ by $n/2$. The largest charge sums are

| $n$ | $d=1$ | 2 | 4 | 8 | 16 | 32 | 64 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 64 | 6 | 8 | 8 | 7 | 8 | 0 | — |
| 128 | 6 | 8 | 8 | 8 | 7 | 8 | 0 |

The antipodal entries are zero by definition. All contributing triples
for a fixed outside pair map injectively into a single key group, each
with its charge preserved. Unavailable triples and extra equalities
in the auxiliary field only enlarge the bound.

## 4. Neighbor degrees from the parity of the outside set

Put $h=n/2$ and $g=n/16$. Let $r$ count the even exponents in $E$.
Pairs across parities have cap six. Within a parity class every pair
has cap eight except antipodes with cap zero and pairs separated by
an odd multiple of $n/8$ with cap seven.

For $s$ sites in one parity class, the maximum sum of these caps is
$$
 H(s)=8\binom s2-2(s-2g)_+-8(s-4g)_+-2(s-6g)_+,             \tag{3}
$$
where $x_+=\max(0,x)$. Indeed each parity class contains $g$ blocks
of eight sites with the same exponent modulo $n/8$. Each block splits
into two groups of four modulo $n/4$. With populations $a,b$, the
cross pairs lose $ab$ units from the cap eight. Within a group of four
there are two antipodal pairs, so the smallest number of selected
antipodal pairs is $(a-2)_+$ at population $a$. Thus for a block
population $s=0,\ldots,8$ the minimum of
$$
             ab+8(a-2)_++8(b-2)_+,\qquad a+b=s,\quad 0\le a,b\le4
$$
is respectively $0,0,0,2,4,14,24,36,48$. These losses have nondecreasing
increments $0,0,2,2,10,10,12,12$. Taking the cheapest increments
across the $g$ blocks, with earlier increments first at ties, proves (3).

Each neighbor earns at least two units in §2. The degree of the
member with outside parity count $r$ is therefore at most
$$
             D(r)=\left\lfloor
             \frac{6r(e-r)+H(r)+H(e-r)}2\right\rfloor .      \tag{4}
$$

## 5. Weighting the occupied columns

Assign weight $a_r=2/(2W-9D(r))$ to a member of type $r$.
The denominators are positive by the following finite ranges.

| $n$ | $e$ | $W$ | Minimum $D(r)$ | Maximum $D(r)$ |
|---:|---:|---:|---:|---:|
| 64 | 30 | 14820 | 1501 | 1656 |
| 128 | 62 | 124868 | 6573 | 7384 |

For a column $U$, let $j$ count even exponents in its complement.
An occupying member has $j-1\le r\le j+2$ since the column adds one
outside site or exchanges one mark for two outside sites. Set
$b_j=\max\{a_r\mid 0\le r\le e,\ j-1\le r\le j+2\}$.
For the weights $a_1',\ldots,a_m'$ of the occupants we have
$$
 b_j\ge\sum_i a_i'-\frac12\sum_{i<l}(a_i'+a_l').
$$
For one or two occupants the right side is their single weight or
their average. It is nonpositive for zero or at least three occupants.
Sum over all columns. By (1) and the nine common columns of a neighbor
pair, the contribution of each member on the right is at least
$a_r(W-9D(r)/2)=1$. Thus the list at $t$ hits has size at most
$$
             \left\lfloor\sum_{j=0}^{e-1}
                 \binom hj\binom h{e-1-j} b_j\right\rfloor. \tag{5}
$$
The binomial factors count the two parities in the complement.
Exact evaluation gives **172485915256866** at length 64 and
**218670697233063495179375049609398** at length 128. Equivalently,
round each $2^{160}a_r$ upwards to an integer, take the same column
maxima and divide the resulting sum by $2^{160}$ before flooring.
This conservative calculation gives the same two integers.

## 6. Adjacent failures and prime witnesses

At half rate the bound (5) gives safety through $n-k-2$ errors.
For the opposite crossing, group all $(k+1)$-subsets $S$ of $G$ by
the constant term $\lambda=L_S(0)$. There are $n$ possible values
since $-1\in G$. Rotation multiplies the term by a $(k+1)$st power,
which permutes $G$ since $k+1$ is odd. All classes have equal size.
Fix one class and use the centre $x^k+\lambda/x$. The polynomials
$$
                 f_S(X)=\frac{X^{k+1}+\lambda-L_S(X)}{X}
$$
have degree below $k$, are distinct and agree on their respective
$k+1$ sites. Their populations $\binom n{k+1}/n$ are
27767032438524099 and 184239584937908329739504521356773475,
respectively. They exceed every listed budget at their length. This
gives first failure at $n-k-1$ errors.

For the other dimensions, at $k$ hits the exact maximum is $\binom nk$.
Each $k$-subset determines at most one message by interpolation.
The centre $x^k$ realizes all subsets by $X^k-L_S(X)$, with exactly
the marked hits. At $k-1$ hits fixing one set of that size already
gives $p>B$ scalar messages by adding arbitrary multiples of its
vanisher. Thus whenever $\binom nk\le B$ the first failure is
$n-k+1$. The needed binomial counts are

| $n$ | $k=n/4$ | $k=n/8$ | $k=n/16$ |
|---:|---:|---:|---:|
| 64 | 488526937079580 | 4426165368 | 635376 |
| 128 | 1477806921502280666682474774300 | 93343021201262177400 | 1429702652400 |

In the first length-64 row the quarter-rate budget is below
$\binom{64}{16}$. At 17 hits each message uses at least 17 distinct
16-subsets and no two messages share one. The maximum is therefore
at most $\lfloor\binom{64}{16}/17\rfloor=28736878651740$, below the
minimum budget. This gives first failure at $64-16=48$ errors there.

For explicit primes in the lower part of each range take
$p=b2^{128}+1$ with $b=180489584578801$ at length 64 and
$b=222991079922696047073579072252901$ at length 128.
In each case $b$ is odd, $b<2^{128}$, and $3^{(p-1)/2}\equiv-1\bmod p$.
For any prime divisor of $p$, the order of three modulo that divisor
is a multiple of $2^{128}$. Hence the divisor exceeds $\sqrt p$,
proving primality. The same argument with $P=5\cdot2^{25}+1$
certifies the auxiliary prime in §3.

## Reproduction

Run the [finite verifier](../../../scripts/probes/probe_exchanged_hits.py)
from the repository root with Python assertions enabled.

    python3 -B scripts/probes/probe_exchanged_hits.py

The finite charge maxima and column sums apply at the two stated
lengths. Their transfer bounds depend on the length through
$\varphi(n)$ and do not settle the production instances.
