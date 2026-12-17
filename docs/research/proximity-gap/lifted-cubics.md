# Seven- and eight-word cubic lists at quarter rate

Let $n=16s$ with $s\ge1$, and let $F$ contain a multiplicative subgroup
of order $n$. On any coset of this subgroup take message dimension
$k=4s$. Write $e_*(B)$ for the smallest integer error count for which
some closed ball contains more than $B$ words.

Two families of cubics give the following bounds at every positive
interleaving width. The first supplies the first five rows. The second
supplies the last two. Both constructions work in every admissible field.
The [verifier](../../../scripts/probes/sixteen_cubics/lift.py) uses exact
integer arithmetic.

| Budget $B$ | Guaranteed agreements for $B+1$ words | First failure at most |
|---:|---:|---:|
| 1 | $10s-1$ | $6s+1$ |
| 2 | $\lfloor(26s-2)/3\rfloor$ | $\lceil(22s+2)/3\rceil$ |
| 3 | $\lfloor(34s-3)/4\rfloor$ | $\lceil(30s+3)/4\rceil$ |
| 4 | $\lfloor(41s-4)/5\rfloor$ | $\lceil(39s+4)/5\rceil$ |
| 5 | $\lfloor(49s-5)/6\rfloor$ | $\lceil(47s+5)/6\rceil$ |
| 6 | $\lfloor(54s-5)/7\rfloor$ | $\lceil(58s+5)/7\rceil$ |
| 7 | $\lfloor(61s-5)/8\rfloor$ | $\lceil(67s+5)/8\rceil$ |

In particular, **at length 16 the first failure is nine errors for
budgets four through seven**. At the second sixteen-site centre the
complete list with seven agreements has exactly eight words in every
admissible field. The [separate upper census](seven-cubic-agreements.md)
shows that this centre is extremal in characteristic zero and
characteristic $p>2^{124}$.

The table gives ceilings for the unrestricted problem. For example,
the [separate quartet](sixteen-all-rate-thresholds.md#the-quarter-rate-quartet)
already attains eight errors at length 16 and budget three.
For each row we prove optimality among the indicated family's subsets
with one common multiplier of degree at most $s-1$, including the
adjustments below in characteristics seven and seventeen. These small
budgets leave the much larger production budgets open.

## First family of quotient polynomials

Scale the domain to the subgroup. The map $x\mapsto x^s$ has image
$\mu_{16}$ and fibres of size $s$. Choose any primitive sixteenth root
$z$ and number the fibres by $x^s=z^j$. Put
$$
L_{a,b,c}(Y)=(Y-z^a)(Y-z^b)(Y-z^c).
$$
Use the following leading coefficients.
$$
\begin{aligned}
a&=(1+z^3-z^4-z^7)/2,\\
b&=-1+z+z^2-z^3+z^5-z^6-z^7,\\
c&=z-z^2+z^3-z^5+z^6-z^7,\\
d&=1+(z^3-z^5)/2.
\end{aligned}
$$
In index order $0$ through $6$, take
$$
(f_0,\ldots,f_6)=
(0,L_{0,1,2},aL_{0,1,3},bL_{1,4,14},cL_{1,3,15},
 dL_{0,4,15},dL_{2,3,14}).
$$
For each fibre $j$, let $C_j$ be the indicated index set, writing
$0125$ for $\{0,1,2,5\}$. Set $y_j=f_{\min C_j}(z^j)$.

| $j$ | $C_j$ | $j$ | $C_j$ |
|---:|---|---:|---|
| 0 | 0125 | 8 | 2345 |
| 1 | 01234 | 9 | 56 |
| 2 | 016 | 10 | 346 |
| 3 | 0246 | 11 | 136 |
| 4 | 035 | 12 | 145 |
| 5 | 2 | 13 | 2 |
| 6 | 146 | 14 | 036 |
| 7 | 1235 | 15 | 045 |

Every index in $C_j$ gives the value $y_j$. Every index occurs in
seven rows, so the quotient centre has at least seven words with
seven agreements each. For reproducibility, work in
$\mathbb Z[Z]/(Z^8+1)$ with $Z$ mapping to $z$. The verifier doubles
all the polynomials to clear denominators. It checks the table by
multiplying the displayed linear factors and reducing $Z^8=-1$.
The norms of $2a,2b,2c,2d$, obtained by multiplying the eight odd
conjugates, are $32,256,4096,4$. They remain nonzero in all admissible
fields since characteristic two cannot have an element of order 16.
The six nonzero polynomials have different sets of three roots and
are therefore distinct.

### Exactly when extra equalities occur

Over the cyclotomic field each row consists of its displayed class
and singletons outside that class. Of the nonzero differences
$2f_i(z^j)-2f_k(z^j)$, only two have norms with odd factors. Both
are for the pair $(2,6)$, at exponents $13$ and $15$, with norms
$64\cdot7^4$ and $256\cdot7^4$, respectively. Since each norm is a
product containing the difference itself, a new equality forces its
characteristic to divide the norm.

In characteristic seven,
$$
Z^8+1=(Z^4-3Z^2+1)(Z^4+3Z^2+1).
$$
Modulo the first quartic the two differences vanish. Modulo the
second their remainders are $4+4Z+4Z^2$ and $5+2Z+Z^2+4Z^3$.
The norms of these representatives are $65536$ and $324164$, both
prime to seven. Hence exactly two tables are possible. In the
**exceptional case**
$$
 \operatorname{char} F=7,\qquad z^4-3z^2+1=0,
$$
indices $2,6$ merge at $13$ and $15$. This enlarges $C_{13}$ to
$26$ and creates a second pair $26$ disjoint from $C_{15}$. Every
other case uses the original table. In characteristic seven both
quartics split in $F$, because the domain supplies all sixteen
roots of unity. One can therefore choose $z$ to obtain the improved
construction in that characteristic.

## Simultaneous lifts

Choose $s-1$ distinct sites and let $H$ be the product of their
monic linear factors. For any chosen subset of the seven indices use
$$
P_i(X)=H(X)f_i(X^s).
$$
The degrees are at most $(s-1)+3s=4s-1$. Composition with $X^s$,
multiplication by the nonzero polynomial $H$, and then evaluation on
the domain preserve distinctness. Receive zero at the roots of $H$.
At a nonroot site $x$ in fibre $j$ one may choose any class of
equal quotient values and receive $H(x)$ times that value.

### Two through six words

For each selected subset $S$, the following table gives the number
$u$ of fibres where the retained values are all distinct. In every
other fibre there is a unique repeated class among the retained
values. Choose that class. Each retained word belongs to exactly
$r$ such classes, as one checks in the quotient table.

| Number $L$ | $S$ | $u$ | $r$ |
|---:|---|---:|---:|
| 2 | 01 | 13 | 3 |
| 3 | 013 | 9 | 5 |
| 4 | 0134 | 3 | 7 |
| 5 | 01356 | 2 | 7 |
| 6 | 013456 | 2 | 7 |
| 3, exceptional case only | 236 | 7 | 6 |

Fibre $5$ is always one of the $u$ fibres. Put all $s-1$ roots of
$H$ there. Share the remaining $us-(s-1)$ sites of these $u$ fibres
cyclically among the $L$ words, receiving the assigned word's value.
The minimum number of agreements is
$$
rs+s-1+\left\lfloor\frac{us-(s-1)}{L}\right\rfloor .
$$
This gives the first five rows of the opening table and the stronger
three-word guarantee $\lfloor(27s-2)/3\rfloor=9s-1$ in the exceptional
case. In particular six distinct words can share a centre at seventeen
errors on 32 sites.

### Seven words

Use the default centre $H(x)y_j$ including at the common roots.
Each word starts with $7s$ credited matches. The classes at $12,13,14$
partition all seven indices in the original table. Distribute the
$s-1$ roots cyclically over these three fibres. A word misses the
benefit of a common root precisely when it already agreed there.
Thus each misses at most $\lceil(s-1)/3\rceil$ benefits, giving
$$
7s+s-1-\lceil(s-1)/3\rceil
=\left\lfloor(23s-2)/3\right\rfloor .
$$
This lower bound remains valid if further values coincide.

In the exceptional case, word $6$ starts with $8s$ matches thanks to
fibre $13$. After ignoring that word, the classes at $2,5,9,10$
are $01,2,5,34$, respectively. These partition the other six words.
Distribute the roots cyclically over these four fibres instead. The
resulting minimum is at least
$$
7s+s-1-\lceil(s-1)/4\rceil
=\left\lfloor(31s-3)/4\right\rfloor ,
$$
which word $6$ already meets. All allocations respect fibre capacity,
since there are only $s-1$ roots in total.

Scaling the variable back gives the same result on every coset.
Repeating the scalar word and centre in every row preserves all
distances at every positive interleaving width.

## Optima within this family

Allow any nonzero $H$ of degree at most $s-1$, any subset of the
seven polynomials and arbitrary sitewise centre choices. For a
nonempty subset $T$ of retained words let $w=|T|$, and let $M_j$
be the largest size of an equality class on $T$ at $z^j$. Put
$P=\sum_j M_j$ and $a_*=\min_j M_j$. At each nonroot, at most
$M_j$ members of $T$ can match a single value. Each common root
increases this allowance by at most $w-a_*$. Hence any common
agreement guarantee $A$ obeys
$$
wA\le sP+(s-1)(w-a_*).
$$
For repeated scalar words this also follows by projecting any joint
centre to its first row.

For $L=2,\ldots,6$ take $T$ to be all $L$ selected words. The
maximum $P$ over all subsets of each size, computed directly from
the equality tables, is as follows.

| $L$ | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|
| Original table | 19 | 24 | 31 | 37 | 44 |
| Exceptional table | 19 | 25 | 31 | 37 | 44 |

Since $a_*\ge1$, the bound gives precisely the integer guarantees
above. For seven words take $T=\{2,5,6\}$ in the original table
and $T=\{1,2,3,5\}$ in the exceptional table. The corresponding
triples $(w,P,a_*)$ are $(3,21,1)$ and $(4,28,1)$. Both bounds
are attained. This proves optimality at each size for this family,
even when the centre varies inside a fibre.

## The exact list at the first sixteen-site centre

For $s=1$ and the fixed centre $(y_j)$, there are **exactly seven**
polynomials of degree below four with at least seven agreements,
except in characteristic 17 at $z\in\{5,7,10,12\}$, where there
are **eight**. This is a statement about one centre. Other centres
may have larger lists.

Here is the finite proof. For every five-set $U$ of indices take the
determinant $\Delta_U$ of the five rows
$$
(1,Z^j,Z^{2j},Z^{3j},2y_j),\qquad j\in U,
$$
where the last coordinate is formed over the integral cyclotomic
ring as in the verifier. The first four columns have rank four
after every admissible specialization, by Vandermonde. Thus a
seven-set $S$ lies on a cubic of degree at most three precisely
when all 21 determinants for $U\subset S$ vanish. The factor of
two in the last column is harmless.

For each $S$, form $G_S$ as the gcd of the odd parts of the
absolute norms of these 21 determinants, taking the odd part of
zero to be zero. In characteristic zero one needs $G_S=0$.
In positive characteristic $p$ one needs $p\mid G_S$. Expansion
along the last column gives the following exhaustive counts.

| $G_S$ | $0$ | $1$ | $7^4$ | $17^2$ |
|---|---:|---:|---:|---:|
| Number of seven-sets | 7 | 11,424 | 7 | 2 |

The seven sets with $G_S=0$ are exactly the displayed supports.
Each of the seven with $G_S=7^4$ shares six sites with the
displayed support of word $6$, forcing the very same polynomial
whenever it occurs. For the two sets with $G_S=17^2$, reduce all
21 determinants at each of the eight primitive sixteenth roots
in $\mathbf F_{17}$. The first set $\{1,2,4,5,6,10,13\}$ works
exactly at $5,7$. The second $\{1,2,5,10,12,13,14\}$ works
exactly at $10,12$. In that characteristic the original seven
polynomials each have exactly their displayed seven hits, so
these new supports produce an eighth word. An extension field of
characteristic 17 has the same primitive sixteenth roots. Finally,
for a repeated centre and any positive width, all rows of a
matching word agree on at least seven common sites. They must be
identical by the degree bound.

## A second family with eight words

Keep the locator notation above, and put $U=z+z^3-z^5-z^7$. Use
new indices $0,\ldots,7$ and new polynomials
$$
\begin{aligned}
g_0&=0,&g_1&=2L_{0,1,8},\\
g_2&=(2+U)L_{0,2,7},&g_3&=(1+z^4)L_{0,8,13},\\
g_4&=(1-z^4)L_{1,2,10},&g_5&=2L_{2,10,13},\\
g_6&=(2-U)L_{7,8,10},&g_7&=g_1-2L_{5,6,14}.
\end{aligned}
$$
For each $j$ choose the value of the first polynomial listed at
that site. The seven prescribed agreements of each word are as
follows.

| Word | Agreement exponents |
|---:|---|
| 0 | 0, 1, 2, 7, 8, 10, 13 |
| 1 | 0, 1, 3, 5, 6, 8, 14 |
| 2 | 0, 2, 3, 4, 6, 7, 15 |
| 3 | 0, 4, 5, 8, 11, 12, 13 |
| 4 | 1, 2, 6, 9, 10, 11, 14 |
| 5 | 2, 3, 4, 9, 10, 12, 13 |
| 6 | 3, 7, 8, 10, 12, 14, 15 |
| 7 | 4, 5, 6, 9, 12, 14, 15 |

The table follows by reducing modulo $Z^8+1$. The identity
$(U^2-4)^2=8$ proves $2\pm U\ne0$. Also $z^4$ has order four.
Hence words 1 through 6 have degree three and different zero
triples. Word 7 has degree at most two by cancellation, and
$g_7(1)=-2L_{5,6,14}(1)\ne0$. This proves distinctness.

Apply the same determinant test as before at this new centre,
using its integral values directly. The seven-set counts are
$$
\#\{G_S=0\}=8,\qquad
\#\{G_S=1\}=11418,\qquad
\#\{G_S=17^2\}=14.
$$
The eight zero cases are exactly the displayed supports. Each of
the fourteen remaining candidates shares six hits with one of
those supports. Any polynomial fitting it must equal that listed
word. This proves the asserted exact list of eight, also after
interleaving by repetition.

### All eight words on a long domain

Use $H(X)g_i(X^s)$ and the default centre multiplied by $H$.
Place the $s-1$ roots of $H$ by cycling through the fibres
$$
 1,\ 15,\ 3,\ 11,\ 13,\ 5,\ 7,\ 9.
$$
Each support contains three odd exponents. Its intersection with
each prefix of length $r=1,\ldots,8$ is bounded respectively by
$1,1,2,2,2,3,3,3$ from the table. These are exactly
$\lceil3r/8\rceil$. Each word therefore gains at least
$(s-1)-\lceil3(s-1)/8\rceil$ agreements. The total guarantee is
$$
 7s+\lfloor5(s-1)/8\rfloor=\lfloor(61s-5)/8\rfloor .
$$

### Seven words on a long domain

Omit word $4$. In fibre $11$ the default class among the retained
words is now just $3$, and words $0,7$ share a different value.
Indeed $g_7(z^{11})=0$ by direct substitution. This gives a choice
between keeping one agreement and gaining two others.

Write $s-1=7q+r$, $0\le r<7$. For each of the $q$ full blocks put
six roots in fibre $11$ and one in fibre $9$. At nonroots make the
following changes per block.

* Receive word $3$ twice in fibre $1$ and once each in $7,9,15$.
* At one site of fibre $11$ receive word $0$, matching word $7$ too.

A common root gives each word outside that fibre's displayed class
one additional agreement. A change to word $3$ costs each member
of the old class one agreement and gives word $3$ one. At fibre
$11$ a switch costs word $3$ one and benefits $0,7$. In order
$0,1,2,3,5,6,7$ the seven roots give
$(7,7,7,1,6,7,6)$ extra hits and the switches give
$(-2,-2,-2,4,-1,-2,-1)$. Thus every retained word gains five.

Place the last $r$ roots cyclically in $1,9,11$. The corresponding
classes among the seven retained words are $01,57,3$, pairwise
disjoint. Each word gains at least $r-\lceil r/3\rceil$, equal to
$\lfloor5r/7\rfloor$ for $0\le r<7$. The $q$ blocks consume at
most $7q$ sites in any fibre, leaving enough room for the residual
roots. This proves
$$
 7s+\lfloor5(s-1)/7\rfloor=\lfloor(54s-5)/7\rfloor .
$$
Any further equalities in small characteristics only increase the
number of matches credited by these rules.

### Exact optima for the second family

Over the cyclotomic field, the only repeated class outside the
displayed matches is $07$ in fibre $11$. The verifier checks that
all nonzero pair differences have norms with odd part $1$ or
$17^2$. Thus additional equalities can arise only in characteristic
17. In that case every primitive sixteenth root belongs to
$\mathbf F_{17}$. Direct evaluation gives the following additions.

| $z$ in characteristic 17 | Additional equalities |
|---|---|
| $3,6$ | $24$ in fibre $8$, $23$ in fibre $14$ |
| $5,7$ | word $2$ joins class $34$ in fibre $11$ |
| $10,12$ | word $6$ joins class $34$ in fibre $11$ |
| $11,14$ | $46$ in fibre $0$, $36$ in fibre $6$ |

When word $i=2$ or $6$ joins class $34$, omit the other member of
$\{2,6\}$ for the seven-word construction. Word $i$ now has $8s$
default matches. Write $s-1=5q+r$, $0\le r<5$. Per full block put
one root in fibre $3$, two in $7$ and two in $15$, then switch a
single nonroot in fibre $11$ from the default class to $07$. Each
retained word other than $i$ gains four, and $i$ loses one. Put
the last $r$ roots in the first $r$ fibres of $3,7,15,11$. On
ignoring $i$ their classes $15,0,7,34$ are disjoint. Hence each
other word gains at least $\lfloor4r/5\rfloor$ and word $i$ still
has at least $8s-q$ hits. This gives the improved guarantee
$\lfloor(39s-4)/5\rfloor$. It applies with a suitable choice of
$z$ on every admissible domain in characteristic 17.

To certify optimality, allow integer weights on the retained words.
For each weight vector let $w$ be the total weight and redefine
$M_j$ as the largest total weight of a single class at site $j$.
The same bound $wA\le sP+(s-1)(w-a_*)$ holds by counting matches
with multiplicity. Each string in the next table gives weights
in order $0,\ldots,7$. All listed vectors have $P=7w$.

| Field case | Weights for eight words | Available weights for seven words |
|---|---|---|
| Characteristic 17, $z=5,7$ | 21033142 | 01011120, 10011101, 11002111, 11011011, 11020111 |
| Characteristic 17, $z=10,12$ | 21433102 | 00111000, 10011101, 11102101, 11120101 |
| All other cases | 21033142 for $z=3,6$ in characteristic 17, otherwise 21433102 | 00122010, 10011111, 10111101, 22104212, 22140212 |

For eight words $w=16$ and $a_*=6$ in every row. For each omitted
word the seven-word column contains a vector with a zero at that
index. Directly summing the classes gives $a_*/w\ge1/5$ in the
first two rows and $a_*/w\ge2/7$ in the last. These upper bounds
match the corresponding guarantees after rounding down. This proves
the exact common-multiplier optima for seven and eight words selected
from this second family.

## Unrestricted first-failure bounds

For $L=B+1$ distinct words let $m_x$ count their matches to the
centre at site $x$. Each pair agrees on at most $4s-1$ sites, by
choosing a row in which the polynomials differ. Summing
$(m_x-t)(m_x-t-1)\ge0$ for an integer $t>0$ gives
$$
2tL(16s-e)\le L(L-1)(4s-1)+16s\,t(t+1).
$$
Use $t=2$ for five words, $t=3$ for six and seven, and $t=4$ for eight. This yields
$$
e_*(4)\ge\lceil(36s+5)/5\rceil,\qquad
e_*(5)\ge\lceil(44s+5)/6\rceil,\qquad
e_*(6)\ge\lceil(52s+7)/7\rceil,\qquad
e_*(7)\ge\lceil(60s+7)/8\rceil .
$$
At $s=1$ these bounds give the stated exact thresholds. At $s=2$,
$e_*(4),e_*(5)\in\{16,17\}$ and $e_*(6),e_*(7)\in\{16,17,18\}$.

## Reproduction

Run `python3 -B scripts/probes/sixteen_cubics/lift.py` from the repository
root. The verifier checks the identities, all subsets used in the
optimality proofs and every seven-set in both determinant counts. It
also checks the allocations for $1\le s\le1000$ in the first family,
$1\le s\le112$ in the second and $s=2^{26}$ in both. It evaluates
both families' actual words and centres on twelve domains through
length 1024 over $\mathbf F_{12289}$. These are written proofs with
an exact arithmetic certificate.
