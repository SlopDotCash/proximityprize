# An opposite fibre for the named lists and a limit on mixed powers

Written proof with an [integer verifier](../../../scripts/probes/probe_list_quotients_transfer.py).
Run `python3 -B scripts/probes/probe_list_quotients_transfer.py`.
The comparisons use [the named table](full-prize-review.md) and
[the sponsor table](grand-list-experiments.md) at `bfc73b45d`.
These are upper bounds on the first failing error count, at every
positive width on every smooth coset of order $n=2^{30}$.

| Rate | Prime | Previous | Failure by | Gain | List at least |
|---|---|---:|---:|---:|---:|
| 1/2 | first | 494,927,873 | **494,925,585** | 2,288 | 1,074,065,429 |
| 1/2 | second | 494,927,873 | **494,927,059** | 814 | 2,147,601,682 |
| 1/8 | first | 918,552,577 | **918,552,552** | 25 | 1,073,742,660 |
| 1/8 | second | 918,552,577 | **918,552,569** | 8 | 2,147,485,673 |

The [signed refinement](named-cubic-opposite.md) improves the two half-rate ceilings
by another five and three errors. The independent counts here also certify
the two eighth-rate bounds. The last section limits mixed-power variants.

The primes are $365375409332725729550921208179070755120141565953$
and $730750818665451459101842416358141509841924915201$.
The verifier checks full-order witnesses 3, 37 and 7 respectively for
these two primes and the BLS scalar modulus, recursively certifying the
factors of $p-1$ by Lucas or trial division. It checks roots of order
$n$. The budgets $\lfloor p/2^{128}\rfloor$ are $2^{30}$, $2^{31}$
and $154095187621958656428822154526901524485$.

## Two compatible labels

Combine [negative doubling](new-quotient.md) with the
[opposite-anchor allocation](pole-palette.md). Put $N=2^{d+1}$,
$h=n/N$, $t=k/h+4$, and take $\zeta$ of order $N$.
Omit both $1,-1$. Each odd exponent has a path under $j\mapsto-2j$
ending just before $N/2$. Require $u$ chosen exponents per path.
For each selected internal exponent expand its factor to the leaves,
using
$$
 Y-\zeta^j=-Y\zeta^j(Y^2-\zeta^{-j})\pmod{Y^3-1}.
$$
Let $S$ sum the expanded parent indices with repetitions. For the
monic locator $L_T$ on the $t$ chosen roots there are $D=uN/2-t$
expansions. Modulo $Y^3-1$ the result is
$(-Y)^D\zeta^S(Y^{N/2}+1)^u$. Each step changes the exponent sum
by $N/2-2j$, so $L_T(0)=\zeta^{2S}$. Thus $S$ fixes the remainder
modulo $A=Y(Y^3-1)$.

Pair each exponent with its negative. The pairs form one tree of
$d$ levels rooted at $\{\pm N/4\}$. Orient each child pair so its
first entry maps to the parent's first entry. For each pair let $x$
be its occupancy and at each fork record the signed difference
$\delta=x_L-x_R$. The order of the two children is fixed arbitrarily.
Each pair path has sum $2u$. Negating the **roots** exchanges sibling
pairs and fixes the top pair, so the new path sums follow from
$2u$ and the differences. With $U_j=(1-\zeta^j)(1-\zeta^{-j})$
one has $U_j=U_L U_R$ at every fork by multiplication.
Consequently $L_T(-1)^2$ is fixed by $S$ and the difference vector.
Indeed it equals $L_T(0)$ times the product of $U$ on the leaves
raised to the new path sums, since $t$ is even. Allow both signs.

There is a saving before pigeonholing. $S$ is even and $S/2\bmod2$
is the parity of the number of selections at indices $2\bmod4$.
Only those expansions contribute, and strict ancestors contribute
an even number of copies there. This parity is the sum modulo two
of the differences between sibling pairs one level above the leaves.
Thus each vector specifies a bit, leaving only $N/4$ phases.

## Counts and lift

For a prescribed difference vector tabulate counts by the two oriented
path targets, root occupancy and size. At a leaf each bit pair $(a,b)$
contributes once at $(a,b,a+b,a+b)$. Join two child rows
$(v,w,r,s)$ and $(v,w,r',s')$ only for equal oriented targets and
$r-r'=\delta$. Multiply counts and add once for each root bit pair
at $(v+a,w+b,a+b,s+s'+a+b)$. This partitions selections uniquely.
Keep $(u,u,*,t)$ at the top. Identical tables can be grouped with
multiplicity, counting both child orders for distinct groups since
swapping merely reverses the new difference. Retain vectors of
$\sum|\delta|$ at most $R$ and take the $K$ largest populations
of the indicated bit. Their total is $M$.

| $N$ | $t$ | $u$ | $R$ | Bit | $K$ | $M$ |
|---:|---:|---:|---:|---:|---:|---:|
|128|68|3|4|0|1,833|34,370,093,726|
|128|68|3|4|0|5,148|68,723,253,810|
|256|36|1|6|0|83,595|68,719,530,214|
|256|36|1|6|1|244,163|137,439,083,072|

Fix a phase containing at least $\lceil4M/N\rceil$ sets and one
representative locator $L_*$ there. Normalize the coset by scaling.
Let $H$ vanish on $h-1$ sites over $Y=X^h=1$ and have degree $h-1$.
Use messages $H(X)(L_*-L_T)(X^h)/A(X^h)$, dividing as polynomials.
Monicity gives degree at most $h(t-5)+h-1=k-1$ and distinct locators
give distinct evaluations. Receive zero over 1 and $HL_*/A$ elsewhere,
except over $-1$, where each of at most $2K$ values $v=L_T(-1)$
gets $g=\lfloor h/(2K)\rfloor$ disjoint sites receiving
$H(L_*(-1)-v)/A(-1)$. Every word has $(t+1)h-1+g$ or more hits.
Repeat the row for any positive width.

At quarter rate $N=128,t=36,u=2$ the full recurrence without a cutoff
gives 71,522,168,165 sets. Even the better bit needs 26,264,976 vectors
to cross the first budget by this averaging argument. Only 4,194,304
fit with both signs at gain one. Neither bit crosses the second budget.
This leaves **763,363,329 / 771,741,384** unchanged. The count does
not exclude phase concentration or actual field coincidences.
The verifier also exhausts all 16,384 supports at $N=16$ and checks
both labels by field arithmetic on all three primes.

## A limit on mixtures of cyclic powers

Here is a separate obstruction for the **sponsor** budgets. Allow any
two or more distinct dyadic arities $2\le b\le N$, choosing one sign
per arity. Prescribe one arbitrary path vector for each map
$j\mapsto\mp bj$ on nonzero indices, corresponding to
$Y^{b\pm1}-1$. Allow the divisor $Y$ times the lcm of all those
cyclic polynomials, or any factor. The negative substitution is
$-Y\zeta^j(Y^b-\zeta^{-j})$ and the positive one is $Y^b-\zeta^j$
in their respective quotients. We ignore any further phase costs.

Let $c$ be the largest arity. Since all cyclic factors contain $Y-1$,
the degree is at most $2+\sum_{b=2,4,\ldots,c}b=2c$.
For $c\ge8$ subtract two more. Omitting any arity or switching a
sign already saves at least two, and otherwise $Y^3-1$ divides
$Y^9-1$. Write $D$ for this degree bound. Under the ordinary
monic degree rule $t\le k/h+D$ (round down if needed), selected
fibres plus $h-1$ common roots give at most $k+(D+1)h-1$ hits.

To improve even the rounded gains $\Delta=3\cdot2^{22},5\cdot2^{21},
2^{23},2^{22}$ in descending rate order requires $(D+1)h>\Delta$.
Use just the $c$-path constraint. By the
[antichain and splitting arguments](new-quotient-limits.md),
$N/c\le128$ gives at most $\binom{127}{63}$ sets at fixed size.
For $N/c\ge256$ the strict inequality leaves only

* rate $1/16$, $N/c=256$, where $t\le18c$ and at most
  $\lfloor(t-1)/(c-1)\rfloor\le23$ splits among 255 internal
  nodes give at most $\binom{278}{23}$ sets for $t>0$, or
* $c=4$ with $N=1024$ at eighth rate or $N=2048$ at sixteenth,
  both with $t\le136$.

For the last two forests the three root indices $N/4,N/2,3N/4$
give complete quaternary trees of depths $(5,5,5)$ or $(5,6,5)$
by their 2-adic valuations. Put $z=3/5$ and
$F_0(u)=[u=0]$, $F_j(u)=F_{j-1}(u)^4+zF_{j-1}(u-1)^4$.
For arbitrary prescribed leaf targets the generating function
weighted by $z^{|T|}$ is at most the geometric mean of $F_j$
at these targets. Induct on depth, conditioning on the root bit
$a$. The four subtree bounds multiply to the geometric mean of
$z^a F_{j-1}(u-a)^4$ after including the root weight.
Summing over $a$ gives the claim by Hölder over the leaves.
Thus multiply the three depth maxima and divide by $z^{136}$.
Both results are below $2^{109}$. The probe checks all 1,740
degree envelopes and both rational comparisons with integers.

All caps are below the BLS budget. This rules out improving
**524,287,967 / 794,820,609 / 931,135,489 / 1,002,438,657**
in this mixed family. It leaves open multiple vectors, additional
coefficient cancellation, shifted poles and partial-fibre gains
such as those above. No exact production threshold follows.
