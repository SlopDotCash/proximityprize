# How far can one power substitution go?

The [cubic denominator](new-quotient.md) extends to a family indexed by
powers of two. The following counting argument rules out further gains at
the four sponsor rates **from the guaranteed selected fibres and common
zeros in one fixed path vector**. It permits nonconstant path vectors.
It leaves open extra agreements at poles, combining many path vectors,
finite-field coincidences and other denominators.

## The family

Write $n=2^{30}=Nh$ and take $2\le b\le N$, with $b,N$ powers of two.
On the nonzero residues modulo $N$ use the parent map
$j\mapsto -bj$ until it reaches zero. The last nonzero nodes are the
roots of a forest. Its internal nodes are exactly the $N/b-1$ nonzero
multiples of $b$. Each internal node $j$ has $b$ children $i$ satisfying
$-bi=j\bmod N$. With $\zeta$ of order $N$, modulo $Y^{b+1}-1$ one has
$$
 Y-\zeta^j = -Y\zeta^j \prod_{i:\,-bi=j}(Y-\zeta^i)
            = -Y\zeta^j(Y^b-\zeta^{-j}).
$$
The positive map $j\mapsto bj$ gives the analogous substitution
$Y-\zeta^j=Y^b-\zeta^j$ modulo $Y^{b-1}-1$. The larger degree is the
more generous choice for a bound on guaranteed agreements.

Take $t$ selected nodes and prescribe for each leaf the number of selected
nodes on its path to the root. After expansion this fixes the leaf factors
with multiplicity. We allow every set with this path vector, ignoring any
extra phase or constant-coefficient conditions. As in the cubic construction,
one subtracts two monic locators, divides by a denominator of degree at
most $b+2$ and multiplies the composition at $X^h$ by a common factor
of degree $h-1$. The ordinary degree guarantee for dimension $k$ uses
$t\le\lfloor k/h\rfloor+b+2$, giving
$$
 th+h-1\le k+(b+3)h-1.
$$
We consider this degree guarantee only. Additional cancellations of
leading coefficients would be an extra hypothesis.

## Three bounds uniform in the path vector

**Internal nodes.** Write $I=N/b-1$. The selected internal nodes
determine the selected leaves by the path equations. Moreover, if $w_j$
counts leaves below internal node $j$, the sum of all path counts minus
$t$ equals
$$
 \sum_{\text{selected internal }j}(w_j-1).
$$
Each weight is positive. The possible sets of internal nodes therefore
form an antichain, of size at most $\binom I{\lfloor I/2\rfloor}$.
Indeed a uniform random ordering has at most one antichain member as
an initial segment, and each member has probability at least the
reciprocal of that binomial coefficient.

**Splitting from the minimum.** At every node $v$ let $m_v$ be the
minimum prescribed count over its descendant leaves. Put $m=0$ above
each root. Start with $m_v-m_{\rm parent}$ tokens at $v$, allowing
multiplicity. These nonnegative counts realize the prescribed path
vector by telescoping. They depend only on that vector.

Every selection arises from these tokens by splitting some tokens
into $b$ tokens, one on each child. To see this, let $a_v$ count
selected nodes on the path down to $v$ including $v$. Then $a_v\le m_v$,
with equality at leaves. At node $v$, after receiving splits from the
parent, there are $m_v-a_{\rm parent}$ tokens. Keep the selection
indicator and split the remaining $m_v-a_v$. This proves the claim
inductively. If the initial number of tokens is $r>0$, there are
$e=(t-r)/(b-1)$ split operations. The multiset of nodes where these
occur determines the result. With at most $23$ operations and at
most $255$ internal nodes the population is at most
$\binom{255+23}{23}$ by padding with a dummy symbol.

**Binary forests.** When $b=2$, order the initial tokens and order
the children at each node. The full binary split histories form
ordered forests on $r$ roots and $t$ leaves, each history determining
the final selection. Their count is at most the number of ordered
full binary trees on $t$ leaves. Indeed graft the $r$ trees onto the
leaves of a fixed ordered binary tree with $r$ leaves. This is
injective since the grafting positions are fixed. The latter count
is the Catalan number $\binom{2t-2}{t-1}/t$ by the usual decomposition
into left and right subtrees. For $t=0$ there is only one choice.

## Sponsor arithmetic

Compare guaranteed agreements to $k+\Delta-1$ with the following
values of $\Delta$. At half rate we even discard the additional
agreements in the [partial opposite fibre](pole-palette.md).

| Rate | $\Delta$ |
|---|---:|
| $1/2$ | $3\cdot 2^{22}$ |
| $1/4$ | $5\cdot 2^{21}$ |
| $1/8$ | $2\cdot 2^{22}$ |
| $1/16$ | $2\cdot 2^{21}$ |

A strict gain requires $(b+3)h>\Delta$. When $N/b\le128$ the internal
node bound gives at most $\binom{127}{63}$. In the remaining cases
$N/b\ge256$. At half and quarter rate this already contradicts the
strict gain condition. At eighth and sixteenth rates with $b=2$, a
strict gain requires respectively $N\le512$ and $N\le1024$, whence
$t\le68$ in either case. The binary bound gives at most
$\binom{134}{67}/68$. For $b\ge4$ the eighth rate is excluded because
$N\ge256b\ge128(b+3)$. At sixteenth rate $N<256(b+3)$ forces $N/b=256$.
Then $t\le17b+2$, so $e\le(17b+1)/(b-1)\le23$ and the split multiset
bound applies.

All three upper bounds are smaller than the BLS12-381 scalar-field
budget, hence also smaller than the larger sponsor budgets. The
[integer verifier](../../../scripts/probes/sponsor_ceilings/new_quotient_limits.py)
checks these inequalities and all $1,860$ parameter triples.

## A bound on unions of prescribed path vectors

At binary branching we can do better by keeping track of selection
size. For a prescribed path vector $V$, write
$H_d(V;z)=\sum_T z^{|T|}$ over all selections giving that vector
on the tree of $d$ levels. Write $F_d(u;z)$ for its value at a
constant vector $u$. For integer $u$ the recursion is
$$
 F_0(u;z)={\bf1}_{u=0},\qquad
 F_d(u;z)=F_{d-1}(u;z)^2+z F_{d-1}(u-1;z)^2.
$$
In particular, negative targets contribute zero. For $z>0$ and
$L=2^{d-1}$ leaves,
$$
 H_d(V;z)\le\prod_{i=1}^L F_d(V_i;z)^{1/L}
             \le \max_u F_d(u;z).
$$
For $d=1$ this is equality in the first step. Otherwise condition on
the root indicator $a\in\{0,1\}$. The two subtrees have $L/2$
leaves and their targets decrease by $a$. By induction the contribution
is at most $\prod_i (z^a F_{d-1}(V_i-a;z)^2)^{1/L}$. Sum over $a$
and use Hölder with $L$ equal exponents.

For $z=a/b\le1$ this gives an upper bound on **all selections of
size at most 68 together** per path vector. Compute integers
$I_d(u)=b^{2^d-1}F_d(u;a/b)$ via
$I_d(u)=bI_{d-1}(u)^2+aI_{d-1}(u-1)^2$. Each counted selection
contributes at least $z^{68}$. Divide the largest $I_d(u)$ by
$a^{68}b^{2^d-1-68}$ and round down.

| Rate | $N$ | $z$ | Per-vector bound | Minimum vectors above BLS budget |
|---|---:|---:|---:|---:|
| $1/4$ | 256 | $5/8$ | 364594550741293673588645 | 422,648,082,119,309 |
| $1/8$ | 512 | $5/11$ | 56954197073393723021530462709 | 2,705,598,456 |
| $1/16$ | 1024 | $5/13$ | 68511969486012970977760712644471 | 2,249,172 |

At each quotient, even $2h$ different path vectors together fall
short. This leaves open a collision involving many more vectors.
Changing the cubic to $Y^3-\zeta^C$ alone gives the same family.
Write $3a=C\bmod N$ using oddness of $3$ and set $Y=\zeta^a Z$.
The map $j\mapsto C-2j$ becomes negative doubling after subtracting
$a$ from all indices.

## An additional opposite anchor

Try reserving both $1,-1$ and imposing the cubic path condition,
with equal occupancies in the two inverse pairs of each block
$\{x,x^{-1},-x,-x^{-1}\}$ of size four. The intention is to control
the opposite anchor as in the [simultaneous construction](simultaneous-pole-lists.md).
At quarter rate the divisor $Y(Y^3-1)(Y+1)$ would allow size 133.
There are too few selections even before checking the remainders.

Pair each node with its inverse, starting with the two children of
the omitted root $-1$. Give each pair an orientation. In taking
children, choose their order so the first entries of the two child
pairs both map to the first parent under negative doubling. The
second entries then both map to the inverse parent. For a tree of
$d$ levels of pairs let $C_d(v,w,t,r)$ count selections of size
$t$ with constant oriented path targets $v,w$ and root occupancy $r$.
At $d=1$ it is the indicator that $v,w$ are bits with $v+w=r=t$.
Conditioning on the two root bits and the shared occupancy $s$
of the two child pairs gives
$$
 C_d(v,w,t,r)=
 \sum_{\substack{a,b\in\{0,1\}\\a+b=r}}\sum_{s=0}^2\sum_{i=0}^{t-r}
 C_{d-1}(v-a,w-b,i,s)\,C_{d-1}(v-a,w-b,t-r-i,s).
$$
For $N=512$ the maximum of $\sum_r C_8(u,u,133,r)$ is
$125085568660620120726918196$ at $u=3$, below $2^{87}$.
This excludes only the stated balance and uniform-path requirements.

The [integer checks](../../../scripts/probes/sponsor_ceilings/cubic_path_limits.py)
also enumerate all $32,768$ selections of the four-level binary tree
and all $16,384$ eligible subsets before the balance and path tests at
$N=16$.
