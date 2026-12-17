# Counting changes of hits under rotation

## The insight

The [512-label argument](list-octet-moments.md) uses missing sites
inside almost complete fibres to cancel denominators. That may seem
to require a choice of fibres for every message. What the division
actually measures is much simpler. If $D$ is the polynomial whose
roots give the hits, how many factors survive in the ratio
$D(\sigma X)/D(X)$?

Every hit followed by a hit cancels. A single contiguous run on a
cycle can have millions of hits and cost just one surviving endpoint.
More generally two messages can have many changes at the same places.
In comparing their ratios even those changes can cancel. Counting
the changes gives a theorem without a fibre selector. The rotation
can even vary from message to message.

## 1. Statement

Set $r=2^{21}$, $n=512r=2^{30}$, $k=64r$, $t=68r$.
Take any eligible prize prime $p$ with $n\mid p-1$, and normalize
the smooth coset to $G=\mu_n$. Consider one interleaved received
word at any positive width. Assume that one fixed scalar projection
$w$ satisfies
$$
           C(x)w(x)=A(x)
$$
off at most $e$ physical sites, where $A$ is monic of degree $t+c$,
$\deg C\le c$ and $c+e<r$. Neither the other coordinates nor the
values at the exceptions are prescribed.

For each message with at least $t$ joint hits, we may mark any $t$
of them, forming a set $H$. Count that message if some rotation
$\sigma\in G$ of order **at least $r$** satisfies
$$
         |H\setminus\sigma^{-1}H|\le 2r-c-e.                \tag{1}
$$
Here $\sigma^{-1}H=\{x:\sigma x\in H\}$. Thus the number on the
left is the number of runs of hits on the partially occupied cycles.
Complete and empty cycles cost zero.

**Theorem.** Fewer than $0.058B$ distinct messages can pass (1),
where $B=\lfloor p/2^{128}\rfloor$. Both the marking and the
rotation are existential for each message. We may simultaneously
replace (1) by
$$
        \|\partial_\sigma H-u_\sigma\|_1\le4r-2c-2e,
  \qquad \partial_\sigma H(x)=1_H(\sigma x)-1_H(x),          \tag{2}
$$
with an arbitrary fixed reference vector per inverse pair of
rotations. In (2) choose one representative of each pair, using
only these representatives. Taking all reference vectors zero
gives (1), since inverse rotations have the same loss and the
norm is twice that loss.

The theorem still assumes a rational description of one coordinate.
A list above budget for such a word must have more than $0.942B$
messages which, **for every choice of marks**, lose more than
$2r-c-e$ under every rotation of order at least $r$. At most
$r/2$ of the $512r$ rotations have smaller order.

## 2. An identity from the common roots

Let $V$ vanish simply at all the exceptional sites and nowhere
else, and take it monic. Write $d=c+\deg V\le c+e$. For the fixed scalar projection $f$
of a message put $D_f=V(A-Cf)$. Each $D_f$ is monic of degree $68r+d$ and
vanishes on **all** its marked sites, including exceptions. For
any two messages the difference has degree below $64r+d$.

Fix a rotation and put $D_f^\sigma(X)=D_f(\sigma X)$. Consider
$$
                P=D_f^\sigma D_g-D_g^\sigma D_f .
$$
Subtracting the two rows shows $\deg P<132r+2d$ when $P$ is
nonzero. In (1) the pair $D_f,D_f^\sigma$ has at least
$66r+c+e$ distinct common roots. So does $D_g,D_g^\sigma$.
Both terms of $P$ are divisible by the **product** of the two
vanishers. A shared site contributes twice, since it occurs in
both factors of each term. The degree forces $P=0$.

The more general criterion (2) follows directly by counting
multiplicity. At $x$, write $a,b$ for the hit indicators of
$f,g$ there and $u,v$ for the indicators at $\sigma x$.
The order of vanishing of $P$ at $x$ is at least
$$
        \min(u+b,a+v)
            =\frac{a+b+u+v-|(u-a)-(v-b)|}{2}.
$$
Summing gives at least $136r-\frac12\|\partial_\sigma H_f-
\partial_\sigma H_g\|_1$. Thus the same argument works for any
family of pairwise boundary distance at most $8r-4c-4e$.
No regularity of the individual boundary vectors is needed.

## 3. The orbit size determines how many powers we keep

Write $m=\operatorname{ord}(\sigma)$. The ratio $D_f/D_g$
is now invariant on the orbits of $\mu_m$. Each $D_f$ has at
most $d<r\le m$ roots counting multiplicity beyond its marked
sites. Thus complete nonzero orbits of roots must be grid orbits,
none can occur twice, and the order at zero is below $m$. Extract
these orbits as
$$
           D_f=Q_f(X)L_{T_f}(X^m),\qquad
           T_f\subseteq\mu_{n/m},\quad L_T(Y)=\prod_{y\in T}(Y-y).
$$
The quotient $Q_f/Q_g$ is still invariant. After cancellation
any nonzero finite zero or pole would give a full orbit in a
remaining factor, and the order at zero is a multiple of $m$.
Thus the monic factors $Q_f$ are all equal, say to $Q$.

The common size $l=|T_f|$ is at most $\lfloor(68r+d)/m\rfloor$.
If two locators differ and their difference has degree $i$, then
$$
            68r+d-lm+im<64r+d,\qquad (l-i)m>4r .
$$
Consequently all locators agree in the first $\lfloor4r/m\rfloor$
coefficients below the monic term, taking nonexistent coefficients
to be zero. Newton's identities give the same number of common
power sums. Equal locators give equal $D_f$. The union of the
two marked sets then has size at most $68r+d$, so the messages
coincide on at least $68r-d>64r$ joint sites and are identical.
This argument permits a noninjective scalar projection.

### Order $r$

There are at most 68 labels with four fixed power sums.
The [octet bound](list-octet-moments.md#the-two-fold-ambiguity-is-confined-to-one-end-of-the-count)
gives $M'=16794788232242491803203531620447$ possibilities per
rotation. There are $2^{19}$ inverse pairs of generators of
$\mu_r$.

### Order $2r$

Here there are at most 34 labels on $\mu_{256}$ and the first
two power sums are fixed. Remove all $j$ complete cosets of
$\mu_4$ in the selected set. Split the remaining labels between
the two cosets of $\mu_{128}$ and specify a smaller side. It has
size at most $17-2j$.

This side determines the other. On scaling the unknown side
to $\mu_{128}$, its signed vector on the 64 antipodal pairs is
determined by its first sum. Two such vectors would have squared
distance at most $4\cdot34=136$, while
[cyclotomic separation](list-octet-moments.md#1-a-congruence-buys-separation)
requires more than 244. The singletons are known. The second sum
now gives the first sum of the squared labels of the complete
pairs after dividing by two. There are at most 17 of these on
$\mu_{64}$. The same argument determines their signed vector.
No complete pair remains at this stage, since it would have
come from a removed four-element coset.

Choosing the removed cosets and the smaller side therefore costs
at most
$$
          2\sum_{j=0}^8\binom{64}j
                  \sum_{i=0}^{17-2j}\binom{128}i
              =4603035740954477637282<2^{72}.
$$

### Larger orders

For $m\ge4r$ there are at most 17 selected labels on at most
128 positions, giving at most $\sum_{i=0}^{17}\binom{128}i<2^{70}$
possibilities. This uses no congruence. There are fewer than
$2^{29}$ inverse pairs in the last two cases together. In total
the count is bounded by
$$
       2^{19}M'+2^{29}2^{72}
          <0.058\cdot154095187621958656428822154526901524485
          \le 0.058 B.
$$

### A single equivalence relation for all rotations and all markings

There is a stronger necessary condition on a hypothetical list above
budget. Keep the centre hypothesis in §1 but **impose no boundary
test**. Partition the entire list by
$$
              f\sim g\quad\Longleftrightarrow\quad
              D_f/D_g\text{ is invariant under }\mu_r .
$$
All residuals are nonzero, and quotient multiplication makes this
an equivalence relation. Each class has size at most $M'$ by the
order-$r$ factor extraction and count. These needed only invariance
and the existence of $68r$ hits. The partition does not involve
the choice of marked sites.

Take one representative from each class. For **every** pair of
distinct representatives, **every** choice of $68r$ marked hits
per member and **every** rotation of order at least $r$,
$$
       \|\partial_\sigma H_f-\partial_\sigma H_g\|_1
                         >8r-4c-4e .
$$
Indeed failure for even one rotation and one pair of markings
forces invariance under that rotation by §2. Its cyclic subgroup
contains $\mu_r$ since the group order is a power of two.
The representatives would belong to the same class.

Thus a list above budget has at least **9175179** representatives
satisfying all these separations simultaneously. This is a packing
condition on the possible hit patterns. The loss test for individual
members and the packing condition for pairs are different statements.

## 4. What two different messages force

In the order-$r$ case distinct locators of equal degree must
differ in at least five labels on each side. Indeed cancel their
common factors. If the remaining sets have size at most four,
Newton's identities from the four shared sums make them equal.

On the fibres indexed by $T_f\setminus T_g$, each site missing
from $H_f$ costs one root of $D_f$ beyond its marked roots.
Every site in $H_g$ there is a root of $Q$ and hence has an
additional multiplicity in $D_f$. If both charges occur at one
site, the two factors supply both. Thus
$$
       \sum_{y\in T_f\setminus T_g}
       \big(|O_y\setminus H_f|+|O_y\cap H_g|\big)\le d,
               \qquad O_y=\{x:x^r=y\}.
$$
In particular, if every fibre of a member lacks more than
$(c+e)/5$ marked hits, the entire class in (2) for this rotation
contains only that member. This is one reason large lists with
dispersed hits can have very few aligned changes.

## 5. A list with no complete hit fibre

Use one generator of $\mu_r$. Reserve one octet $R$ of labels
in $\mu_{512}$. On each of its eight fibres choose an interval of
$r/2+8$ consecutive sites under the generator. Let $Q$ be the
monic vanisher of their union, of degree $4r+64$.
With $Y=X^r$ take $A=QY^{64}$ and $C=1$. For every union $T$
of eight of the other 63 octets take
$$
                  f_T=Q(Y^{64}-L_T(Y)).
$$
Since $L_T$ is a polynomial in $Y^8$, leading cancellation
leaves $\deg f_T\le60r+64<64r$.

Set $w=A$ except at one site in each of the 504 unreserved
fibres. Give each changed site a value different from $A$ and
all these messages there. This is possible since the field has
more elements than the $\binom{63}8+1$ forbidden choices. Then
$c=64$, $e=504$. Every message has exactly
$4r+64+64(r-1)=68r$ hits and loss 72. Every fibre is incomplete.
Even its best 68 fibres contain only
$64(r-1)+4(r/2+8)=66r-32$ hits. The total omissions there exceed
$2r$, so even the relaxed selector condition in the octet argument
cannot explain this example. The present theorem covers all
3872894697 messages.

### Why compare with a common reference?

There is also a word of degree exactly $68r$ with
**3381098545 messages all failing (1) for every nonidentity rotation**
that nevertheless satisfy (2) with *zero* error at a generator
of $\mu_r$. This example isolates the information gained from
comparing two boundaries directly.

Take the reserved group $R=\mu_{16r}$, corresponding to 16 labels,
and choose a set $P\subseteq R$ of size $4r$ such that
* every fibre in $R$ contains at most $r/2$ points of $P$, and
* $|P\setminus\sigma^{-1}P|>2r$ for every $1\ne\sigma\in R$.

Here is an existence proof at the stated length. Independently
include each site of $R$ with probability $1/4$. The binomial
mass at $4r$ is maximal by the ratio of consecutive probabilities,
hence at least $1/(16r+1)$. For a given fibre with $Z$ selected
sites, $\mathbb E 2^Z=(5/4)^r$, so the probability of exceeding
$r/2$ is below $(9/10)^r$.

Each nonidentity rotation in $R$ has even cycles. Alternating
edges decompose the directed edges into two perfect matchings,
also for cycles of length two. Each matching has $8r$ independent
pairs, each with probability $3/8$ of a membership change.
If the loss is at most $2r$, one matching has at most $2r$
changes, since the total number of changes is twice the loss.
For its change count $Z$, Markov's inequality on $2^{-Z}$ gives
a probability at most
$2^{2r}(13/16)^{8r}<(9/10)^r$.
The sum of the failure probabilities is at most
$(16+32r)(9/10)^r<1/(16r+1)$. Thus a set with both properties exists.

Let $Q$ be its monic vanisher. Use $w=QY^{64}$ and messages
$f_T=Q(Y^{64}-L_T(Y))$ with $T$ any eight of the 62 remaining
octets, meaning their union. Again $\deg f_T\le60r$.
Each hit set is precisely $H_T=P\cup\{x:x^r\in T\}$ of size
$68r$, so the choice of marks is forced. There are
$\binom{62}{8}=3381098545$ messages.

For rotations preserving $R$ the first loss bound follows from
the choice of $P$. Otherwise $R$ and $\sigma R$ are disjoint.
On $R$ the set $\sigma H_T$ consists of complete fibres, while
$H_T$ consists of $P$. Thus the symmetric difference there has
size at least $4r$, since in each fibre the empty set is at
least as close to $P$ as the full fibre. The same holds on
$\sigma R$ after interchanging the roles. Hence the loss is at
least $4r$. On the other hand every generator of $\mu_r$ fixes
each complete fibre as a set. Thus $\partial_\sigma H_T$ equals
$\partial_\sigma P$ for the entire list. The reference in (2)
can itself be the boundary of any one of the messages.

## 6. Why a pole can move the difficulty to the very last site

There is a useful extension for orders $m\ge2r$. It includes
denominators too large for the hypothesis in §1. Write
$$
       X^b C(X)w(X)=A(X)
$$
on the grid except for at most $e$ sites, with
$0\le b\le4r$, $\deg C\le c$, $A$ monic of degree $68r+c$,
and $A(0)\ne0$ if $b>0$. Keep $c+e<r$ and the **same** loss
condition (1) or reference test (2). Then the total population
over these orders is **less than $B/400000$**.

Use $D_f=V(A-X^b C f)$ as before. The difference has degree
below $64r+d+b$. The determinant now has degree below
$132r+2d+b$, but also has a factor $X^b$ since both the original
difference and its rotation do. The grid avoids zero, so the
same count of zeros on it forces the determinant to vanish.
The common factor and injectivity arguments of §3 continue
to apply.

For $m\ge4r$ we already counted all possibilities without any
prescribed power sums. At $m=2r$ the locators have at most 34
roots on $\mu_{256}$. If $b\le2r$, the leading degree comparison
gives a common first power sum. If $b>2r$, then $D_f(0)\ne0$
and $X^b$ divides the difference. The common factor is a unit
at zero, so the constant and linear coefficients of the locators
in $Y=X^{2r}$ are equal across messages. Thus the first sum of
the **inverse** roots is prescribed, by the logarithmic derivative
at zero. Inversion permutes the same grid.

One prescribed first sum suffices here. Remove $j$ complete
antipodal pairs. Of the remaining two halves on cosets of
$\mu_{128}$ specify one with at most $17-j$ members.
The other is determined by its first sum. Its signed vector
is unique by the same separation as in §3 and there are no
complete pairs left. By Vandermonde's convolution this costs
at most
$$
    2\sum_{j=0}^{17}\binom{128}j\sum_{i=0}^{17-j}\binom{128}i
        =2\sum_{i=0}^{17}\binom{256}i<2^{88}.
$$
There are $2^{20}$ inverse pairs of rotations of order $2r$.
Thus $2^{20}2^{88}+2^{29}2^{70}<B/400000$ proves the extension.

Why does this observation not settle the
[reserved-fibre construction](list-uniform-anchor.md)? Write $Y=X^{2r}$.
For that construction the pole is $Y$ and the numerator can have
degree $68r-1$, with a common vanishing factor of degree $2r-1$.
Ordinary messages miss the target by one site. Their differences
after multiplying by the denominator have degree below $66r$.
The drop from $68r-1$ is now insufficient to fix the next
coefficient at infinity on the $2r$ scale. At zero we have
divisibility by $X^{2r}$, which fixes just the constant.
This is precisely the setting where a common product permits
too many choices of 33 roots. Either an extra degree of vanishing
at zero or one more top degree with the stated common leading
data restores a power sum. An arbitrary word can instead change
at an extra site, which does not supply either coefficient.

## 7. Scope

The counts apply only to messages admitting one of the stated
boundary tests with a common rational description of a scalar
coordinate. They leave open both words with no such description
and hit patterns with large changes under every eligible rotation.
They give no unconditional first-failure integer.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListRotationBoundary.lean)
checks the polynomial determinant argument in §2 for the common
root sets, the loss inequality, and the pointwise multiplicity
identity. The full proof, including the passage to all orbit
sizes and the extension with a pole, is written.
The [replay](../../../scripts/probes/probe_list_rotation_boundary.py)
checks the integer bounds, compares the multiplicity identity
over 53571 pairs of masks, and evaluates 64 example locators on
all 512 labels. It counts the physical sites in the first example
by interval sizes and checks the probability cuts in the second.
