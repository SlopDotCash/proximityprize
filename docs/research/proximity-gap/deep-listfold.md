# ListFold with exact support and large intermediate lists

A single folded candidate has to pass **all** the opening checks.
With that reading, the three original ListFold checks already give
an interactive oracle test at the four earlier BLS list radii. A
modified test with two or three affine responses and **two running
claims** reaches larger radii. Both calculations include every
binary fold and the final chained queries.

Here the field has the BLS scalar prime $q$, the Reed–Solomon grid
is the subgroup of size $N=2^{30}$, and the base message has 32
coefficients. There is one oracle per fold. Errors are closed top
radii. The entries give sufficient numbers of independent top indices
for total soundness error at most $2^{-128}$ against a word **outside
the constrained radius**.

| Rate | [Pinned errors](pinned-list-floors.md) | Original checks, queries | [Larger errors](deep-weighted-stages.md) | Projected checks, queries |
|---|---:|---:|---:|---:|
| $1/2$ | 347,262,783 | 229 | 363,809,575 | 215 |
| $1/4$ | 594,075,856 | 111 | 617,298,668 | 104 |
| $1/8$ | 756,446,318 | 74 | 779,951,703 | 69 |
| $1/16$ | 862,745,373 | 55 | 883,356,610 | 52 |

These are written proofs for an interactive proof of proximity
with complete, fixed oracles and fresh verifier randomness. The
first experiment uses [ListFold, Algorithm 4.1, pp. 18–19](https://arxiv.org/pdf/2612.20259#page=18)
with a new analysis for these RS codes. The second changes the
messages and verifier. Neither calculation proves a claim about
Fiat–Shamir, commitments, extraction or a single polynomial valid
for different openings. Neither changes an ordinary prize threshold.

For shorter challenges at these same projected radii and query counts,
see the [power-sum test](deep-power-sums.md). It changes both the
measurements and the batching method.

## Three distinct quantifiers

In [ListFold, Definitions 8–9, p. 12](https://arxiv.org/pdf/2612.20259#page=12)
the two input words $u,v$ are fixed. Given three independent random
points in $\mathbb F_q^a$, the prover may adapt its **entire tuple**
of affine responses to those points. Only then is $z$ sampled. For
the resulting transcript, **every** close codeword of $u+zv$ whose
one message evaluates to all three requested values must lift. Each
lift has to reproduce that candidate, its full hit set and the
complete affine responses. The lifts may vary between candidates.
The ordinary unfiltered question allows candidates failing any of
the checks.

Here are two finite separations. Both are inside the strict Johnson
radius, with dimension two, so that a message polynomial $a+bX$
also has the one-variable multilinear interpretation.

* **Separate nonempty filters need not intersect.** Over $\mathbb F_7$
  use the grid $0,\ldots,4$, word $(0,0,0,3,4)$, $v=0$ and three
  required hits. Exactly $0,X$ qualify. Every sample $x_i$ admits
  a constant response chosen from $0,x_i$. If at least two points
  are nonzero, choose a zero response at one and a nonzero response
  at the other. All three filters separately admit candidates for
  every $z$, with no common candidate. This can be done on exactly
  $324/343$ of the sampled triples.
* **Unfiltered bad labels can outnumber the number surviving
  any one shared response tuple by an unbounded factor.** For $m\ge5$
  distinct field labels take $n=\binom m2$ coordinates indexed by
  pairs $\{i,j\}$ and put
  $u_{ij}=-ij,\ v_{ij}=i+j$. Require $A=m-1$ hits, so $A^2>n$.
  Use an injective grid $x$ whose restriction to any four sites
  lies outside the span of $1,u,v$ there. Such a grid exists for
  every sufficiently large prime field. Indeed choose sites in order.
  Exclude earlier grid values and, for each independent subset of
  at most three earlier rows $(1,u,v)$ spanning the current row,
  exclude the value predicted by that linear relation. Fewer than
  $n+\sum_{i=1}^3\binom ni$ exclusions suffice per step.
  In any four rows the first dependent one witnesses the obstruction.

  No nonconstant codeword can have four hits, by the grid choice.
  For a constant $c$ the hit equation is
  $(z-i)(z-j)=z^2-c$. If the right side is nonzero, its edges form
  a matching of size at most $m/2<A$. Otherwise the only successes
  occur at the $m$ labels $z=i$ with the unique candidate $z^2$,
  hitting the whole star at $i$. No lift agrees on this star. Indeed
  $v$ varies on it and a nonconstant affine fit of $v$ would put
  $x$ in the forbidden span. The constant candidate $z^2$ is
  independent of the sampled points. Each response line can meet
  this parabola at most twice and repeating a secant attains two,
  for **every** sample tuple. Thus the bad probabilities are
  $m/q$ and $2/q$ respectively. In fact $m=2n/A$ saturates
  incidence counting for constant candidates with no three collinear
  labels and values. The probe takes $m=5,q=131$.

The second example concerns even the best shared responses. It
does not refute a numerical ordinary MCA bound. The absolute bad
probability is small.

### Why the original points do not give the higher moment for free

A $j$-space of multilinear polynomials may be divisible by $X_1$.
For $j\le2^{a-1}$ take $X_1$ times any $j$ distinct monomials in
the other variables, including 1. A uniform point annihilates this
whole space with probability exactly $1/q$. Three independent
points give $q^{-3}$ regardless of $j$. More generally a common
product of $a-\lceil\log_2 j\rceil$ variables attains
$[1-(1-1/q)^{a-\lceil\log_2 j\rceil}]^3$. This obstructs a uniform
$q^{-3j}$ kernel estimate, including on the large RS layers.
It does not rule out exploiting special structure in realized tuples.

## Exact lifting through the chain

Order the grid recursively by pairs $x,-x$ above $x^2$. For an
upper message polynomial $F(X^2)+XG(X^2)$ the two branch values
are $F(x^2)\pm xG(x^2)$. Folding at $z$ gives the lower encoding
of $F+zG$. For the multilinear message representation take the
last variable to be this split bit, recursively. This is a
permutation of the univariate coefficients. For an arbitrary upper
word the same interpolation gives coefficient words $u,v$ fixed
before the checks.

Let $e$ be the top error count and use the **same** relative
radius $r=e/N$ at every layer. Following
[ListFold, Appendix C.2, pp. 41–44](https://arxiv.org/pdf/2612.20259#page=41),
lift coordinates to the top index set by reduction modulo each
layer length. Keep a set $U$ of top indices spoiled by previously
disagreeing oracle transitions. Start with $U=\varnothing$.
Distance counts every index in $U$ and every other mismatch,
divided by $N$. An intermediate candidate is a codeword satisfying
the current running claims within that distance.

Fix the upper word and $U$ before sampling. First consider the
actual fold $u+zv$, before the next oracle. Its spoiled list is
contained in its ordinary list. Whenever exact full-hit lifting
works for a folded candidate, use the upper encoding of the
two coefficient messages. At **every** unspoiled top index where
the fold agrees, both coefficient words agree, hence so does the
original branch. The upper spoiled distance is therefore no
larger. This observation avoids the $\tau/(\tau-1)$ inflation of
[Lemma 10](https://arxiv.org/pdf/2612.20259#page=43) by using a
full-hit guarantee instead. No assumption that $U$ is a union of
fibers is needed.

The next oracle adds to $U$ every index where it differs from
the actual fold. A candidate close to the new oracle with this
larger spoil set was also close to the actual fold with the old
set. Thus supplying the oracle cannot change absence of a candidate
into presence of one. Finally the entire base word must be a codeword
satisfying the running claims. If there is still no close candidate,
more than $e$ top indices must be spoiled. The consistency queries
in Algorithm 4.1 pass with probability at most $(1-r)^t$ for $t$
independent uniform top indices, drawn after the transcript.
We add this to the sum of the probabilities of changing absence
to presence at each fold. All those bounds are conditional on
arbitrary prior transcripts with no candidate.

## The original three points

At an elementary transition write $n,k$ for the **lower** length
and dimension, $a=\log_2 k$, and $L_u,L$ for ordinary upper and
lower list caps at radius $r$. Put $\rho=1-(1-1/q)^a$.
The transition probability, counting the point samples and the
subsequent fold and batching together, is at most
$$
  \binom{L_u}2 \rho^3 + L\rho + \frac{n+L+2}{q}.                 \tag{1}
$$

For clarity, the full-hit bound $L\rho+n/q$ uses the proof of
[ListFold, Lemmas 3–7, pp. 13–16](https://arxiv.org/pdf/2612.20259#page=13).
The only list input in the triple count is the cap on the fixed
unconstrained code at each scalar. Here Taylor interpolation
supplies that input beyond Johnson. Select one bad candidate per
bad scalar. No affine graph can carry more than $n$ selections
since at all but $n$ labels its hit set is the common agreement
set of its coefficients. Two labels force the response identities.
If $B$ labels are bad, there are at least $(B-n)_+^3$ ordered
non-affine triples. The nonzero multilinear interpolation defect
of each fixed triple vanishes at all points with probability at
most $\rho^3$. Thus $\mathbb E[(B-n)_+^3]\le(qL\rho)^3$, giving
the joint bound even with replies chosen after the points.

For each pair of distinct upper candidates at least one split
difference is nonzero, giving the first term of (1). Outside that
collision event, at most one upper candidate matches the full
response lines. It is determined before $z$ is sampled. As in
[Appendix C.2, pp. 47–48](https://arxiv.org/pdf/2612.20259#page=47),
any lower candidate violating an opening equation passes the
aggregate constraint with probability $1/q$ over the three fresh
batching coefficients. Take the union over the fixed list of the
actual fold at $z$. For candidates matching every opening, exact
lifting reduces the remaining check to equality of the submitted
sumcheck polynomial and that unique upper candidate's true one
at $z$. These degree-at-most-two polynomials differ since the
upper candidate violates the previous claim but the submitted
polynomial passes the check at 0 and 1. This costs at most $2/q$.
The event bounds use unions, without conditioning the distribution
of $z$ on successful lifting.

Combining both random steps permits the expectation bound here.
Equation (1) is a bound on the interactive transition as a whole,
without a claim at every intermediate point-sampling prefix.

## Projected replies, with two running claims

Change the original test at each fold as follows. For $b=2$ or $3$
choose a degree $s$ from the replay schedule. Let $K=\mathbb F_q[T]/(T^s-c)$.
Use $c=7$ for $s=6,12,24$ and $c=5$ otherwise in this menu.
The probe checks $s\mid q-1$ and that $c^{(q-1)/s}$ has order
$s$. Frobenius permutes all the roots in a single orbit.

1. Sample $w\in K$ and the normalized linear form
   $\ell(y)=y_0+\sum_{i=1}^{s-1}\lambda_i y_i$ independently and
   uniformly, using $2s-1$ field draws. For a lower multilinear
   message $\hat f$ in $a$ variables, set
   $x=(w,w^2,w^4,\ldots,w^{2^{a-1}})$ and
   $\Phi_i(f)=\ell(T^i\hat f(x))$ for $0\le i<b$.
   The prover sends $b$ affine functions $B_i$ giving these
   measurements of the two halves as intercept and slope.
2. Carry two multilinear weights $W_0,W_1$ and targets
   $\sigma_0,\sigma_1$. Each claim on a message $g$ is
   $\sum_{u\in\{0,1\}^{\dim_{\rm var} g}} W_d(u)\hat g(u)=\sigma_d$.
   Start with the usual equality weight and evaluation target
   in the first claim, zero weight and target in the second.
   Along with the responses require two polynomials $h_d$
   of degree at most two satisfying $h_d(0)+h_d(1)=\sigma_d$.
   Their honest values at $Z$ are
   $\sum_{u\in\{0,1\}^a} W_d(u,Z)\hat g(u,Z)$.
3. Sample fresh independent $z,\gamma_0,\ldots,\gamma_b\in\mathbb F_q$.
   In each claim $d=0,1$ use the following new weight and target.
   $$
   W'_d(X)=W_d(X,z)+\sum_{i=0}^{b-1}\gamma_{i+d} K_i(X),\qquad
   \sigma'_d=h_d(z)+\sum_{i=0}^{b-1}\gamma_{i+d}B_i(z).
   $$
   Here $K_i(X)$ applies $\ell(T^i\cdot)$ coefficientwise to
   $\prod_j((1-X_j)(1-x_j)+X_j x_j)$. Its inner product against
   the Boolean table of $\hat f$ is $\Phi_i(f)$ by multilinear
   interpolation. It remains multilinear over the base field.
   At any base-field argument it can be evaluated directly using
   the extension product and one projection.

Use the same oracles, degree checks and chained queries, testing both
claims at the base. Honest encodings of messages satisfying the
initial claim pass these checks by linearity. If a lower candidate
violates any of the $b$ opening equations, its error vector $e'$
is nonzero. The two linear parts in $\gamma$ are $(e',0)$ and
$(0,e')$. Their first nonzero entries have different indices.
The two aggregate equations therefore pass with probability
$q^{-2}$. This costs at most $L/q^2$, even when $L>q$.
Keeping only one aggregate would leave the $L/q$ estimate vacuous
on some layers.

### Two different uses of the higher moments

The coefficient order of $\hat f$ puts the first variable in the
low bit. Its specialization at $x$ is a univariate polynomial
of degree below $k$ in $w$, with the coefficients permuted from
the RS basis. Hence the [normalized form bound](deep-flat-moments.md#one-explicit-family-of-maps)
applies to any fixed independent family of $j$ messages for $bj\le s$.
The probability of killing the whole space is at most
$$
 p_j=q^{-bj}+(k-1)q^{-s}.
$$
This also holds for $b=3$ since $1,T,T^2$ are independent.
Let $A=\lceil(1-r)n\rceil$, $A_u=\lceil(1-r)2n\rceil$,
$\eta=2^{-138}$ and set
$$
 D_j=n\left(\frac{n-k+1}{A-k+1}\right)^{j-1},
 \qquad C=\left(\frac{2n-2k+1}{A_u-2k+1}\right)^2 .
$$

* **Bad labels of the fold.** Outside seed probability $\eta$,
  simultaneously for all response tuples, exact lifting fails
  on at most a fraction $D_j/q+L(p_j/\eta)^{1/(j+2)}$ of labels.
  This is the [scalar flat moment](deep-flat-moments.md#the-moment),
  with no interleaving or random projection loss. Apply it to
  the ordinary full-hit sets and then use exact spoiled lifting.
* **Upper candidates sharing the response lines.** Let $M$ be the
  largest number of upper candidates with the same tuple of complete
  response lines. In any affine plane in the upper message space
  there are at most $C$ upper candidates. Indeed in any positive
  dimension a nonzero direction vanishes on at most $2k-1$
  sites. Counting hits on the nonconstant equations and inducting
  from a single point gives a factor $(2n-2k+1)/(A_u-2k+1)$ per
  dimension.

  Select three distinct ordered candidates from a largest bucket.
  Subtract the first message from the other two, splitting each
  difference into its two lower halves. There are at least
  $(M-C)_+^3$ triples with the four halves spanning dimension at
  least two. After the first two choices the span already has
  dimension at least one. If it is exactly a line $V$, the excluded
  third choices lie in the translate of $V\times V$ by the first
  message, an affine plane. For each qualifying fixed triple the map
  must kill at least a fixed two-space. Counting in the ordinary upper
  list before sampling gives
  $$
  \mathbb E[(M-C)_+^3]\le L_u^3 p_2 .
  $$
  The replay checks $L_u^3p_2\le2^{210}\eta$. Thus outside seed
  probability $\eta$ there are at most $C+2^{70}$ possible upper
  witnesses for **every** tuple of replies. The test no longer
  requires that the tuple determine a unique witness.

Each upper witness in that bucket violates at least one previous
claim if it is within the spoiled radius. Fix one violated claim
per such witness before $z$. The two-root argument for that claim
costs at most $2/q$ per witness. Altogether the transition costs
at most
$$
  2\eta+\frac{D_j}{q}+L(p_j/\eta)^{1/(j+2)}
       +\frac{L}{q^2}+\frac{2(C+2^{70})}{q}.                     \tag{2}
$$
For this calculation the two exceptional seed sets also give a
bound for every response on all remaining seeds.

## Reproduction and scope

The [probe](../../../scripts/probes/probe_deep_listfold.py) rechecks
each layer down to dimension 32. At length $N/h$ require
$N/h-\lfloor e/h\rfloor$ hits. The original checks use the
[pinned third-order interpolation supports](pinned-list-floors.md)
and [weighted recursive charge](weighted-list-profiles.md#where-the-gain-comes-from)
with intercept one and the best admissible slope from 1 to 7.
The projected checks use the four highest-order
[weighted stage profiles](deep-weighted-stages.md#larger-radii-from-weighted-stages)
and the smaller of the admissible stage price and the
[direct bound](deep-flat-moments.md#larger-radii-and-the-source-of-their-list-caps).
The direct bound covers short layers where the weighted guards
can fail. Each profile is tested for positive source width,
strict surplus at the scaled hit count and its own degree and
characteristic conditions.

For $b=2$ the extension degrees tested are
$8,12,16,22,24,32,44,64$ and for $b=3$ they are $6,12$.
For each $s,j$ with $1\le j\le s/b$ the probe rounds the moment
term up to a power of two by integer comparison. Select the first
$s$ giving fold error at most $2^{-(133+b)}$ before batching,
bucket and exceptional seed charges, using the best tested $j$.
The per-layer schedule is fixed before the transcript. The sum of
(1) over all layers is below $2^{-129}$, or below $2^{-132}$ for
(2) with either choice of $b$ at the larger radii. In the projected
columns even the isolated query term $(1-r)^{t-1}$ exceeds
$2^{-128}$ at one fewer query. The protocols themselves may admit
stronger bounds.

| Rate | Folds | Original point draws | Two-response draws | Three-response draws |
|---|---:|---:|---:|---:|
| $1/2$ | 24 | 1,188 | 992 | 480 |
| $1/4$ | 23 | 1,104 | 1,001 | 469 |
| $1/8$ | 22 | 1,023 | 1,062 | 458 |
| $1/16$ | 21 | 945 | 1,047 | 435 |

These totals count independent base-field draws **before responses**
over the whole chain. Add four draws per original fold or $b+2$
per projected fold, plus the query indices. Field sampling may need
rejection. The projected test uses two quadratic sumcheck messages
per fold, one more than the original. The table does not measure
extension arithmetic, transcript bytes, total authentication
queries or performance.

~~~sh
python3 -B scripts/probes/probe_deep_listfold.py --recount --schedule
~~~

The optional recount rebuilds the underlying Taylor sums once for
each profile. The probe also enumerates both finite obstructions,
checks binary folding and projected multilinear weights on short
messages and tests the two batching equations over a small field.
It is a verifier for these bounds and identities. It does not run
a billion-site prover or formalize the protocol in Lean.
