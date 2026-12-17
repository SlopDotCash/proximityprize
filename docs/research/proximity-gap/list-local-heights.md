# What can a coordinate split see?

## Reading the December release against the list problem

The [12 December release](https://github.com/openai/math/blob/main/history.md#december-12-2026)
suggests two quite different tests. Both concern a common object
seen in many different ways. One fails to distinguish even the two
examples below. The other gives a finite lifting result that works
at every eligible prime.

* The appendix on abelian codes in
  [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)
  expresses a geometric functional as an integral of logarithms
  of ranks across cuts. How much of the list can these ranks see?
* In the [abc manuscript](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf),
  §6 keeps a common decoder when the faulty positions vary.
  Proposition 9.3 allows a choice of presentation at each place.
  In §§10 and 12 one shared index is copied and individual positions
  are tested against the rest. In our setting the object to preserve
  is an equality of two products, with a very large prime divisor on
  the difference. We may estimate it differently at 2, at the large
  prime and at each complex embedding. At a complex embedding we can
  even choose a matching between factors after seeing the products.
* The knowledge rules in
  [the extended RH manuscript](https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf)
  distinguish combining two inputs from having two ways of recovering
  the same output. Here the difference matters for consistency of
  predictions along different paths.

There is a quantifier trap. The abc manuscript's finite obstruction
(Theorem 2.1) still uses arbitrarily large auxiliary primes for a
fixed system. Proposition 9.4 takes a limit over primes. The
[companion Vojta paper](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf)
uses simulation at many primes. A word on our grid need only exist
modulo **one** specified prime. The integer radical estimate in
Theorem A by itself gives no transfer of that word. The arguments
below do not assume any theorem of the release. They test some of
its ideas at the actual field sizes.

### A second look after the 14 December additions

The [release history](https://github.com/openai/math/blob/main/history.md#december-14-2026)
lists four further manuscripts. I checked their stated comparisons
against this problem. The most useful connection to the abc paper
is its §8 separation between one common input and a correction that
depends on the label. On our grid, the same selected 33-set can
drive two scalar interpolations. In the
[auxiliary coordinate proof](list-auxiliary-product.md) the
second interpolation is chosen to force the identity of the first
on any large region of agreement. In the
[two-defect proof](list-two-defects.md) we can even charge a change
specific to a single label by recovering its locator value.

The new manuscripts suggest ways to check the scope of the analogy.

* [Simultaneous adelic comparison](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex)
  compares multiplication before and after reduction by supplying
  auxiliary differences to both descriptions. Its finite-field
  comparison uses fresh independent inputs in a limit system.
  Two selected sets from a single list need not have that law.
* [Gaps in powerful progressions](https://github.com/openai/math/blob/main/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex)
  retains a first-order term of a product because the product
  of both corrections vanishes to order two. Our two exceptional
  values enter the interpolation check linearly and exactly. We
  do not know a second-order lift of arbitrary received symbols.
* [Beal's conjecture and primes of order three](https://github.com/openai/math/blob/main/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex)
  compares two covers using the same six targets.
  [Absolute spectral height inequalities](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex)
  makes the joint distribution of projective targets and their
  weights part of the comparison. On the power grid we can fix
  two targets and test all completions at both of them. The
  resulting slope equation is an identity over the given field.
  These height results do not themselves supply a bound on the
  number of completions for an arbitrary list.

## 1. Two codes with exactly the same cut ranks

Write $B=154095187621958656428822154526901524485$, the minimum
budget, and take any eligible prime $p$ as in the
[Grand list problem](grand-list-experiments.md). In this note
$n$ denotes **254, 255 or 256** sites, and $k=32$. The following
statements hold for a list of distinct scalar polynomials of
degree below 32 agreeing with one received word at 33 or more sites.

* Any $n$ sites in $\mu_{256}$ allow **more than $3\cdot 2^{128}$**
  such polynomials for a suitable word.
* With probability greater than $1-1/200000$, a uniformly random
  ordered tuple of distinct field elements has, for **every** word,
  fewer than $0.691B$, $0.790B$, $0.903B$ such polynomials,
  respectively. The same upper bounds hold simultaneously for
  all positive interleaving widths with common agreements.

These codes have identical ranks across every coordinate cut of the
abelian code tensor. Indeed, with $A$ and $D$ the two sides, write
a matrix with rows and columns indexed by words on each side and a
one exactly where the combined word lies in the code $C$. On the
projected supports the matrix splits into disjoint all-ones blocks.
Two rows sharing a column differ by a codeword supported on $A$,
so have identical neighborhoods. Each block has $|C|/|\pi_D C|$
rows. This gives rank
$$
 \frac{|\pi_A C||\pi_D C|}{|C|}
 =p^{\min(32,|A|)+\min(32,|D|)-32}
$$
over any coefficient field. Only polynomial interpolation was used.
The equality persists after any translation of the code. Thus even
the entire function of cuts used in the Gaussian cut formula misses
the change across the budget. This observation applies to the plain
code tensor. A tensor recording several coupled tests could have
quite different ranks.

For the lower bound group the $\binom n{33}$ subsets by product
and choose a most frequent product $z$. For $L_T(X)=\prod_{a\in T}(X-a)$
the messages
$$
 f_T=X^{32}-z/X-L_T(X)/X
$$
are distinct polynomials of degree at most 31. They agree with the
common word $X^{32}-z/X$ on $T$. The count is at least
$\binom n{33}/256>3\cdot 2^{128}$. There is **no** extra prediction
constraint in this comparison.

Generic Reed–Solomon decoding and its distinction from ordinary MDS
behavior have a substantial literature, including
[Brakensiek, Gopi and Makam](https://arxiv.org/abs/2206.05256).
Here the point is an elementary test at these particular finite
parameters, which also gives equations on the exceptional grid.

## 2. An equation visible after choosing a basis

Take any 32 sites $J$. Interpolate the data there by $f_J$ of
degree below 32. Put $m=n-32$, $N=\binom n{32}$ and
$$
 R_a=\frac{w(a)-f_J(a)}{L_J(a)}\qquad(a\notin J).
$$
For each listed $f$ let $T_f$ be its **full** set of $t_f$ agreements.
For every 31-subset $I$ of $T_f$ choose two distinct sites $a,d$
in $T_f\setminus I$, once for this $(f,I)$. For **each** error
$x$ of $f$ put an edge $ad$ with label $x$ in the graph for
$J=I\cup\{x\}$. Thus even when there are extra agreements we never
need a second pair for the same $(f,I)$.

Since $f-f_J$ vanishes on $I$ and is nonzero at $x$, it is a
nonzero multiple of $L_I$. Hence
$$
 (a-x)R_a=(d-x)R_d\ne0. \tag{1}
$$
Two labels on the same pair would force $R_a=R_d$ and then $a=d$.
Two edges of the same label incident at $a$ give the same message
by interpolation on $I\cup\{a\}$, hence use the same pair. Thus
the graph is simple and the labeling proper.

At $M\ge2$ messages none can have $t_f=n$, since it would agree
with another on at least 33 sites. We have
$$
 \mathbb E_J |E_J|=\frac1N\sum_f(n-t_f)\binom{t_f}{31}
 \ge\frac{528(m-1)M}{N}. \tag{2}
$$
For $t=33$ this is equality termwise. The sequence
$(n-t)\binom t{31}$ is log concave by taking consecutive ratios,
so its minimum on $33\le t\le n-1$ is at an endpoint.

Orient a cycle with successive vertices $a_i$ and edge labels $x_i$.
Cancelling the nonzero residuals in (1) gives
$$
 \prod_i (a_i-x_i)=\prod_i (a_{i+1}-x_i). \tag{3}
$$
For fixed other sites, the equation determines **at most one** value
of any remaining vertex. It has the form
$C(a_i-x_i)=D(a_i-x_{i-1})$ with $C,D\ne0$ and different labels.
This information about the locations of the sites is absent from
all the cut ranks above.

## 3. The typical set calculation

At fixed $J$ count all simple cyclic vertex sequences of lengths
3 through 19 with proper labels from $J$ satisfying (3), regardless
of the received word. Call their count $Z_J$, modulo reversal and
choice of initial vertex. For a random injection of the sites,
reveal all sites except one vertex of a proposed cycle. By (3) the
conditional probability is at most $1/(p-n+1)$. Thus
$$
 \mathbb E_{\rm sites}\mathbb E_J Z_J\le
 \sum_{\ell=3}^{19}\frac{(m)_\ell\,32\cdot31^{\ell-1}}
 {2\ell(p-n+1)} < 1/200000.
$$
Here $(m)_\ell$ is a falling factorial. We allow extra label
sequences when counting by ignoring the final properness check.
By Markov's inequality, except with the stated probability,
$\mathbb E_J Z_J<1$ simultaneously for all possible lists.

Delete an edge of every surviving cycle of length at most 19.
The remaining graph has fewer than $5m/4$ edges. Here is the
irregular Moore argument. If its mean degree were at least $5/2$,
peel vertices of degree at most one, preserving that lower bound.
In the remaining graph of mean degree $d$, take a uniform directed
edge. Starting from its head, make $j$ uniform steps without
backtracking. The directed edge stays uniform. The expected logarithm
of the number of available choices at a step is at least
$\log(d-1)$ by convexity of $x\log(x-1)$ for $x\ge2$ and the
degree-biased distribution of the head. The conditional entropy
of the walk given the starting edge is therefore at least
$j\log(d-1)$. Entropy is bounded by log support size and Jensen
gives mean walk count at least $(d-1)^j$. For both orientations
of one edge, the endpoints of all such walks for $0\le j\le9$
are distinct by girth, giving
$224\ge 2\sum_{j=0}^9(3/2)^j>226$, impossible.

Now (2) yields $M<(5m/4+1)N/(528(m-1))$, as claimed.
If a vector list violates the bound, keep just the first integer
number of messages that violates it. This is at most $B$.
A uniform scalar projection identifies any specified two of them
with probability at most $1/p$ by considering a nonzero coefficient
of their difference. Since $\binom B2<p$, some projection separates
them all and preserves their common-site agreements. Finally at
32 agreements the word $X^{32}$ permits $\binom n{32}$ messages
$X^{32}-L_J$ on any site set. This locates the adjacent transition
on the typical sets. They are **not** the prescribed smooth domains.

## 4. A finite replacement for the limit over primes

Let $\zeta$ be a complex primitive 256th root. Choose **any**
reduction to a primitive root modulo an eligible $p$. Take
$1\le d\le5$, two lists $a_i,b_i$ of nonzero residues modulo 256,
none equal to 128, with repetitions allowed and
$\sum a_i=\sum b_i\bmod256$. Then
$$
 A=\prod_{i=1}^d(1-\zeta^{a_i}),\qquad
 D=\prod_{i=1}^d(1-\zeta^{b_i})
$$
are equal if their reductions are equal.

**Proof.** Suppose $\Delta=A-D\ne0$. Its absolute norm $H$ is
divisible by $p^2$. Indeed conjugation multiplies both products by
the same root of unity, so $\Delta$ vanishes at two distinct
linear factors of $X^{128}+1$ modulo $p$. Equivalently the integral
matrix of multiplication by $\Delta$ drops rank by at least two
modulo $p$, which gives the square divisor by Smith normal form.

Write $v(i)=\gcd(i,256)$. The prime above 2 has uniformizer
$1-\zeta$ of norm 2, and $1-\zeta^i$ has valuation $v(i)$. To see
this, the 128 primitive conjugates of $1-\zeta$ multiply to 2 and
each differs from it by a unit, by the geometric sum and equality
of norms. For $i$ of weight $v$, the product of the conjugates of
$1-\zeta^i$ is $2^v$ by the cyclotomic polynomial for order $256/v$.
Thus
$$
 p^2\le H/2^{\min(\sum v(a_i),\,\sum v(b_i))}. \tag{4}
$$

For each odd $u$ put $X_u(i)=|1-\zeta^{ui}|$. Pair the $a$ and $b$
lists by any permutation. Hölder's inequality gives
$$
 |\sigma_u\Delta|^d\le
 \left(\prod_i X_u(a_i)+\prod_i X_u(b_i)\right)^d
 \le\prod_i\left(X_u(a_i)^d+X_u(b_i)^d\right).
$$
At 2 the sum of the paired minima never exceeds the minimum of
the sums. Thus for a single matching used everywhere,
$$
 p^{2d}\le\prod_i C_d(a_i,b_i),\qquad
 C_d(s,t)=2^{-d\min(v(s),v(t))}
 \prod_{u\ {\rm odd}\bmod256}\left(X_u(s)^d+X_u(t)^d\right).
 \tag{5}
$$
The local Hölder inequality also permits different matchings at
different embeddings. A single well-chosen matching suffices here.

Identify $i$ and $-i$ when looking up $C_d$, using representatives
in $[1,127]$. A pair is exceptional if the two representatives are
different and sum to 128. This condition is invariant under
simultaneous multiplication by an odd unit. Therefore the lookup
only needs $s=1,2,4,8,16,32,64$ and $1\le t\le127$.
Let $p_0$ be the BLS scalar prime. The
[integer replay](../../../scripts/probes/probe_list_local_heights.py)
bounds $C_d$ by less than $p_0^2$ through degree four.
At degree five the upper bounds $U,V$ on ordinary and exceptional
pairs respectively satisfy
$$
 U\le V,\qquad U^3V^2 < p_0^{10}.
$$
In particular two exceptional pairs are harmless. The replay uses
outward square roots for $2\cos(2\pi j/512)$ by repeated doubling,
then rounds chord lengths up in units of $2^{-64}$. It squares the
product over odd $u<128$ to include both members of each conjugate
pair. It checks the displayed inequality before rounding to bit
lengths.

If no matching uses at most two exceptional pairs, there is a
representative $i\ne64$ which occurs on one side with multiplicity
$a$ and whose complement occurs on the other with multiplicity
$b$, where $a+b\ge8$. Indeed a set of left vertices of at least
two types has the entire right side as ordinary neighbors. A
single type has deficiency at most $a+b-5$. Add two dummy universal
neighbors and apply Hall's theorem.

This leaves at most **two** arbitrary entries in the two lists
combined. Exchange sides to make $a\ge b$ and multiply by an odd
unit so $i$ is a power of two. This conjugates the difference, so
its norm stays fixed. The types are now $i,128-i$ with
$i\in\{1,2,4,8,16,32\}$. The replay loops over the four possible
$(a,b)$, the number of negative signs of each type, and at most
one free residue. The sum constraint fixes the last residue.
This enumeration can include redundant cases.

There are 56,102 signed completions in the replay. The triangle
bound before Hölder, with (4), leaves 84 norm computations.
Compute $H$ exactly by replacing $f(X)$ by $f(X)f(-X)$ in the
squared variable and halving the cyclotomic degree each time.
Discard zero and remove every power of two. In 20 cases the odd
part still reaches $p_0^2$. For each, exact integer arithmetic
verifies that it equals $r^2$ with $r<2^{30}p_0$.
If $p\mid r$, the cofactor $q=r/p$ is less than $2^{30}$.
Because $p\equiv1\bmod2^{30}$, **$q$ must equal the ordinary
remainder of $r$ modulo $2^{30}$**. In every case this remainder
fails to divide $r$ with quotient at least $p_0$. This contradicts
(4) and proves the assertion. The last step uses the full splitting
condition of the prize, even though the grid being tested has only
256 sites.

## 5. What actually lifts on the power grid?

Return to the [scalar problem](list-structure.md#5-the-remaining-mathematical-question)
on 254 power labels, with a missing prediction site $b$. Use (1)
and remove edges with $x=-a,-d$ or $-b$. If the list reaches $B$,
the mean number of remaining edges exceeds 397. Indeed each $(f,I)$
loses at most three choices of $x$. At most one message has fewer
than four errors by the agreement bound on distinct polynomials.
On the remaining interval $(n-t-3)\binom t{31}\ge528\cdot218$.
The mean is at least $528\cdot218(B-1)/N$.

In particular there are on average more than nine independent cycles
of length at most ten. Remove one edge from each successive such
cycle. The girth above ten leaves mean degree less than $7/2$,
by the same walk argument from a uniform **vertex**. At mean degree
$d$ the mean number of walks of length $j$ from such a vertex is at
least $d(d-1)^{j-1}$ for $j\ge1$, by counting directed initial
edges. Including the starting vertex gives
$1+(7/2)\sum_{j=0}^{4}(5/2)^j>222$. Thus fewer than 388.5 edges
remain, in fact at most 388. Each deleted cycle had an edge missing
from all later cycles, which proves independence in edge space.

Each cycle through length five lifts by §4. Factor $-x_i$ out of
both sides of (3). The exponent sums agree because each vertex and
each label occurs once on each side. This also works on closed walks
with repeated sites. On a nontrivial ball of radius two, lift the
ratios $R_a/R_{\rm centre}$ by following a breadth-first tree from
its center. Every other edge closes a walk of length at most five,
so all ratios satisfy (1) simultaneously over the cyclotomic field.

The prediction $c_e=f(b)$ on an edge differs from $c_J=f_J(b)$ by
$$
 c_e-c_J=L_J(b)R_a\frac{a-x}{b-x}.
$$
Normalize by $L_J(b)R_{\rm centre}$. If two edges have endpoints
at tree distance at most three from each other, equality of their
predictions closes a walk with two additional steps via $b$.
The same lifting proof applies because the edges labeled $-b$
were dropped. In particular this covers all comparisons involving
an edge incident to the inner ball. Unequal predictions stay
unequal under the lift by reduction. Over the complex numbers all
these normalized values lie along a line through zero. Indeed,
writing each site as the exponential of an angle, the argument
of $(a-x)/(d-x)$ modulo $\pi$ is half the difference of the
angles of $a,d$. The angles telescope from the center to $b$.

The lift here is local and multiplicative. It does not lift the
received word. The count forces cycles through length **ten**, but
the universal transfer above only covers lengths through **five**.
Even perfect multiplicative consistency on all cycles would leave
the additive relations between bases and the small common set of
predictions to exploit.

## Verification scope

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListLocalHeights.lean)
proves label and vertex uniqueness, product cancellation, the
normalized product estimate and its two-term Hölder consequence,
and recovery of the final cofactor. The [replay](../../../scripts/probes/probe_list_local_heights.py)
checks the integer estimates, including the exceptional norms.
The combinatorial counts, number field arguments and applications
are written proofs. Neither the unrestricted scalar palette
question nor a Grand list endpoint follows from these tests.
