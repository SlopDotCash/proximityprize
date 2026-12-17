# What the leftover roots of a decoding list remember

## The question behind the proof

Take a received word on the $n$th roots of unity, $n$ a power of two.
A message polynomial $f$ of degree below $k$ scores a hit wherever
$W-f$ vanishes. Here $W$ is an interpolant of the word. If $W$ is monic
of degree $d=t+s$ and we want $t$ hits, the whole question fits into

$$
 W-f=Z_T H,\qquad Z_T(X)=\prod_{x\in T}(X-x),\qquad |T|=t,\quad \deg H=s.
$$

The choice of $T$ can be ambiguous when there are extra hits. Allow the
monic polynomial $H$ to contain grid roots, including repeated roots.
The parameter $R=d-k$ counts the leading coefficients below the monic
term that the product must get exactly right. The slack in the agreement
count is $t-k=R-s$. We assume $0\le s\le R$, $k\ge1$ and $d<n$.

The [earlier rigidity theorem](low-degree-center-list-rigidity.md)
explains $s=0$. In characteristic zero the first few power sums of a set
of dyadic roots determine that set up to exchanges of whole cosets.
I expected this phenomenon to be fragile. One extra root can move
continuously and so can its contribution to a moment. Why would two
different messages leave that root in the same place?

The answer in characteristic zero is that a grid root can be cubed in
two ways. One can cube the number, or act on the entire field by the
cyclotomic automorphism. Apply both operations to the same identity
between two residuals. Every grid contribution disappears. This leaves
two short lists of roots, whatever the length of the code. Newton's
identities can now reconstruct them. The most useful consequence is that
the resulting identity holds at **all** powers. This is how a short
interval of known coefficients controls the entire divisor.

I then tried to transfer that conclusion to the split prime fields of
the prize. **It is false even at the sponsor's actual length and field
sizes.** For example, at $t=k+5$ and $d=k+6$, *every* prescribed
off-grid root occurs in the list of *every* monic degree-$d$ centre,
at each of the four rates. Each such root occurs with more than the
entire sponsor budget of messages. This is a theorem about all these
centres, independent of the small examples below.

The mechanism behind this reversal also uses the dyadic structure. Over
the integers a short relation among roots of unity is rigid. Over the
prime field, the **dual** of the map recording a few power sums has very
few frequencies. Its nonzero vectors cannot have small integer lifts
on any of many disjoint cosets. That forces near uniformity of the
original map. The same cyclotomic determinant that excludes certain
collisions can be used to guarantee abundant collisions of another kind.

This study started from the [grand list challenge](https://proximityprize.org/)
and the [record of the current bounds](grand-list-experiments.md).
It concerns a restricted family of centres and does not locate the first
failing error count. The claims below are written proofs. The final
section identifies exactly which parts have Lean proofs.

## 1. The characteristic-zero theorem

Work over $\mathbb C$ and write $G=\mu_n$. Suppose $R\ge6s$. Put
$D=2^{\lfloor\log_2 R\rfloor+1}$ for $R\ge1$ and $D=1$ for $R=0$,
so $D$ is the first dyadic integer strictly greater than $R$.

**Theorem.** In the entire list at $t$ hits, the multiset of roots of
$W-f$ outside $G$ is independent of $f$. On $G$ the difference of two
root multiplicity functions is constant on each coset of $\mu_D$.
In particular, the list has at most $2^{n/D}$ messages.

### Cancel the grid

Write $M_j$ for the difference of the power sums of the roots of two
residuals. Coefficients in degrees $k$ through $d$ agree, so Newton's
identities give $M_1=\cdots=M_R=0$. Split $M_j=U_j+E_j$ into the
difference from the two chosen $t$-sets and the difference from their
two leftover multisets $A,B$ of size $s$.

Extend the automorphism $\zeta_n\mapsto\zeta_n^3$ of the cyclotomic
field to an automorphism $\sigma$ of $\mathbb C$ by fixing a
transcendence basis and extending to the algebraic closure. We have
$\sigma U_j=U_{3j}$. For $1\le j\le2s$ both $M_j$ and $M_{3j}$
vanish, hence $\sigma E_j=E_{3j}$. Equivalently, the two multisets

$$
 \sigma A \sqcup B^3,\qquad \sigma B \sqcup A^3
$$

have the same first $2s$ moments. A power on a multiset acts on each
element with its multiplicity. The two multisets are equal by Newton's
identities, so $\sigma E_j=E_{3j}$ for every $j\ge1$.

Choose $e>0$ with $3^e\equiv1\bmod n$. For $1\le j\le 2s$,
$E_{3^e j}=\sigma^e E_j=-\sigma^e U_j=-U_j=E_j$. Another application
of the same multiset argument gives
$A^{3^e}\sqcup B=B^{3^e}\sqcup A$. Thus the signed difference $A-B$
is invariant under pushforward by $z\mapsto z^{3^e}$. Every point in
its finite support has a preimage in that support. The map therefore
permutes the support. Each nonzero point on a cycle is a root of unity.
This avoids making any assumption about the order of $\sigma$ on the
transcendental elements of the field.

### Eliminate odd orders

After cancelling common roots and setting aside zero, let $w$ be the
signed multiplicity function of the entire residual difference. Its
support consists of roots of unity, with at most $2s$ points outside $G$.
Fix a common order $m=2^a b$, $b$ odd, divisible by $n$.
An integer combination of $m$th roots that vanishes also vanishes under
all unit powers modulo $m$. Consequently $M_j=0$ whenever
$\gcd(j,m)\le R$ for $j>0$. Indeed the exponents with given gcd form
a single unit orbit, by lifting a unit modulo a divisor prime by prime.

Write each point uniquely as $\xi\eta$ with $\xi\in\mu_{2^a}$,
$\eta\in\mu_b$, and define
$B_v(\xi)=\sum_\eta w(\xi\eta)\eta^v$. For positive integers $u,v$,
the Chinese remainder theorem gives a positive $j$ congruent to $u$
modulo $2^a$ and to $v$ modulo $b$. Its gcd with $m$ is at most $uv$.
Hence

$$
 \sum_\xi B_v(\xi)\xi^u=0\qquad(uv\le R).
$$

Suppose $v\ge2$ is the first index with $B_v\ne B_1$. In each fibre
where they differ, at least $v-1$ distinct $\eta\ne1$ have nonzero
weight. To see this, subtract a mass of $B_1(\xi)$ at $\eta=1$ in that
fibre. The resulting measure has moments $1,\ldots,v-1$ zero and
moment $v$ nonzero. A measure on at most $v-1$ distinct nonzero points
cannot do that, by the Vandermonde determinant. Thus $B_v-B_1$ is
supported on at most $2s/(v-1)$ values of $\xi$. Its first
$\lfloor R/v\rfloor$ moments vanish. Since $2sv/(v-1)\le4s\le R$,
another Vandermonde determinant gives $B_v=B_1$, a contradiction.
All positive moments in each fibre are therefore constant, and the
same subtraction shows only $\eta=1$ survives.

### Return to whole fibres

The remaining support is dyadic. For $1\le j\le2^a$ with $D\nmid j$
the dyadic gcd is smaller than $D$, hence at most $R$. All these
Fourier coefficients vanish. Inversion on $\mu_{2^a}$ gives invariance
under multiplying by $\mu_D$. A coset outside $G$ would cost $D>2s$
points, so no such coset occurs. The nonzero-root mass difference is
a multiple of $D$, while the multiplicity difference at zero is at most
$s$. Equal total degrees force both signed totals to be zero.

In a given fibre two multiplicity profiles cannot differ by two or
more everywhere. The larger would have at least $D$ occurrences beyond
its distinct grid roots, exceeding $s$. Thus each fibre has at most two
possible profiles and the theorem follows.

### An exact restricted maximum

Put $N=n/D$. The following small optimization gives the exact maximum
over **monic degree-$d$ centres** in characteristic zero. Vary the
integer $0\le j\le\lfloor d/D\rfloor$ and $N$ integers
$0\le c_i\le D$ with $\sum_i c_i\le d-jD$. Maximize

$$
 \#\left\{J\subseteq\{1,\ldots,N\}: |J|=j,\quad
             jD+\sum_{i\notin J} c_i\ge t\right\}.
$$

Indeed take the monic gcd $C$ of all residuals in a nonempty list.
Each residual is $C$ times one copy of the vanisher of each of $j$
selected fibres. Let $c_i$ count distinct grid roots of $C$ there.
This gives the displayed condition. Conversely choose such a $C$ of
degree $d-jD$, filling any spare degree with zeros at the origin.
For each permitted $J$ form $C\prod_{i\in J}(X^D-a_i)$ with $a_i$ the
common $D$th power on fibre $i$. The monic terms cancel in differences,
giving degree at most $d-D<k$. Taking any one such product as the
centre therefore realizes all the indicated messages simultaneously.
If no set qualifies, the lower bound is vacuous.


## 2. A split prime produces the opposite answer

In a prime field every field endomorphism fixes the grid pointwise.
The cube permutation alone does not supply the map used in section 1.
A small example shows the conclusion can fail. In $\mathbb F_{97}$ on
$\mu_{32}$ put $k=16$, $t=21$, $a=62$ and

$$
 T=\{1,12,18,19,22,28,30,33,34,42,45,46,47,50,55,64,67,69,70,77,79\}.
$$

The odd power sums of $T\sqcup\{a\}$ of orders $1,3,5$ vanish. Thus
$P=Z_T(X)(X-a)$ and $P(-X)$ agree in all degrees at least 16.
At centre $P$, use messages $0$ and $P-P(-X)$. Each has exactly 21
agreements and the two leftover roots $\pm a$ are distinct and off grid.
Here $R=6s$. This example motivated the next test. The proof at large
primes is independent of the example.

### A uniform distribution theorem for the sponsor length

Let $n=2^{30}$, let $p<2^{256}$ be **any prime** with $n\mid p-1$,
and let $G$ be any multiplicative coset of size $n$ in $\mathbb F_p$.
For $n/16\le t\le15n/16$ and $1\le R\le32$, every vector of $R$
prescribed power sums occurs among the $t$-subsets of $G$ between

$$
 (1-2^{-2000})\frac{\binom nt}{p^R}
 \quad\text{and}\quad
 (1+2^{-2000})\frac{\binom nt}{p^R}
 \tag{1}
$$

times. In fact the proof works for exponents $-a,\ldots,-1,1,\ldots,b$
with $a+b=R$ if $R\le31$ (also for $R=32$ with even endpoints).
The estimate is relative in every single class, including
the zero class. It holds on the two named benchmark primes as well.

The moment subset sum problem is a known connection between finite-field
combinatorics and Reed–Solomon decoding. See
[Lai, Marino, Robinson and Wan](https://escholarship.org/content/qt3qb1v3vw/qt3qb1v3vw.pdf).
The ingredient I wanted for this problem was a uniform quantitative
estimate on a subgroup much smaller than the field. The decisive choice
is to cut the *dual* sums into short dyadic blocks before applying an
integer norm bound. A single determinant on the entire group gives
only a constant in the exponent of the Fourier estimate. Here 65,536
separate determinants are available. This is the specific contribution
proposed here, with no claim of priority for the underlying tools.

### Step 1. A lower bound on the cost of every nonzero frequency

Write $\|z\|$ for distance to the nearest integer. Consider any nonzero
Laurent polynomial
$P(X)=\sum_{-a\le j\le b,\ j\ne0} c_j X^j$
over $\mathbb F_p$. A field element divided by $p$ inside a phase
means any integer representative divided by $p$. We will prove, uniformly
for real $\theta$,

$$
 \sum_{x\in G}\left\|\theta+\frac{P(x)}p\right\|^2
 \ \ge\ \frac n{8m}=16384,\qquad m=8192.                    \tag{2}
$$

Factor $P(X)=Q(X^{2^v})$ where $v$ is the least 2-adic valuation among
the active exponents. The image coset has size $n/2^v$, and each image
point occurs $2^v$ times. Since $v\le5$, this size is divisible by $2m$.
At least one active exponent of $Q$ is odd. The number $h$ of active odd
exponents is at most 16, by counting odd integers on the two sides of zero
after division. Indeed $\lceil a/2\rceil+\lceil b/2\rceil\le16$ for
$a+b\le31$ or for $a+b=32$ with both endpoints even.

Partition the image coset into cosets $z\mu_{2m}$. Fix a generator $g$
of $\mu_{2m}$. For $0\le i<m$ choose the representatives $x_i,y_i$
in $[-1/2,1/2]$ of the phases at $zg^i,-zg^i$. The difference
$u_i=p(x_i-y_i)$ is an integer, and

$$
  u_i\bmod p = Q(zg^i)-Q(-zg^i)
     =\sum_{j\text{ odd}}2q_j z^j(g^j)^i.
$$

All $g^j$ here are distinct roots of $Z^m+1$. A geometric sum shows
$U(Z)=\sum_{i<m}u_i Z^i$ vanishes modulo $p$ at all but $h$ roots
of $Z^m+1$. At the inverse of an active mode its value is the nonzero
coefficient multiplied by $m$, so $U\ne0$.

The integer matrix of multiplication by $U$ modulo $Z^m+1$ has nonzero
determinant because this cyclotomic polynomial is irreducible over
$\mathbb Q$. Modulo $p$ it is diagonal in evaluation coordinates and
has nullity $m-h$. Its determinant is therefore divisible by $p^{m-h}$,
as follows from integer Smith form. Its columns are signed rotations
of the same vector. Hadamard's inequality gives

$$
 p^{2(m-h)}\le\left(\sum_i u_i^2\right)^m,\qquad
 \sum_i u_i^2\ge p^2 p^{-2h/m}.
$$

For $h\le16$ we have $p^{2h}\le 2^m$. Since
$(x_i-y_i)^2\le2(x_i^2+y_i^2)$, each block costs at least $1/4$.
There are $n/(2m)$ blocks counting repetitions, proving (2).

### Step 2. Exact cardinality and Fourier inversion

Put $\lambda=t/n$. Choose every site independently with probability
$\lambda$. Conditional on choosing exactly $t$ sites, the set is uniform.
For a phase $x$ represented in $[-1/2,1/2]$,

$$
 |1-\lambda+\lambda e^{2\pi i x}|^2
 =1-4\lambda(1-\lambda)\sin^2(\pi x)
 \le\exp(-16\lambda(1-\lambda)x^2).
$$

Here $|\sin\pi x|\ge2|x|$ by concavity. Multiply over sites, take the
square root and apply (2). This bounds the absolute product by
$\exp(-7680)$, using $\lambda(1-\lambda)\ge15/256$.

Multiply the product by $e^{-2\pi i t\theta}$ and integrate $\theta$
from zero to one. Equivalently, average at
$\theta=j/(n+1)$ for $0\le j\le n$. No two sizes in $[0,n]$
are congruent modulo $n+1$. The result is the expectation of the character times
the indicator of cardinality $t$. Taking the absolute value costs at most
the uniform product bound. The probability of this cardinality is at
least $1/(n+1)$ since $t$ is a mode of the binomial law with parameter
$t/n$, as is seen by dividing successive probabilities. Thus the
absolute conditional character average is at most $(n+1)e^{-7680}$.
Fourier inversion sums at most $p^R-1$ such errors relative to the
uniform main term. Since $e^3>16$, the total is less than

$$
 2^{8192+31-10240}=2^{-2017}.
$$

This proves (1) for $h\le16$, in particular for all the positive
moments used in the list application.


### Step 3. Also fixing a product

For $a+b\le31$ we can prescribe **both** the power sums above and the
product of the selected points. The product lies in $z^t\mu_n$ for
$G=z\mu_n$. For each of these $n$ product labels replace the main term
in (1) by $\binom nt/(n p^{a+b})$, with the same relative error.

Normalize by $z$, absorbing its powers into the coefficients. Fourier
inversion adds a multiplicative character $\chi$ of $\mu_n$ to the
phases. If the additive part is zero and $\chi$ nontrivial, translate
by a point where $\chi$ takes the value $-1$. The phases differ by
$1/2$, so the total cost is at least $n/16$, by pairing the two sums
over all sites. The same holds if the additive part factors through
$X^{2^v}$ and $\chi$ is nontrivial on its kernel. Otherwise $\chi$
descends to the image coset, which now has representative 1. The
phase difference across a pair in step 1 changes by $0$ or $1/2$.

In the second case use integers $u_i=2p(x_i-y_i)$ instead. They are
all odd. Reduction modulo $p$ gives twice the previous Fourier vector.
The signed rotations are identical modulo 2, so subtracting the first
column from the others gives a further divisor $2^{m-1}$ of the
determinant, coprime to $p$. Thus the cost per block is at least
$2^{-2/m}/4$. In particular the loss relative to (2) is at most a
factor $1024/1023$, since $(1024/1023)^{4096}>2$ by the binomial
theorem. The product bound is at most $e^{-7672}$. Even using
$e^{-7671}<2^{-10228}$, the relative error is less than
$2^{31+30+256\cdot31-10228}<2^{-2000}$. This proof includes
$a=b=0$ by using only the nontrivial multiplicative characters.

### Step 4. Count the messages and check the quantifiers

Take $d=k+R=t+s$, $0\le s\le R\le32$, $R\ge1$ and $k$ any of the
four prize dimensions. For **every** monic $W$ of degree $d$ and
**every** monic $H$ of degree $s$ having no root in $G$, (1) counts
the messages with $W-f=H Z_T$. Comparing the coefficients of $H Z_T$
with $W$ down to degree $k$ prescribes successively the first $R$
coefficients of $Z_T$ below its leading term, with diagonal 1. Newton's
identities convert these to $R$ prescribed moments, bijectively because
$p>n>R$. Conversely these equations give a message of degree below
$k$. Its agreement set is exactly $T$, so the count has no repetitions.
This argument works also for nonmonic centres by scaling.

In particular $W=X^{k+6}$ and $H=X-a$ work simultaneously for **every**
$a\notin G$ at $t=k+5$. Distinct pairs $(a,T)$ give distinct messages.
A stronger numerical comparison holds throughout this section. For
$t=k+R-s$, $\binom nt\ge 2^{n/16}$ by choosing one point from each
of $n/16$ disjoint pairs and fixing the remaining $t-n/16$ points
outside those pairs. Each lower bound in (1) is larger than
$2^{67\,108\,864-8192-1}>2^{128}$, which exceeds the sponsor budget
for $p<2^{256}$. Repeating the same received word and message in each
row transports these witnesses to every positive width. This establishes
a failure, well inside the known failure region.

For scalar lists, sum over the possible $H$. At most $n p^{s-1}$
monic polynomials of degree $s\ge1$ have any grid root by the union
bound. These terms can still be used for an upper bound by counting
all factorizations, because every message with at least $t$ hits
admits one. For $s=0$ no polynomial is discarded. With
$\epsilon=2^{-2000}$ the entire scalar list thus satisfies

$$
 (1-n/p)(1-\epsilon)\frac{\binom nt}{p^{t-k}}
 \le L_W(t)\le
 (1+\epsilon)\frac{\binom nt}{p^{t-k}}.                     \tag{3}
$$

There is a related distinction for rational centres. Put $W=A/X^c$
with $A$ monic of degree $d$, $A(0)\ne0$, $1\le c\le R$, and take
$t=d$ so $s=0$. A message is equivalent to a locator $Z_T$ with
$A-Z_T$ divisible by $X^c$ and of degree below $k+c$. At the high
end we prescribe $R-c$ positive moments. At the low end the constant
term prescribes $\prod T=(-1)^t A(0)$, and the other $c-1$ coefficients
prescribe inverse moments by applying Newton's identities to
$X^t Z_T(1/X)/Z_T(0)$. The list is empty for a forbidden product.
For a permitted product its size is within relative $\epsilon$ of

$$
 \frac{\binom nt}{n p^{R-1}}.
$$

The pole at zero replaces one field constraint by a constraint with
only $n$ values. This quantifies the factor $p/n$ between the two
families at identical agreement, for each depth through 32.

The [pole comparison](list-pole-separation.md) gives a sharper test.
At $k+2$ agreements each attainable product-and-sum centre is a strict
local maximum under every single-symbol edit. A construction with two
distinct poles beats them all.

## 3. What survives for the grand challenge

At $k+5$ hits the degree-$k+6$ picture in characteristic zero permits
no changes to the off-grid roots at all. Over each sponsor prime every
one of the $p-n$ choices occurs for a fixed centre. So a direct
characteristic-independent classification of these configurations by
exchanges of whole fibres would lose even at the intended length.
A high count alone does not force a common small leftover polynomial.

There is a concrete limitation to using the uniformity argument deeper
in the list. For $h$ active odd modes the exponent won from this proof
is $2\lambda(1-\lambda)(n/m)p^{-2h/m}$. Even optimizing over positive
real $m$ gives at most $\lambda(1-\lambda)n/(e h\log p)$. In the
worst case $h=\lceil R/2\rceil$, and summing all characters already
costs $R\log p$. The resulting square-root scale for $R$ is far
below the millions of coefficients at the open thresholds. The
calculation is a limitation of this estimate. It gives no upper bound
on what a different construction can achieve.

A further issue is that a general received word can have degree $n-1$.
A description by a short interval of positive and negative moments is
an assumption about that word. Formula (3) is a pointwise estimate on
a class of words, not the maximum over all words. An exact solution
still needs the crossing between a universal bound at one agreement
and a simultaneous witness at the next smaller agreement.


## 4. Verification boundary and reproduction

The Lean files below check ingredients of the two arguments.

* [ListPowerDescent](../../../ArkLib/Research/ProximityGap/Frontier/ListPowerDescent.lean)
  proves recovery of all moments, cancellation under a field endomorphism
  acting by a power on the grid, and the resulting return of the leftover
  moments from a degree inequality on the residuals.
* [ListMomentBlocks](../../../ArkLib/Research/ProximityGap/Frontier/ListMomentBlocks.lean)
  proves the zero and nonzero frequency tests, the integer and real block
  estimates for a supplied sparse expansion and compatible lifts, and the
  Bernoulli product bound given the total phase cost.
* [ListMomentSlice](../../../ArkLib/Research/ProximityGap/Frontier/ListMomentSlice.lean)
  proves extraction by finite rotations and the norm bound on the weighted
  contribution from one cardinality.

The torsion and fibre arguments after the return of the moments, the
application of the block estimates to the coset partition, the product
constraint, the binomial conditioning factor, Fourier inversion and the
final decoding applications are written mathematics. No theorem here
asserts an end-to-end Lean result for the prize.

Run the checks from the repository root.

~~~sh
python3 scripts/probes/probe_list_power_descent.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ListPowerDescent.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ListMomentBlocks.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ListMomentSlice.lean
~~~

The [probe](../../../scripts/probes/probe_list_power_descent.py) checks the
two messages over $\mathbb F_{97}$ by evaluating at every site. It tests
11,264 ordinary and odd lifts over three primes, computing the integer
norm by repeatedly separating even and odd powers. It also checks the
production inequalities with exact rational arithmetic.
