# MCA bounds across a window of field sizes

## Direct failure at all four rates

For every finite field of size $q\le 2^{181}$, every smooth evaluation
domain of length $n=2^{30}$ in the field, and every positive interleaving
width, the line MCA error exceeds $2^{-128}$ at the following numbers of
errors. These are upper bounds on the first failing count. No prime
distribution estimate enters this argument.

| Rate | Quotient length $h$ | Quotient parameter $j$ | Earlier count | Padded count |
|---|---:|---:|---:|---:|
| 1/2 | 64 | 32 | 503,316,480 | 486,539,265 |
| 1/4 | 128 | 32 | 788,529,152 | 780,140,545 |
| 1/8 | 128 | 16 | 922,746,880 | 914,358,273 |
| 1/16 | 256 | 16 | 998,244,352 | 994,050,049 |

The [earlier radii](../../../ArkLib/Research/ProximityGap/Frontier/CarbonMCAGenCurveIntervals.lean)
use $q<2^{181}$. The [four new bounds](../../../ArkLib/Research/ProximityGap/Frontier/WindowPaddedMca.lean)
use the same power map with fibers of size $m=n/h$. Put $t=j+2$ and
$B=\lfloor q/2^{128}\rfloor$. By the common-product construction we
can take a quotient list longer than $A=20{,}000{,}000{,}000{,}000{,}000$,
since $hA<\binom ht$. Averaging gives a coordinate absent from at least
$B+1$ chosen supports because $hB<(A+1)(h-t)$. This last step is tightest
at half rate. Doubling the budget here would lose the length-64 argument
at the top of the window.

The $B+1$ retained polynomials have distinct values at some off-domain
point, since $j\binom{B+1}2<q-h$. For $B>0$ this follows from
$B2^{128}\le q$, $B\le 2^{53}$ and $j\le32$. For $B=0$ smoothness
gives $q>h$. The [padded divided difference](padded-deep-mca.md)
now has $tm+m-1$ agreements, gaining $m-1$ over the earlier count.

The [dimension interval](../../../ArkLib/Research/ProximityGap/Frontier/PaddedDeepMca.lean)
matters for comparing the results. The constructed polynomials have
degree below $jm$. For any dimension $jm\le k<tm$, a purported direction
representative of degree below $k$ would, after clearing the denominator,
give a polynomial identity on $tm+m-1\ge k+m$ points. The denominator
has degree $m$ while the nonzero numerator has degree $m-1$, a contradiction.
This uses the witness itself and requires no monotonicity of MCA in $k$.

The [power-domain corollary](../../../ArkLib/Research/ProximityGap/Frontier/WindowEvalCode.lean)
therefore gives the eighth-rate bound for dimension $2^{27}+1$.
It improves the threshold upper bound from $55/64$ to
$914358273/1073741824$ throughout the splitting-prime window below,
including primes exceptional for the signed construction. The two named
primes $2^{30}(2^{128}+192)+1$ and $2^{30}(2^{129}+13)+1$ are both
below $2^{160}$. They fall within the direct theorem's range, outside the
signed window. Their [specialized MCA bounds](full-prize-review.md#earlier-joint-lean-bracket-and-named-benchmark-fields)
at the exact sponsor dimensions are already stronger. The BLS scalar field
and the larger sponsor fields exceed this range. The signed calculation below still
controls its specific resultants, and the analytic transfer also works
with growing moduli.

## How many primes support the signed construction?

Fix $n=2^{30}$, degree **at most** $2^{27}$ and tolerance $2^{-128}$.
Let $W$ consist of the primes $p$ between $2^{180}$ and $2^{181}$ inclusive
with $p\equiv1\bmod n$. At every such prime an element of order $n$
exists by cyclicity. For each generator $g$ of order $n$ use the evaluation
points $1,g,\ldots,g^{n-1}$.

The [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/PrimeWindowTransfer.lean)
in `PrimeWindowTransfer` establishes two different statements.

- `exception_budget` gives a set of **fewer than $2^{144}/10$ exceptions**.
  For every $p\in W$ outside it and **every** such $g$, the MCA threshold
  $\delta^*$ is at most $55/64$. This part uses no prime distribution input.
- `degree_eighth_window` proves this bound for **more than 90% of $W$**
  given $|W|\ge 2^{144}$. Either of the two explicit analytic inputs below
  suffices for this count. No density assertion identifies a specific prime.

Here $1/8$ is the degree cap divided by $n$. The code has dimension
$2^{27}+1$. Neither of the named prize primes is selected by this theorem.
The result gives a family of upper bounds, leaving the exact crossing and
the universal proximity-gap question open.

## Counting all possible exceptions

Use the [KKH26 signed data](../../../ArkLib/Data/CodingTheory/ProximityGap/KKH26PolyFieldCeiling.lean)
with $\mu=7$, $r=18$ and $m=2^{23}$. There are
$L=2^{18}\binom{64}{18}=944161106432643563520$ choices. The nonzero
resultant of any two distinct choices has absolute value at most
$128^{64}=2^{448}$. The union of their prime factors above the cutoff
has cardinality at most
$$
  L^2\,\frac{448}{180} < \frac{2^{144}}{10}.
$$
The lemma `collision_budget` gives the corresponding estimate at a symbolic
cutoff and arbitrary legal $\mu,r$. It uses the upstream prime-factor bound
before the step that picks just one good prime. For a surviving prime,
$2^{-128}<L/p$ even at the upper endpoint. The upstream
[witness spread theorem](../../../ArkLib/Data/CodingTheory/ProximityGap/KKH26WitnessSpread.lean)
then gives $1-r/2^\mu=55/64$ at degree $(r-2)m=2^{27}$.

## Counting splitting primes

Write $\theta(x;q,1)$ for the sum of $\log p$ over primes $p\le x$ in
the class $1\bmod q$. Write $\psi(x;q,1)$ for the corresponding sum of
the von Mangoldt function over **integers** in that class. The exponent
of a prime power can change its residue class. The lemma `remove_powers`
bounds the entire nonprime contribution by the unrestricted Mathlib
estimate $2\sqrt x\log x$, independently of $q$.

Put $X=2^{180}$ and $q=2^{30}$. The one-sided errors we need are an upper
error at $X$ and a lower error at $2X$. If both are at most $2^{116}$,
$$
  126 |W|\ \ge\ \theta(2X;q,1)-\theta(X;q,1)
     \ \ge\ 2^{151}-2^{117}\ \ge\ 126\cdot2^{144}.
$$
The subtraction omits a possible prime at the left endpoint, which only
helps the lower bound on the closed interval.

There are two routes to this hypothesis.

1. **A finite pair of estimates.** `production_supply` uses `BandEstimate`
   at $X$ and $2X$. These are the bounds of
   [Lee, Corollary 1.1 (3) and Table 1](https://arxiv.org/pdf/2301.13457#page=2)
   with $\log x_0=30$, $a_4=5.66833$ and the negative term $a_5$ dropped.
   Here $q<e^{30}<X$. Lean bounds each error by $2^{102}$. This fixed
   choice of $x_0$ would eventually fail the modulus condition for growing $q$.
2. **One uniform estimate.** `PsiEstimate` asks for
   $|\psi(x;q,1)-x/\varphi(q)|\le512\sqrt x\log^2 x$ whenever
   $x\ge q\ge 2^{30}$. Lean derives the corresponding theta bound
   with constant 514, then `supply_of_psi` at the two finite endpoints.
   Here $\log x\le126$ and $\sqrt x\le 2^{91}$.

The [arithmetic probe](../../../scripts/probes/probe_prime_window_transfer.py)
checks the rational margins without enumerating primes. Run
`python3 scripts/probes/probe_prime_window_transfer.py`.

## What the December release supplies on paper

The [December 12 catalogue](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md)
includes the Dedekind zeta preprint. The associated
[Dirichlet theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L179)
is stated for primitive characters. Imprimitive characters add Euler factors
whose zeros lie on $\Re s=0$, so these do not affect the open critical strip.

On this external input, [Ernvall-Hytönen and Palojärvi, Theorem 3](https://arxiv.org/pdf/2003.01925#page=3)
yields `PsiEstimate`. To check uniformity, divide their bound by
$\sqrt x\log^2 x$, set $L=\log x\ge20$ and use $\log q\le L$.
The first five terms together are bounded by
$$
  1/24+1/18+0.184+8.250/20
  +5.314/20+124.318/400
  +5.048/20+109.573/400+725.316/8000
  +2.015+0.5/20.
$$
Only the two larger modulus ranges for $R_1(q)$ occur. Use
$\log\log q\le\sqrt x$ in the final range. The normalized remainder
is at most $1.858+3.679/20+104.626/400$. The total is less than 7.
The constant 512 leaves ample room. The same Dirichlet input is also the
hypothesis for Lee's finite bound.

This deduction from the external results is a written calculation.
The OpenAI [catalogue of declarations](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/formalization.yaml)
and source use Lean 4.34.1. We reviewed the statements without rebuilding
that library. The local Lean 4.36 proof imports neither external project
nor an analytic axiom. Its hypotheses name the missing estimates.

## A second use for growing moduli

`UniformTheta` allows any fixed positive constant and all sufficiently
large $q$. Put $x=q^\beta$. For any fixed $\beta>2$, the ratio of the
two endpoint errors to the main term is bounded by a constant times
$q^{1-\beta/2}\log^2 q$, which tends to zero. Lean proves
$$
  |W(q,\beta)|\log(2q^\beta)\ge q^\beta/(2\varphi(q))
$$
eventually for **all** integer moduli, where $W(q,\beta)$ now denotes the
splitting primes in the corresponding doubled window. The proof uses
$\varphi(q)\le q$ and the little-o estimate for powers of the logarithm.

`nearCapacity (uniform_of_psi h)` uses this with $q=2^K$ in the
[upstream theorem](../../../ArkLib/Data/CodingTheory/ProximityGap/CapacityBounds/NearCapacity.lean).
For every $c\ge0$ and $0<\rho<1/2$, it produces arbitrarily long smooth
prime-field codes, with rate within $O(1/\log n)$ of $\rho$ and polynomial
field size, having correlated agreement error at least $n^c/|F|$ at
radius $1-\rho-\Theta(1/\log n)$. This is a lower bound on error. It
does not certify a scoring threshold in either companion benchmark.

## Other transfer checks

The [abc preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
offers a second, independent idea. Section 6 builds redundancy across
jet packets and permits arbitrary corruption on some channels. The
[syndrome argument](syndrome-depth.md#exact-width-and-robustness-over-any-finite-field)
uses a finite-field version with unequal packet lengths and suffix damage.
The bound on integer triples in Theorem A cannot be applied directly to
three residues. Integer representatives obey $a+b=c+kp$, and the size and
prime divisors of lifted expressions also need to be controlled.

The moving-factor argument, the Vojta manuscript and the arithmetic tensor
work motivate the [square-fiber](paley-square-fibers.md),
[odd-valuation](paley-odd-boundary.md) and [joint norm](dyadic-joint-norm.md)
analyses. Their number-field hypotheses and exceptional sets matter.
We also screened the release's mixed Shimura, Hodge comparison, monodromy,
Schanuel (ordinary and p-adic), Mumford–Tate, odd zeta and Leopoldt /
Gross–Kuz’min results. We found no deduction from these statements that
controls intersections of the required finite-field syndrome spaces
or forces cancellation for the specified quadratic character.
