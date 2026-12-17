# How many messages can share a cyclic twisted norm?

For any received word on a rotation-stable grid, the complete cyclic
state
$$
 N_f(x)=(u(x)-f(x))(u(\zeta x)-f(\zeta x))
$$
contains **at most two degree-at-most-$D$ messages** if the grid has
more than $5D$ points and the powers of $\zeta^2$ through $D$
are distinct. This is kernel-checked and requires no hypothesis on the
received word. At length $2^{30}$, a primitive rotation supplies the
bound at rates $1/8$ and $1/16$. Alternating constants attain two.

The proposed extension to the half-rate predecessor fails: **three distinct
messages of degree $3n/8$, each with exactly $5n/8$ agreements, can
have the identical zero state**. The construction works over every odd
field with the required dyadic roots, including both named primes and
every prime in the BLS-to-256-bit regime supporting this domain. Lean
checks the cubic octagon construction; the production power-map lift
is a written proof below.

There is a second obstacle to using this as a recursive list bound:
the state generally has **$n$ entries**, and does not descend to the
$n/2$-point square quotient. This fails already for a linear message,
in a kernel-checked identity. Neither result bounds the total number of
populated states. **No unrestricted predecessor, list cutoff, or MCA cutoff
is settled here.**

## The three-message identity

Let $S\subset F$ be finite, $\zeta\ne0$, and
$\zeta S\subseteq S$. No finiteness or characteristic assumption on
$F$ is needed for the upper bound. Let $u:S\to F$ be arbitrary
(extend it arbitrarily outside $S$ when using the Lean interface).
Write $\sigma P(X)=P(\zeta X)$.

Suppose $f_0,f_1,f_2$ share the state. Put
$h=f_1-f_0$, $g=f_2-f_0$, and $v=u-f_0$. Subtraction gives
$$
 v(x)h(\zeta x)+v(\zeta x)h(x)=h(x)h(\zeta x),                 \tag{1}
$$
and the same equation for $g$. Use both equations at $x$ and
$\zeta x$. Elimination of the three receiver values yields
$$
 (\sigma h)(\sigma g)(\sigma h-\sigma g)
       ((\sigma^2h)g-(\sigma^2g)h)=0\quad\text{on }S.          \tag{2}
$$
This is the exact local identity `local_collision` and the polynomial
identity `collision_polynomial`. The polynomial on the left has degree
at most $5D$. Thus $|S|>5D$ makes it the zero polynomial.

If the three messages are distinct, the first three factors are nonzero,
so $h(\zeta^2X)g(X)=g(\zeta^2X)h(X)$. To avoid importing an
unproved rational-function rigidity result, `proportional_of_cross`
proves the needed fact directly. Comparing leading coefficients shows
that the degrees of two nonzero polynomials satisfying this cross
identity are equal, since the relevant powers of $\zeta^2$ are
distinct. Subtract their leading-coefficient multiple. If the remainder
were nonzero, the same argument would give it the original degree,
contradicting cancellation. Consequently $h=cg$.

Here $c\ne0,1$. Substituting into (1) forces
$c(c-1)g(x)g(\zeta x)=0$ on the grid. The nonzero polynomial
$g\sigma g$ has degree at most $2D<|S|$, a contradiction.
`state_card_le_two` packages this argument for every finite common-state
family of genuine polynomials.

If $\zeta$ is primitive of order $n$, then $2D<n$ implies the
required power injectivity: equality of powers with exponents $2i,2j<n$
forces $i=j$. This is `square_powers_inj`. For a multiplicative coset,
use its primitive rotation; scaling the evaluation variable changes
neither the hypotheses nor the conclusion.

At $n=1,073,741,824$, with message degree $D=k-1$:

| Rate | $D$ | $5D$ | Fibre theorem applies |
|---|---:|---:|---|
| $1/2$ | 536,870,911 | 2,684,354,555 | No |
| $1/4$ | 268,435,455 | 1,342,177,275 | No |
| $1/8$ | 134,217,727 | 671,088,635 | Yes |
| $1/16$ | 67,108,863 | 335,544,315 | Yes |

This table is independent of the list budget. In particular it applies
at the two named budgets $n,2n$ and at the much larger budgets in the
BLS regime. It is not a safety table. The quarter-rate row is simply
outside the proved degree window; the half-rate counterexample below
does not refute a possible sharper quarter-rate result.

For sharpness at the two lower rates, set the receiver to 0 and 1
alternately around the even cycle. The constant messages 0 and 1 both
have the zero state and $n/2$ agreements. Thus a uniform one-message
bound is false even on the production fields.

## Three qualifying messages in one half-rate state

Let $\zeta$ be primitive of order eight in any odd-characteristic
field. Put $i=\zeta^2$, so $\zeta^4=-1$. Define cubics
$$
 A(Y)=(Y-i)(Y^2+1),\qquad
 B(Y)=\tfrac12(Y-i)(Y-\zeta)(Y+\zeta^3).                       \tag{3}
$$
Their difference factors as
$$
 A-B=\tfrac12(Y-i)(Y+\zeta)(Y-\zeta^3).                       \tag{4}
$$
On the cyclic octagon $1,\zeta,i,\zeta^3,-1,-\zeta,-i,-\zeta^3$,
let the receiver equal $A$ at indices 0, 3, 5, and zero elsewhere.
Equations (3)–(4) give the following **exact** hit sets:

| Message | Hit indices |
|---|---|
| $0$ | $1,2,4,6,7$ |
| $A$ | $0,2,3,5,6$ |
| $B$ | $1,2,3,5,7$ |

Each hit set meets every cyclic edge. Hence each adjacent residual
product is zero. Both cubics are nonzero and distinct: their leading
coefficients are 1 and $1/2$. Distinct eighth roots make the displayed
factor roots distinct except for the stated repetition in $A$;
(4) also verifies that the unlisted positions are misses.

Lean proves the factorization, degree and distinctness claims, five
specified hits for each message, the rotation of the octagon, and all
three zero edge states. The assertion that there are no additional hits
uses the written factor-root check above; the probe checks equality of
the hit sets over the named fields and seven small control fields.

Now let $n=8m$ be a dyadic length and $\gamma$ a primitive $n$-th
root. Set $\zeta=\gamma^m$. Pull back the three messages and receiver
by $Y=X^m$. Each octagon site has exactly $m$ preimages, the receiver
is shared, and $X\mapsto\gamma X$ advances the octagon index by one.
Thus the common twisted state is zero on the **entire production grid**.
The two nonzero message degrees are $3m<4m=k$, and all three hit exactly
$5m$ sites. This proof uses only the homomorphism of the cyclic domain;
it is not an extrapolation of a small-characteristic census.

At $n=2^{30}$, the degrees are **402,653,184** and all three messages
have **671,088,640 agreements**. This is more than required at each of
the following half-rate predecessors:

| Field | Predecessor agreements | Surplus in this construction |
|---|---:|---:|
| First named prime | 578,816,246 | 92,272,394 |
| Second named prime | 578,814,772 | 92,273,868 |
| BLS scalar prime | 549,453,955 | 121,634,685 |

These are the existing named ceilings 494,925,579 and 494,927,053, and
the BLS ceiling 524,287,870 from the
[arbitrary-pole study](arbitrary-pole-centres.md), each converted to its
predecessor agreement count. They are not thresholds proved here.
The BLS-specific predecessor is not asserted for every field in the
BLS-to-256-bit range. The three-message construction itself is uniform
throughout that range whenever the domain exists. Three messages are
far below every production budget; this is a fibre obstruction, not a
list-budget failure.

The upper theorem and the construction extend to every positive finite
interleaving width. For the upper theorem, pack coordinates as
coefficients of an indeterminate and apply the field theorem over the
rational-function field; joint hits imply equality of packed values.
For the lower construction, place the scalar words in the first row and
zero in the other rows. These width extensions are written arguments.

## Why the number of states still matters

Unlike the antipodal product $(u(x)-f(x))(u(-x)-f(-x))$, a primitive
cyclic twist has no built-in invariance under $x\mapsto-x$. For the
zero receiver and $f=1+X$, Lean proves
$$
 N_f(x)-N_f(-x)=2(1+\zeta)x.                                  \tag{5}
$$
In odd characteristic this is nonzero for $x\ne0$,
$\zeta\ne-1$. Thus keeping this state discards the previous odd-part
coordinate, but generally keeps values at all $n$ sites. It is not
a norm on the square quotient and cannot be fed directly into a
half-length list bound.

At eighth and sixteenth rate, (2) controls collisions of the full state
map, not its image size on a high-agreement list. For a list budget
$B$, bounding each state by two would require an additional bound
on the number of populated states, or a bound on their varying actual
occupancies. None follows from (2). At half rate, even the two-message
premise is false for qualifying messages by (3). The earlier
[retained-odd/carry state bound](dyadic-norm-carry-fibres.md) is a
different state and is unaffected.

The rotation-order condition is also essential. With $u=0$ and
rotation $-1$, the eight quadratics
$$
 \pm(X\pm a)(X\pm b),\qquad a,b\ne0,\quad a\ne\pm b,
$$
share the identical polynomial product $(X^2-a^2)(X^2-b^2)$.
On a 16-point grid they violate a two-message cap even though
$5D=10<16$. Here $\zeta^2=1$, so the power-separation hypothesis
fails. The probe verifies this guard failure over both named primes,
BLS, and $\mathbb F_{17}$. No weakening of either guard is claimed.

The remaining useful step is a bound coupling the full-state image to
high agreement with the same arbitrary receiver. A bounded fibre,
a finite enumeration formula, or a small-field maximum does not supply
that bound. The unrestricted predecessor remains open.

## Reproduction and verification scope


- [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/TwistedNormFibreDescent.lean)
- [Exact verifier](../../../scripts/probes/probe_twisted_norm_fibre_descent.py)

Run from the repository root:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TwistedNormFibreDescent.lean
python3 -B scripts/probes/probe_twisted_norm_fibre_descent.py
```

The module passes, including printed axiom audits for the headline
statements, using only `propext`, `Classical.choice`, and `Quot.sound`.
The program uses only integer modular arithmetic and the Python standard
library. It checks 1,200 local identities, all 5,166 normalized
three-message systems over $\mathbb F_{17}$ at $(n,D)=(8,1)$,
and 73,055 messages across 15 complete message censuses. An independent
625-receiver/25-message exhaustive control agrees with 138 normalized
linear-system checks, while four known consistent systems test the
solver's positive branch. It also checks the actual-prime octagons,
603 sparse production evaluations, the order-condition counterexamples,
and the four production degree windows. Production evaluations are
controls of the written lift, not enumeration of the production domain.
