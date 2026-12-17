# A sharp two-message bound with doublet carry jets

[One twisted norm](twisted-norm-fibre-descent.md) suffices for a
two-message bound at the two lowest rates. [Several rotations](common-rotation-masks.md)
distinguish individual messages at the tested half-rate agreements.

Retaining the odd residual, reduced norm, and carry jets **of orders 0
through 20 at the doublets** bounds each common state by **two messages**
at the BLS half-rate ceiling predecessor, for every receiver. At either
named-prime half-rate predecessor, orders **0 through 5** suffice. The
bound is sharp: two distinct qualifying messages can preserve all those
data at each actual production predecessor. The bound and its numerical
degree conditions are kernel-checked; the realizing construction is proved
below and checked over the actual primes.

Without the higher jets, a common reduced-norm, common-odd-residual class has at
most **42 messages at the BLS half-rate ceiling predecessor**, and at most
**12 at either named-prime half-rate predecessor**. The bound keeps the
doublets. It follows from a binary Plotkin bound on the even parts and is
kernel-checked below. It bounds a class, not the whole list.

The low-degree auxiliary polynomial in this descent exists:
it is the change in the quotient of the full norm by the domain locator.
Its values at doublets are prescribed by the derivative of the reduced norm.
However, those values need not determine the polynomial, even for qualifying
messages at the production predecessors.

There is also an obstruction at the actual BLS target, not just in a small
field: a lifted instance of the existing pole-palette construction has at
least

$$
151648842985126888711886306397866842677
$$

messages, each with at least **549,453,956 agreements**, all with zero odd
residual and **pairwise distinct reduced norms**. This exceeds 98.4% of the
BLS budget, while the predecessor requires 549,453,955 agreements. It rules
out proving that predecessor by a uniform state count at most budget/42.
The certified sublist is below budget. It also rules out uniformly charging even **two**
messages to each augmented jet state to prove this predecessor. No new
failure certificate or all-center safety cutoff is claimed.

## Setting and the auxiliary polynomial

Let the characteristic be odd, let $H=\mu_{2m}$, and write
$D(Y)=Y^m-1$. Assume $m$ is a power of two, $d>0$, and $2d\le m$.
Normalize any multiplicative coset to this setting by scaling its variable.
Write the interpolated received word and a message as

$$
u(X)=U(X^2)+XV(X^2),\qquad
f(X)=E(X^2)+XO(X^2),
$$

with $\deg U,\deg V<m$ and $\deg E,\deg O<d$. Put
$A_f=U-E$, $B_f=V-O$, and

$$
N_f=A_f^2-YB_f^2=DQ_f+R_f,\qquad \deg R_f<m.
$$

Let $Q_u$ be the quotient for $U^2-YV^2$. The **carry change**
$C_f=Q_f-Q_u$ satisfies

$$
\boxed{\quad
C_f=\left\lfloor\frac{2YVO-2UE}{D}\right\rfloor,
\qquad \deg C_f<d.
\quad} \tag{1}
$$

Here the floor denotes polynomial quotient, not numerical rounding. Indeed,
$N_f-N_u=E^2-YO^2-2UE+2YVO$. Its degree is below $m+d$, and
$E^2-YO^2$ has degree below $m$; hence its quotient is zero. In particular,
the carry change is a receiver-dependent **linear** function of $(E,O)$.
The full quotient $Q_f$ need not have degree below $d$.

For a state $(R,B)$, define

$$
Z=\{y\in\mu_m:R(y)=0\},\qquad
J=\{y\in Z:B(y)=0\},\qquad z=|Z|,\ c=|J|.
$$

Every message in the state has exactly $z+c$ agreements: one above a
root in $Z\setminus J$, and two above each point of $J$. At a doublet,
$A_f=B_f=0$, so $N_f'=0$. Differentiating the exact division identity gives

$$
\boxed{\quad
C_f(y)=-\frac{R'(y)}{D'(y)}-Q_u(y)\quad(y\in J).
\quad} \tag{2}
$$

The denominator is nonzero: $D'(y)=my^{m-1}$, and the characteristic is
odd. Thus this is genuine low-degree auxiliary data, including the derivative
which reduction alone loses. It supplies prescribed values on $J$, not
values on every quotient point.

## An unconditional bound on each state

Fix any $U,B,R$ and any finite collection of distinct degree-below-$d$
polynomials $E$ with $(U-E)^2-YB^2\equiv R\pmod D$. Let its size be $L$.
Then

$$
\boxed{L(m+c-2d+2)\le2(m-d+1).} \tag{3}
$$

Proof: at every quotient point the values of $E$ have at most two choices,
since their residual squares are equal. At a point in $J$ all choices
coincide with $U$. Encode the choices as binary words on $\mu_m\setminus J$.
Two different even parts coincide at at most $d-1$ quotient points in
total, including all $c$ removed doublets. Their binary Hamming distance
is therefore at least $m-d+1$. The binary Plotkin inequality on length
$m-c$ gives (3). If $c\ge d$, interpolation instead immediately gives
$L\le1$; the integer consequence of (3) agrees with this.

One can retain the exact parity correction in the pair count:

$$
(m-c)\left\lfloor L/2\right\rfloor
       \left\lfloor(L-1)/2\right\rfloor
 +c\binom L2\le(d-1)\binom L2. \tag{4}
$$

This follows by minimizing equal unordered pairs between two cells of total
size $L$ at each point. Equation (4) is a written refinement tested by the
probe; Lean proves (3). At half rate, $m=2d$, (4) implies, for $L\ge2$,
$\lceil L/2\rceil(c+2)\le d+1$.

For a list with at least $t$ original agreements per message,
$c\ge\max(0,t-m)$. At $n=2^{30}$, half rate has
$m=536870912$, $d=268435456$. Existing written failure ceilings give:

| Field | Ceiling predecessor requires $t$ | Forced doublets | Common-state cap |
|---|---:|---:|---:|
| First named prime | 578816246 | 41945334 | 12 |
| Second named prime | 578814772 | 41943860 | 12 |
| BLS scalar field | 549453955 | 12583043 | 42 |

These are ceilings from the existing benchmark statements, not thresholds
proved here. At rates one quarter, one eighth, and one sixteenth, the
[previous three-polynomial argument](dyadic-norm-envelope-barrier.md)
already gives a common-state cap of two because $3(d-1)<m$. The new
half-rate bound fills the case where that unconditional argument did not
apply. None of these bounds counts the different $(R,B)$ states.

The assertions extend to any positive interleaving width by packing rows in
an indeterminate and working over the rational function field. Degree in
the evaluation variable, distinctness, and joint agreements are preserved.
No characteristic-zero transfer is used.

## Carry jets compress each class to two

Retain, in addition, the carry change modulo $L_J^s$: equivalently, its
first $s$ Hasse jets at every doublet. Orders above zero are additional
state coordinates; doublet agreements do not prescribe them. Thus this
step partitions a previous norm state into smaller classes. For any three even parts in such
a state, write $N_i=(U-E_i)^2-YB^2$. Their common reduced norm and carry
jets give

$$
DL_J^s\mid N_1-N_2,\ N_1-N_3,
\qquad L_J\mid E_1-E_2,\ E_1-E_3.
$$

The exact identity

$$
(E_1-E_2)(E_1-E_3)(E_2-E_3)
=(N_1-N_2)(E_1-E_3)-(N_1-N_3)(E_1-E_2)
$$

therefore makes the product on the left divisible by $DL_J^{s+1}$.
Its degree is at most $3(d-1)$. Consequently

$$
\boxed{m+(s+1)c>3(d-1)\quad\Longrightarrow\quad L\le2.} \tag{5}
$$

This is `jet_state_card_le_two` in Lean, including the passage from equality
of the norm and carry remainders to divisibility. At the forced doublet
counts in the table, (5) holds with $s=21$ for BLS and $s=6$ for either
named prime. The zeroth carry jet was already fixed by (2), so these are
20 and 5 additional derivative levels, respectively. Full carry knowledge
is not required. The parameter condition is monotone in the actual
doublet count, so the bound applies to all qualifying states at these
agreement thresholds.

## The two-message bound is sharp at the production predecessors

Increase the multiplicities in the previous note's alias construction.
Choose $J\subseteq T\subseteq\mu_m$, with $|T|=d-1$, $|J|=b>0$,
and $s\ge1$ satisfying $sb\le d-2$. Write

$$
Q=L_T,\quad P=L_{\mu_m\setminus T}L_J^s,\quad U=(P+Q)/2.
$$

Then $PQ=DL_J^s$ and $\deg U=m-d+1+sb<m$. Choose one square root $x_y$ above
each $y$, and interpolate $V(y)=U(y)/x_y$. The two messages
$f_0=0$ and $f_1=Q(X^2)$ have the same entire odd residual $V$,
the same reduced norm $R=0$, the same doublet set $J$, and exactly
$m+b$ agreements each. Nevertheless,

$$
N_0-N_1=DL_J^s,\qquad Q_0-Q_1=L_J^s\ne0.
$$

Both full carries vanish on $J$, since $R'=0$. More strongly, their
carry changes agree modulo $L_J^s$, so **every carry jet of order below
$s$ agrees**. The order-$s$ jets differ at every point of $J$, since
the order-$s$ jet of $L_J^s$ there is $L_J'(y)^s\ne0$. The full
carry changes differ by a polynomial of degree $sb<d$.

At all three half-rate predecessors in the table, take $b=t-m$.
The inequality $sb\le d-2$ holds with exactly the $s=21,6,6$ choices
used in (5). The two messages therefore
qualify at the actual production counts, over each actual field. This is
a symbolic construction on the full production domain and attains the
two-message cap for the augmented jet state. The probe constructs the
single-jet aliases at length 64 and higher-jet aliases, including 21-jet
blocks, at lengths 64 and 128 over those same primes. These are two-message
aliases, not over-budget lists. At $s=1$ the construction reduces to the [basic alias](dyadic-norm-envelope-barrier.md). Increasing $s$ raises the multiplicities.

Here $\deg U\ge d+1$, and the two full norms are different. Thus the
ambiguity comes from truncating the carry. At the next precision, 22 jets
for BLS or 7 for either named prime, $(s+1)b\ge d$. Equality of these
jets determines the entire degree-below-$d$ carry change. Full-norm
rigidity then gives uniqueness whenever $U\notin F[Y]_{<d}$: equal norms
with equal odd residual give $U-E_1=\pm(U-E_2)$, and the negative case
would force $2U=E_1+E_2$. For $U\in F[Y]_{<d}$, the global sign pair
can remain even with the full norm. This describes the exact jet-precision
transition for the high-degree-even-part branch; it still does not bound
the number of different states.

There is a second algebraic boundary check. For $U=Y^{m-1}$, fixed odd
part, and a change $H$ in the even part,

$$
C_{E+H}-C_E=-2(H-H(0))/Y.
$$

Consequently the two families of linear equations $H(y)=0$ and
$(C_{E+H}-C_E)(y)=0$, on $c$ nonzero distinct points, have combined
rank exactly $c+1$ when $1\le c<d$, rather than $2c$. This only
refutes a uniform independence claim for the auxiliary constraints; it is
not asserted to produce a qualifying list at the benchmark.

The next derivative also has a precise interpretation. At a doublet,

$$
N_f''(y)=2\bigl((U'-E')(y)^2-y(V'-O')(y)^2\bigr). \tag{6}
$$

Lean verifies (5). This new norm is not forced to be zero by the doublet:
value agreement does not imply derivative agreement. There is a sharp
local algebra obstruction to extracting such an implication. For any
distinct set $J$ of size $c$, the first $s$ Hasse jets of a
degree-below-$d$ polynomial on $J$ have rank $\min(d,sc)$. Its
kernel consists exactly of multiples of $L_J^s$, of dimension
$\max(0,d-sc)$. This proves the rank formula and, when $sc\le d$,
surjectivity onto arbitrary jet values. It works in every characteristic.

At the minimal doublet counts of the half-rate predecessors, this gives:

| Field | Independently prescribable orders, including order zero | Remaining dimension per part |
|---|---:|---:|
| First named prime | 0 through 5 | 16763452 |
| Second named prime | 0 through 5 | 16772296 |
| BLS | 0 through 20 | 4191553 |

Thus doublet values alone do not constrain even the first 20 derivative
orders at the BLS minimal-doublet scale. The statement concerns the
low-degree parts under local jet constraints; it does **not** assert that
all these choices preserve the other agreements or the global norm state.
Any improvement using (6) must exploit precisely that additional global
coupling. The aliases above realize the stated doublet counts in qualifying
messages, so these scales are not empty parameter choices.

## Many distinct states at the actual BLS predecessor

If $B=0$, the state map is injective among messages with at least
$2d$ agreements. For if two reduced norms agree, their zero sets agree.
The two even parts then both equal $U$ at at least $d$ quotient points,
and interpolation makes them identical. This is kernel-checked as
`even_state_injective`.

To put the obstruction at production size, apply the existing
[pole-palette construction](pole-palette.md) at length $n/2$, using
$h=2^{21}$, and then substitute $X^2$ in the center and every message.
The degree limit becomes the original half-rate limit; every agreement
doubles and the population is unchanged. The lifted center and messages
are even, so $B=0$.

The existing exact recurrence for size 130, path sum 7 and radius 5 has
8,213,445 nonempty difference vectors in 11,306 population classes.
Choose its 15,650 most populous vectors. Their total population is

$$
N=38822103804192483510242894437853911725176.
$$

One of the 256 common locator classes therefore has at least
$M=\lceil N/256\rceil=151648842985126888711886306397866842677$
messages. Select exactly $M$ of them. Their opposite-anchor palette has at most $2\cdot15650$
values; since $\lfloor h/(2\cdot15650)\rfloor=67$, each lifted message
has at least

$$
2(131h-1+67)=549453956
$$

agreements. The BLS budget is
$B_{\rm BLS}=154095187621958656428822154526901524485$, and
$0.984B_{\rm BLS}<M<B_{\rm BLS}$. Every one of these messages has a
different reduced norm by the preceding injectivity theorem. This verifies
the failure of either uniform bound $\#\text{states}\le B_{\rm BLS}/42$
or $\#\text{augmented jet states}\le B_{\rm BLS}/2$ at the actual
predecessor. Adding carry jets cannot merge distinct reduced norms.

For comparison, keeping the old 15,981-vector palette yields an over-budget
even list of at least 154102513698017114067110113036570963465 messages at
549453952 agreements, only three fewer than the predecessor requirement.
Its error count is 524287872, weaker than the existing failure ceiling
524287870. Neither observation changes the BLS bracket.

These numbers concern the BLS scalar prime. They are not claimed for every
field in the generic BLS-to-256-bit regime or for either named-prime budget.
The small-field exhaustive test, including a three-member common-state
fiber in characteristic 17, is only an identity and boundary check.

## Corrected invariant and remaining problem

A valid next step must retain the state $(R,B)$, its exact doublet count,
and the receiver-dependent linear carry (1) with the restrictions (2).
When converting a state count to a list count, the cost must depend on
$c$: use one if $c\ge d$, otherwise the integer bound from (3),
or two for the augmented jet state satisfying (5). Charging either 42 or
two uniformly is already refuted as a sufficient budget argument at the
BLS predecessor. Even all the stated carry jets do not restore injectivity,
as the sharp two-message examples show.

What remains is an upper bound on the joint population of these states,
with these varying costs, for arbitrary receivers. The even sector contains
the ordinary shorter-length list problem with its full agreement fraction
and unchanged field budget. No compressing recurrence for the general
sector, and no improved all-center named or sponsor cutoff, is proved here.

## Verification and attribution

[Lean source](../../../ArkLib/Research/ProximityGap/Frontier/DyadicNormCarryFibres.lean)
proves the carry derivative equation, its linear formula and degree bound,
the second-derivative identity, the common-state Plotkin inequality for
actual polynomials, the two-message bound with carry jets, carry aliasing
modulo a locator power, even-state injectivity, and the half-rate numerical
conditions. All printed declarations use only `propext`,
`Classical.choice`, and `Quot.sound`.

[Exact probe](../../../scripts/probes/probe_dyadic_norm_carry_fibres.py)
checks 288 message instances, 78 single-jet carry aliases and 12 higher-jet
carry aliases over the three actual primes, 45 auxiliary-rank instances,
and all 167,042 even parts in two
characteristic-17 controls. It checks the confluent jet ranks over the actual
primes and independently constructs 15 lifted palette words at length 512
over those fields, including their distinct norm states. It then replays
the existing production palette recurrence, including its small exhaustive
control and the new 15,650-vector selection. A separate threshold-selection
calculation verifies the new population sum. The polynomial
production construction and the resulting near-budget lower bound are
written proofs using that exact count, not kernel-certified enumeration.

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DyadicNormCarryFibres.lean
python3 -B scripts/probes/probe_dyadic_norm_carry_fibres.py
```

The norm/doublet score and the two-message construction originate in the
[dyadic norm argument](dyadic-norm-envelope-barrier.md). The Plotkin inequality uses the ArkLib theorem and
the population recurrence and locator construction are from `pole-palette.md`.
New here are their combination with the norm carry, the half-rate state
bounds, the sharp higher-jet aliases at the actual predecessors, and the
production predecessor obstruction to uniform state charging.
