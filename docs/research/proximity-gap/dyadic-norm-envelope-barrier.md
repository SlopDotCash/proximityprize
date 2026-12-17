# Dyadic norms on pairs of opposite evaluation points

The [carry-jet bound](dyadic-norm-carry-fibres.md) uses the folded
polynomial from this section and also treats half rate. The base case is
formalized in
[DyadicNormEnvelopeBarrier.lean](../../../ArkLib/Research/ProximityGap/Frontier/DyadicNormEnvelopeBarrier.lean).
They do **not** establish an all-center list bound or an MCA threshold.

There are two different obstructions. Linearizing the folded norm of all
messages loses the proposed dimension reduction, even when both parity parts
are included before folding. Reducing a norm to its values on the quotient
can also identify two genuine high-agreement messages with the same odd part.
The latter construction works at production length in the actual prime fields.
A positive companion theorem bounds each reduced-state fiber by two at quarter,
eighth and sixteenth rate. Counting the number of populated states remains open.

## 1. Setting and exact invariant

Let the field have characteristic other than two, let the domain be
$H=\mu_{2m}$, and put $D=\mu_m$. Choose one root $x_y$ of each $y\in D$.
For $k=2d$, write the unique received interpolant and a message as
$$
 u(X)=U(X^2)+XV(X^2),\qquad
 f(X)=E(X^2)+XO(X^2),
$$
where $\deg U,\deg V<m$ and $\deg E,\deg O<d$. A zero polynomial is
included in every degree space. Set
$$
 A=U-E,\quad B=V-O,\quad N=A^2-YB^2.
$$
Then the exact number of agreements is
$$
 a(f,u)=\#\{y\in D:N(y)=0\}
       +\#\{y\in D:N(y)=0, B(y)=0\}.                 \tag{1}
$$
Indeed $N(y)=(A(y)+x_yB(y))(A(y)-x_yB(y))$; both factors
vanish precisely when $A(y)=B(y)=0$. The Lean theorem
`corrected_fiber_score` proves the local equality, which sums to (1).
The older `Sweep_A40_EvenOddDescentIdentity` already proves the equivalent
local trichotomy. Equation (1) packages that fact in the state used here;
the scalar trichotomy itself is not a new result.

The admissibility information must also survive:
$$
 B\in V-\mathcal P_d,\qquad N+YB^2=A^2,qquad A\in U-\mathcal P_d,       \tag{2}
$$
where $\mathcal P_r$ denotes polynomials of degree below $r$.
These are polynomial equalities if the **full** $N$ is stored.
For fixed $B,N$, the only possible $A$ are $A_0,-A_0$.
If $U\notin\mathcal P_d$, at most one is admissible: two opposite choices
would imply $2U=E_1+E_2\in\mathcal P_d$. Lean proves both assertions in
`same_odd_norm_iff` and `same_odd_norm_injective`.

Thus a finite-field recurrence can sum over admissible pairs $(B,N)$,
with score (1) and multiplicity at most two, or one when $U$ has a high
even coefficient. This is an exact state description, **not a compression
bound**: it does not bound the number of admissible pairs. Since
$\deg N\le2m-1$, retaining the full norm can require $2m$ coefficient slots.

There is a useful alternative at the lower three rates. Store the polynomial
$B$ and only the values $\bar N:D\to F$. If
$$
                         3(d-1)<|D|,                         \tag{3}
$$
there are at most two compatible $E\in\mathcal P_d$, for every received
$U,V$ and every state. To prove this, take three candidates. At each $y$,
the three values $U(y)-E_i(y)$ have the same square, so at least two coincide.
Consequently
$$
 (E_1-E_2)(E_1-E_3)(E_2-E_3)
$$
vanishes on $D$. Its degree is at most $3(d-1)$; (3) forces it to vanish
identically, and hence two polynomials coincide. This is the kernel-checked
`quotient_state_triple_eq` and its counting form
`quotient_state_card_le_two`. It is a polynomial root-count argument, with no
finite-field transfer. Condition (3) holds at rates $1/4,1/8,1/16$.
At production half rate it does not hold.

For a finite field an explicit reduced-state recurrence is therefore
$$
 L_u(t)=\sum_{B\in V-\mathcal P_d}\ \sum_{\bar N:D\to F\ :\ s(\bar N,B)\ge t}
 \#\{E\in\mathcal P_d:(U(y)-E(y))^2=\bar N(y)+yB(y)^2\ \forall y\in D\},
                                                               \tag{4}
$$
where $s$ is (1). Each summand is at most two under (3).
The polynomial square compatibility in (4), including the common $U$ and
the whole $B$, is the testable corrected invariant. Iteration has to preserve
this compatibility rather than replace its solutions by a linear space.
No bound on the sum in (4) is asserted.

## 2. Linearization expands the relevant degree space

Define
$$
 \Delta_{U,V}(E,O)=(U-E)^2-Y(V-O)^2-(U^2-YV^2),
$$
and let $S_{U,V,d}$ be its linear span over all $E,O\in\mathcal P_d$.
This is also the translation space of the affine hull of the norms, since
the zero message is included. Polarization gives
$$
\begin{aligned}
 \Delta(E,0)+\Delta(-E,0)&=2E^2,\\
 \Delta(0,O)+\Delta(0,-O)&=-2YO^2,\\
 \Delta(E,0)-E^2&=-2UE,\\
 \Delta(0,O)+YO^2&=2YVO.
\end{aligned}                                                   \tag{5}
$$
Taking monomials in the first two lines shows, for **every** receiver,
$$
                         \mathcal P_{2d}\subseteq S_{U,V,d}.    \tag{6}
$$
Choose $U=Y^{2d}$ and $V=Y^{3d-1}$, with $d>0$. The last two lines of
(5) supply all monomials in the ranges $[2d,3d)$ and $[3d,4d)$.
Conversely, expanding $\Delta$ shows that its degree is below $4d$.
Hence the exact polynomial-envelope theorem is
$$
 S_{Y^{2d},Y^{3d-1},d}=\mathcal P_{4d}.                           \tag{7}
$$
`universal_degreeLT_le` and `separated_receiver_envelope_eq` prove (6)
and (7). The original receiver in (7) is $X^{4d}+X^{6d-1}$.
It has degree below $2m$ at each of the lower three sponsor rates.

Evaluation on any $m$ distinct nodes has rank $\min(r,m)$ on
$\mathcal P_r$, by polynomial root counting and interpolation. The Lean
theorems `half_rate_evaluation_top` and `quarter_rate_evaluation_top`
explicitly prove that the respective evaluated envelopes are the whole
quotient word space. At $n=2^{30}$, $m=536,870,912$:

| Original rate | Receiver used | Norm-envelope dimension on the quotient | Effective rate |
|---|---|---:|---:|
| $1/2$ | Every receiver | 536,870,912 | 1 |
| $1/4$ | $X^{4d}+X^{6d-1}$ | 536,870,912 | 1 |
| $1/8$ | $X^{4d}+X^{6d-1}$ | 268,435,456 | $1/2$ |
| $1/16$ | $X^{4d}+X^{6d-1}$ | 134,217,728 | $1/4$ |

This obstruction applies to an affine or linear envelope that contains the
norms of **all** messages. It does not prove that the norms of a large
high-agreement sublist have this span. A theorem restricting that sublist
before taking a span remains possible. These statements are independent of
field size and tolerance; they hold at both named primes and throughout the
BLS-to-$2^{256}$ prime regime. No named-prime budget is substituted for the
sponsor budget.

## 3. An alias that survives the agreement cutoff

Here is a field-uniform construction on $\mu_{2m}$, with $2\le d\le m/2$.
It gives two messages, not an over-budget list. Choose
$$
 J\subseteq T\subseteq D,\qquad |T|=d-1,\quad |J|=b,\quad 0\le b\le d-2.
$$
Let $L_S$ denote the monic locator of $S$, and put
$$
 Q=L_T,\quad P=L_{D\setminus T}L_J,\quad U=(P+Q)/2.
$$
Then
$$
 PQ=(Y^m-1)L_J,\quad \deg P=m-d+1+b<m,\quad \deg Q=d-1.
$$
Interpolate $V$ of degree below $m$ from
$$
                       V(y)=U(y)/x_y.
$$
Use the received word $u(X)=U(X^2)+XV(X^2)$ and the two messages
$f_0=0$, $f_1=Q(X^2)$. Both messages have degree below $2d$, both have
odd part zero, and their full residual norms satisfy
$$
              N_0-N_1=PQ=(Y^m-1)L_J\ne0.                       \tag{8}
$$
Nevertheless $N_0(y)=N_1(y)=0$ at **every** quotient node.
Outside $J$ exactly one of $P(y),Q(y)$ vanishes, so $U(y)\ne0$ and
$V(y)\ne0$. On $J$ both vanish. Formula (1) therefore gives exactly
$m+b$ agreements for both messages. Also $\deg U=m-d+1+b\ge d+1$,
so the full-norm injectivity theorem applies: replacing the full norm by
its quotient values is precisely what loses injectivity here.

`norm_alias_difference`, `norm_alias_at_root`, and `norm_alias_full_ne`
verify the algebraic claims underlying (8) for arbitrary polynomials over
any field of characteristic other than two. The local agreement counts are also checked by `alias_pair_scores`.
The locator construction, interpolation and production specialization in this paragraph are a written
proof, independently checked at finite length by the replay program.

The construction uses the following half-rate predecessor tests.

| Field | List ceiling used | Required agreements one error earlier | $b$ |
|---|---:|---:|---:|
| First named prime | 494,925,579 | 578,816,246 | 41,945,334 |
| Second named prime | 494,927,053 | 578,814,772 | 41,943,860 |
| BLS scalar prime | 524,287,870 | 549,453,955 | 12,583,043 |

Every $b$ satisfies $b\le d-2$ at $d=2^{28}$.
The named values are taken from
[full-prize-review.md](full-prize-review.md#specific-domain-bounds).
The BLS value uses the written [pole-palette ceiling](pole-palette.md). At all the listed lower-rate ceilings the predecessor requires
fewer than $m$ agreements, so $b=0$ already supplies two qualifying messages.
The replay checks those twelve parameter comparisons exactly. The comparisons
do not verify the cited ceiling constructions again or establish their optimality.

The two named budgets are $2^{30}$ and $2^{31}$. The BLS budget is
154095187621958656428822154526901524485. A two-message alias violates none
of them. It refutes injectivity of the *reduced* state even after the
agreement filter, and shows that the factor two in (3) can actually occur
for qualifying messages at the three lower rates.

## 4. Verification and remaining step

Run from the repository root:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DyadicNormEnvelopeBarrier.lean
python3 -B scripts/probes/probe_dyadic_norm_envelope.py
```

The Lean module prints the axioms of every headline theorem. They use only
`propext`, `Classical.choice`, and `Quot.sound`.
The standalone Python program uses only exact integer arithmetic and the
standard library. It checks:

- 360 sparse message norm differences at length 64 in the actual first
  named, second named and BLS fields, using independent multiplication
  of $R(X)R(-X)$, and coefficient/evaluation ranks at all four rates;
- all 250,563 messages in three controls over $\mathbb F_{17}$ at lengths
  eight and sixteen,
  comparing direct agreement histograms with the corrected state and its
  full-state multiplicities, including a high-even-part quarter-rate state
  with exactly two compatible messages after norm reduction;
- 21 alias constructions at length 64 in the actual three fields, including
  exact degrees, both full residual polynomials, equal quotient norms,
  equal odd parts and exact agreement counts;
- the twelve production parameter comparisons above.

The finite controls check implementations; the production claims come from
the identities and written construction, not extrapolation. No large-list
upper bound follows. In particular no MCA safety is inferred from this list
state. The next substantive step is to bound the number of compatible
states in (4), using a common received word across the whole list, while
retaining the quadratic equations. Linearizing that state before restricting
the high-agreement family encounters (6)–(7).
