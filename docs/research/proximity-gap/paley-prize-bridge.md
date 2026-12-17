# What the Paley lane can deliver for the prize

Lane 12 of the 2026-12-16 swarm, written 2026-12-17. This note answers the first question of the
lane brief: which Paley statement, with which parameters and quantifiers, would imply which list
or MCA bound in the sponsor regime, and by what proved chain.

**Answer.** In the sponsor regime (`B` up to `2^128`) no chain exists in the repository, and none
of the three possible shapes of such a chain can be completed with the Paley estimates on record.
In the linear regime there is exactly one chain shape, and it does not use a discrepancy bound:
the binary character test for punctured four-head lists (section 6) decides a P1 benchmark
endpoint if a statement about **ranks over `F_2`** of the Paley matrix with marked diagonal
corrections can be proved. The reasons are stated below as three
propositions with proofs [P] and a computation [C]. They are statements about proof routes, not
about the truth of the prize thresholds. If both the Paley conjecture and the prize answer are
true, then one implies the other vacuously; the claim here is that no *argument* passes from the
first to the second, and why.

Notation follows [grand-challenge-theory.md](grand-challenge-theory.md): `n = 2^30`,
`G = mu_n` in `F_q`, `k = rho n`, `N = n - k`, `e` errors, `r = N - e` agreements beyond `k`,
budget `B = floor(q / 2^128)`, sponsor primes `2^254 <= q < 2^256` (the windows are stated for
`P_BLS <= p < 2^256`; `P_BLS > 2^254`).

## 1. Classification of every Paley-to-Reed-Solomon link on record

| Note | What is related | Direction | Code and domain | Agreement | Moves an endpoint? |
|---|---|---|---|---|---|
| [labeled-row-decoding](paley-labeled-row-decoding.md) | Paley conjecture and list bound for the binary code of translates of `chi` | equivalence | binary, not RS | near relative radius 1/2 | no |
| [folded-list](paley-folded-list.md), [transversal-lists](paley-transversal-lists.md) | Paley rows realised as scalar RS lists | RS list bound on those grids implies Paley | RS on integer-interval grids, not `mu_n` | exactly `k + 1` | no |
| [integral-rs](paley-integral-rs.md) | Paley conjecture and concentration of integer lifts | equivalence | half-rate RS on the whole projective line, length `p + 1` | not a list statement | no |
| [translate-rs-incidence](paley-translate-rs-incidence.md) | how many Legendre translates an RS code approximates | Weil bound to an incidence count | RS words as approximants of `chi`-words | `eta m` errors | no |
| [locator-exchange](paley-locator-exchange.md) | Paley operator norm on the labels `L_S(z)` of list and MCA families | Paley bound to a count of distinct labels | RS on `mu_h`, `h >= p^{1/6 + eps}` | `k + 1` (list), `k + 2` (MCA) | no; the PROGRESS entry of 2026-12-12 says so |
| [production-spectrum](paley-production-spectrum.md) | operator norm of `chi(g^i - g^j)` on the two production subgroups | computation | `mu_{2^30}` at the production primes | none | no |
| [four-fiber-quadratic-characters](four-fiber-quadratic-characters.md), [dyadic-character-smith](dyadic-character-smith.md) | a punctured four-head list on `mu_n` forces a balanced solution of an affine `F_2` system whose matrix is the Paley matrix `[s - u]` plus diagonal terms | MCA configuration implies the `F_2` system; so "no balanced solution" implies an MCA bound | RS on `mu_{2^30}` at P1 | `e = h + 1`, rate 1/2, budget `n` (linear regime) | it would decide the P1 half-rate successor (section 6) |
| pole-spectrum, geometric-adaptive, geometric-gram, translated-unions, two-orientations and the other December notes | Paley discrepancy on structured or adaptive sets | Paley only | none | none | no |

Apart from the four-fiber row, every link that involves a Reed-Solomon code either goes
**from** a list bound **to** Paley, or concerns a code that is not `RS[F_q, mu_n, k]`, or works
at `k + 1` or `k + 2` agreements. The four-fiber row is in the linear regime and uses the Paley
matrix over `F_2`, not its real operator norm. The
sponsor windows sit at `r / n` between 0.004 and 0.20 (table in section 3), so `r` is between
4 million and 215 million. No Paley estimate on record is used at any agreement `k + r` with
`r > 2`.

## 2. Proposition A: the window floors do not depend on the field at rational centres

**Statement [P, from in-tree results].** Let `2^254 <= q < 2^256`, `n = 2^30`. At every rational
centre (the `b = 0` centres of grand-challenge-theory section 2, which include every known
over-budget list on a smooth domain) and every agreement `k + r` with
`r / n > log2(2n) / (2 log2 q)`, the list equals the characteristic-zero list. The threshold is at
most `31/508 = 0.06102`.

This is the norm-descent theorem of
[grand-challenge-theory section 5.2](grand-challenge-theory.md) (`LowDegreeCenterListRigidity`),
evaluated at the sponsor primes. The [probe](../../../scripts/probes/probe_paley_prize_bridge.py)
prints `r/n` at both ends of every window:

| Rate | `r/n` at the list floor | `r/n` at the ceiling | floor inside the descent band? |
|---|---|---|---|
| 1/2 | 0.17932 | 0.01172 | yes |
| 1/4 | 0.20003 | 0.00781 | yes |
| 1/8 | 0.17339 | 0.00781 | yes |
| 1/16 | 0.13660 | 0.00391 | yes |

**Consequence.** Near every list floor, the lists at rational centres are characteristic-zero
objects and contain no arithmetic of `F_q` at all, quadratic character included. What keeps the
floors where they are is the absence of an inverse theorem (Step A of the proof programme: an
over-budget list must come from a rational centre). Step A is a statement about rational
functions agreeing with a received word. It is not a character-sum statement, and no Paley
estimate bears on it. Field arithmetic can matter at rational centres only in the band
`2/log2 q <= r/n <= 0.061` (from about 0.0079 up), which lies in the upper part of each window,
next to the ceilings.

## 3. Proposition B: at rational centres the list is a fibre count with additive phases only

**Statement [P].** Let `char F_q > r` and `a = k + r <= n`. For `c in F_q^r` let
`U_c(X) = X^a + c_1 X^{a-1} + ... + c_r X^{a-r}` and `u_c = U_c` on `G`. The codewords with
exactly `a` agreements with `u_c` are in bijection with
```
  Fib(c) = { S subset G : |S| = a, (-1)^j e_j(S) = c_j for 1 <= j <= r } .
```
*Proof.* If `f` has degree below `k` and agrees with `u_c` on `S`, `|S| = a`, then `U_c - f` is
monic of degree `a` and vanishes on `S`, so it equals `Z_S = prod_{x in S}(X - x)`. Its
coefficients in degrees `a - 1, ..., a - r` are those of `U_c` because `deg f < k = a - r`.
Conversely, for `S in Fib(c)` the polynomial `f = U_c - Z_S` has degree below `k`. Distinct `S`
give distinct `f`. []

By Newton's identities (`char > r`) the condition is a prescription of the power sums
`p_1(S), ..., p_r(S)`. Writing `psi` for a nontrivial additive character and
`g_lambda(X) = sum_j lambda_j X^j`,
```
  |Fib(c)| = q^{-r} sum_{lambda in F_q^r} psi(-lambda.c') E(lambda),
  E(lambda) = sum_{|S| = a} prod_{x in S} psi(g_lambda(x)),
```
with `c'` the power-sum vector of `c`. Only additive characters of polynomial phases of degree at
most `r` on `G` appear. The quadratic multiplicative character does not occur; it could only be
introduced by expanding `psi` into Gauss sums, which brings in every multiplicative character of
`F_q^*` with equal weight.

**Parseval obstruction [P + C].** Put `C = binom(n, a)`. Since `sum_c |Fib(c)| = C` and
`sum_c |Fib(c)|^2 >= C`, Parseval on `F_q^r` gives, whenever `C <= q^r`,
```
  mean over lambda != 0 of |E(lambda)|^2  >=  (q^r C - C^2) / (q^r - 1)  >=  C (1 - C / q^r) .
```
At every window end `C < q^r`, with `log2 q^r - log2 C` at least `6.8 * 10^8` (probe, using
`q >= 2^254`). Hence
some nonzero `lambda` has `|E(lambda)| >= 2^{1.89 * 10^8}` (rate 1/16 ceiling) and up to
`2^{5.37 * 10^8}` (rate 1/2 ceiling), against the budget `2^128`. Any argument of the form
"list size <= main term + max over nonzero lambda of |E(lambda)|" is vacuous by more than
`10^8` bits at every window end. The main term `C / q^r` is below `2^{-6.8 * 10^8}`. So the list
size is the signed sum `q^{-r} sum_{lambda != 0} psi(-lambda.c') E(lambda)` in full: a
sign-sensitive bound for this family is the same statement as the list bound itself. This is
the concrete form, for the only known over-budget family, of the syndrome Parseval fact in
no-go item A16.

The probe checks the Parseval identity `sum_lambda |E|^2 = q^r sum_c |Fib(c)|^2` and the mean
inequality exactly on six small cases (`p` in 17, 41, 97, 113, 193; `n` in 8, 16) and prints the
sponsor-scale logarithms.

## 4. Proposition C: scale

Every subset of `G` has size at most `n = q^{30/log2 q} <= q^{0.1182}` at sponsor primes. Every
unconditional Paley estimate on record needs one side of size at least `p^{1/6 + eps}`
([locator-exchange](paley-locator-exchange.md), [two-orientations](paley-two-orientations.md)),
`p^{3/16 + gamma}` ([fixed-triangles](paley-fixed-triangles.md)), `p^{5/16 + eps}`
([ratio-compression](paley-ratio-compression.md)) or more. None of them applies to a pair of
subsets of the domain, or of any affine image of it. Families of polynomial size in `p` exist only
as derived labels (for example the values `L_S(z)` of locators at a point off the domain); the
only on-record use of such labels counts distinct values and leaves every interval unchanged.

All on-record Paley estimates are moreover asymptotic, of the form "for some
`delta(eps) > 0` and all sufficiently large `p`". Without explicit constants they imply no
inequality at a fixed prime, so even a chain of the right shape would need effective versions.

## 5. What this leaves for the lane

The three possible shapes of a chain are blocked as follows.

1. *Paley bound on subsets of the domain, then a list or MCA bound.* Blocked by scale
   (Proposition C) and by the fact that the window floors are characteristic-zero statements at
   rational centres (Proposition A).
2. *Character-sum expansion of a list count, then a bound on the coefficients.* The expansion has
   additive phases of degree up to `r` (Proposition B), and any uniform bound on the coefficients
   is false by Parseval by more than `10^8` bits.
3. *List bound for a special code, then Paley.* This is the direction of every existing link
   (section 1) and goes the wrong way.

So the Paley / geometric-progression programme cannot move a sponsor-regime endpoint as it
stands. Section 6 records the one linear-regime chain. The open December items (exceptional generators in the adaptive-row theorem, the upper
bound in the identity comparison, exponents between `p^{1/5}` and `p^{1/4}`) remain legitimate
questions about the prime-field Paley conjecture, but closing them would not change any prize
interval. The lane is redirected to direction (c) of the brief: sign-sensitive statistics of
agreement sets of actual lists, tested on exact small instances, in the band
`0.008 <= r/n <= 0.061` where field arithmetic can matter at rational centres, and at generic
centres where Step A is open. Progress on that redirection is recorded in the
[lane log](swarm-2026-12-16-paley.md).

## 6. The linear-regime chain: the four-fiber test is a 2-descent

At the first named prime, the P1 half-rate MCA successor (`n = 2^30 = 4h`, `e = h + 1`, budget
`n`) fails exactly when a punctured list of four polynomials of degree at most `2h - 2` exists
on `H \ {a}` ([first-prime-punctured-four-list.md](first-prime-punctured-four-list.md); Lean for
the equivalence, written for the reduction to a prescribed puncture). Such a list forces, for its
marking (the eight exceptional sites), a balanced solution of two affine systems over `F_2`
whose matrix on the ordinary sites is
```
  [ P + diag(delta)   diag(rho)          ]
  [ diag(sigma)       P + diag(delta')   ] ,     P_{s,u} = [s - u]  (zero diagonal),
```
with `[.]` the quadratic character in additive notation
([four-fiber-quadratic-characters.md](four-fiber-quadratic-characters.md)). The pure circulant `P`
has rank `n - 6` at both named primes [L] ([dyadic-character-smith.md](dyadic-character-smith.md)).
The marked systems are open.

Two observations place this test.

- *It is the 2-descent of the elliptic surface* `E: Y^2 = Z(Z - D)(Z - DR)` of
  [four-fiber-elliptic-height.md](four-fiber-elliptic-height.md). For a curve with full
  2-torsion `Y^2 = Z(Z - e_1)(Z - e_2)` the 2-descent map sends a section `P` to the square
  classes of `(Z(P), Z(P) - e_1)`. With `Z(P) = DF` and `e_1 = D` these are `(DF, D(F - 1))`,
  whose odd-valuation supports are exactly the vectors `x, y` of the test, and the displayed
  equations are the local conditions at the ordinary sites (fibres of type `I_0^*`). The Paley
  matrix is the Redei-type matrix of quadratic symbols between bad places. Consequently the
  `F_2`-corank of the homogeneous marked system, plus a constant for the eight exceptional
  places, the place at infinity and the constant square classes, bounds the 2-Selmer rank of
  `E` over `F_p(X)`, hence its Mordell-Weil rank. [P, by the standard identification; the record's
  derivation of the equations is the local computation.]
- *The diagonal terms are themselves Paley rows.* Using `prod_{u in H, u != s}(s - u) = n/s`,
  at the first prime (where `H` consists of squares) `delta_s` is a constant plus the sum of
  `[s - u]` over the six exceptional sites other than `a, d`; `rho_s` is a constant plus the
  four rows at `a, b, c, d`; and `sigma_s` is a constant plus the four rows at `a, d, e, f`
  (the roots of `R - 1` are `e, f`). So the whole system is the circulant `P` plus diagonal
  matrices built from at most eight shifted copies of its own first row.

What this chain needs is therefore an `F_2`-algebraic statement: for every admissible marking,
the affine systems have no solution in which the four colours occur exactly `h - 2` times each.
A real-valued Paley discrepancy bound does not bear on it. This is the single strongest missing
estimate that the Paley lane can name, and it concerns a benchmark (linear-regime) endpoint, not
the sponsor windows.

## Reproduction

`python3 scripts/probes/probe_paley_prize_bridge.py` (under one second) prints the tables of
sections 2 to 4 and runs the six exact Parseval checks.
