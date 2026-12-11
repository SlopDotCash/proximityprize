# Transfer wall: separating inputs

Assigned question: find an input that separates `d = n/4` from `d = n/4 - 2` and `d = n/4 - 1`
for split pencils with three full fibres on `mu_n` in `F_p` (`n = 2^30`, `p = P1` or `P2`), and
invent and test arguments built on it. Directions explored: (a) squaring `x -> x^2` with
`x -> -x` and even/odd parts; (b) identity (I1) with 2-adic valuations; (c) the exact primes
(`v_2(P1 - 1) = 36`, `v_2(P2 - 1) = 30`); (d) other inputs.

Labels: **KERNEL-CHECKED** (the `lean-check.sh` wrapper printed OK on the final file),
**WRITTEN PROOF**, **COMPUTED** (exact computation by a saved script), **CONDITIONAL** (on a
named hypothesis), **CONJECTURED**, **REFUTED**.

Scripts and outputs: `scripts/probes/transfer_separating_inputs/`. Lean:
`ArkLib/Research/ProximityGap/Frontier/TransferParityReduction.lean`.

## Referee corrections (2026-11-29)

An independent referee confirmed the Lean module (wrapper OK, standard axioms, statements as
claimed, hypotheses not vacuous), every saved computation and the written proofs A1–A3, B1–B3,
C0.1–C0.4 and C1–C3. It corrected the following, which take precedence over the text below.

- **F1. No new bounds.** In-tree `FirstPrimeQuarterPencilReview.successor_failure` already
  kernel-checks that 447,392,428 errors is safe exactly when H_q holds, and the half-rate
  four-list likewise needs the degree-`2^28 - 1` pencils. The parity hypotheses imply H_q (and
  H_h), so they are a *stronger* sufficient hypothesis for known equivalences, not a new bound.
  No endpoint moves.
- **F2. The root-count form is off by one at the H_q shape.** At `d = 2^28 - 2`, "more than
  (2/3)|A|" gives 178,956,970 and "at least |A|/3" gives 89,478,485, which misses
  `PL*(89,478,484)`. Level `2^29` has the same off-by-one. The form is exact only for H_h, and
  "this uses `m - 1 < (2/3) d`" is false in all three instances.
- **F3. Pigeonhole reaches further.** In-tree `TernaryLocatorCollision.first_count`
  (five-dyadic-centres.md) refutes one-parity `PL(s)` for `s <= 2,692,786` at `P1`, level `2^30`
  (2,675,850 at `P2`) and `s <= 1,346,393` at level `2^29`, about `0.0025 n`.
- **F4. Not pencil-free, and the model fit is overstated.** `PLone` is stated for all support
  sizes; its `|A| = |T|` instances are three-full-fibre pencils with a fibre in one parity class,
  so it constrains pencils of every degree from `s` to `n/3`. Restricting the hypotheses to
  `|A| = d` would be the cleaner statement. At the top multiplicity the random-value model fails
  on this report's own data (ratios 1.18 to 2.95, and about 167 at `(32,4,10177)`).
- **F5.** Conjecture U is untested by the small analogues: every tested instance is vacuous.
- **F6.** The characteristic-0 Theorem R and C0.1/C0.3 largely restate the in-tree argument of
  [dyadic-three-fiber-descent.md](../dyadic-three-fiber-descent.md). New here are the counting
  shortcut `3(d - 2) > N/2`, C0.2, C0.4 and the Lean formalisation.
- **F7. Nits.**
  - The module has 649 lines.
  - "The only identity that survives squaring" is overstated; A1, the span lemma and the Omega
    bound also survive.
  - The in-tree norm exponent is `(2d+1)N/2`.
  - The implications, not the hypotheses, hold at every prime with `2^30 | p - 1`.
  - `run_batch.sh` omits one input of `pl_heuristic.out`.
  - The large census `census_32_6.jsonl` is stored gzipped, and `accident_symmetry.py` reads
    either form.

## 0. Verdict

**Outcome: the transfer theorem is not proved. Its production cases are reduced to a parity
statement about a single locator ratio at one prime. That statement sits about 12 times above the
counting threshold, and pigeonhole refutes it only far below the threshold.**

1. **(a) Squaring separates nothing; REFUTED as an input.**
   - What survives of the pencil under `x -> x^2` is one identity, valid in every commutative
     ring: the norms satisfy the Heron relation up to the square of the antipodal
     cross-Wronskian. KERNEL-CHECKED: `heron`.
   - For pencils unramified at 0 and infinity, the squared fibres carry no power-sum congruence
     at all. By Lemma R1, the first squared moment equals `e_inf g_0^2`, which is nonzero.
     WRITTEN PROOF.
   - So the in-tree norm descent has no input for unramified pencils, and the remaining content
     holds for every certificate.
2. **(b) (I1) with 2-adic valuations is characteristic 0 only; REFUTED as an F_p input.**
   - In characteristic 0, the valuation of (I1) at the prime above 2 is exactly the
     "place above 2" identity: `V(x) = sum_C 2^{v_2(x-c)} - sum_B 2^{v_2(x-b)}` is constant
     on `A`. WRITTEN PROOF.
   - In `F_p` the only analogue is a 2-power residue character. Applied to (I1), it returns the
     character of the pencil relation itself, so it adds no information. WRITTEN PROOF.
   - The characteristic-0 identity fails on all 8 certificates, and on 3811 of the 3812
     accidental classes at `(32, 6, 97/193)`. COMPUTED.
3. **(c) The exact primes give no separation; REFUTED as an input on its own.**
   - `v_2(p - 1)` enters the pencil conditions only through 2-power residue characters of
     elements of `mu_n`. In the pencil conditions those characters cancel, because `|A| = |B|`.
     WRITTEN PROOF.
   - For `P2`, the 2-part of the pencil condition is an `n`-th power residue condition. By
     Hilbert reciprocity it is a 2-adic Hilbert-symbol condition on a generator of the prime.
     WRITTEN PROOF.
   - Certificates exist both with `v_2(p - 1) = log_2 n` and with `v_2(p - 1) > log_2 n`. At
     `(32, 5)`, over all 40 primes `p = 1 mod 32` below 5000, the accident counts show no
     systematic dependence on `v_2(p - 1)` (section 6.3). COMPUTED.
4. **(d) New: a reduction of the production cases to a one-ratio parity statement.**
   - **Theorem R (KERNEL-CHECKED, CONDITIONAL on PL).** Let `m = floor(n/6) + 1` and
     `k = d + 1 - m`. Assume:
     - `PL(m)`: any ratio of two disjoint equal-size locators that is constant on `m` points of
       one parity class forces both supports to be antipodally symmetric on the other class;
     - `PL*(k)`: `k` such points in each class force global antipodal symmetry.

     Then every three-full-fibre pencil of degree `d` on `mu_n` is an `x^2`-pullback. No pencil
     structure is assumed in the hypotheses.
   - At production, both conclusions are KERNEL-CHECKED as `quarter_successor_excluded` and
     `half_degree_excluded`. They are stated over an abstract domain; instantiating it with
     `mu_{2^30}` is immediate (section 5.1):
     - **H_q** follows from `PL(178,956,971)` and `PL*(89,478,484)` on `mu_{2^30}`, together
       with `PL(89,478,486)` and `PL*(44,739,242)` on `mu_{2^29}`;
     - **no three-full-fibre pencil of degree `2^28 - 1` exists**, hence H_h, from
       `PL(178,956,971)` and `PL*(89,478,485)` on `mu_{2^30}`.
   - These hypotheses hold in characteristic 0, by the in-tree three-centre lemma.
   - In `F_p`, pigeonhole refutes them only up to about 2.55 million test points. The counting
     heuristic makes them true from about 14.2 million (level `2^30`) and 7.1 million (level
     `2^29`). Both required sizes are about 10 to 12.6 times larger than that. The expected
     number of counterexamples is `2^{-1.27e10}` or smaller.
   - Restricted to ratios that come from pencils, the hypotheses are equivalent to H_q itself
     (they hold vacuously if there is no pencil). The content of Theorem R is that the general
     one-ratio statements suffice. They are not pencil-free (referee correction F4).
5. **(d) Characteristic-0 corollary (WRITTEN PROOF, from the in-tree three-centre lemma).**
   - Every complex pencil of degree `d >= 5` on `mu_N` with `3(d - 2) > N/2` is an
     `x^2`-pullback.
   - Every degree-`N/4` pencil (`N >= 16`) is a pullback of a degree-4 pencil on `mu_16`.
   - Both production shapes are excluded for `N >= 128` by the three-centre lemma alone. The
     two-frequency lemma and the base degrees are not needed.
   - This answers the referee's falsification test for option 4(b): there is no primitive
     degree-8 pencil on `mu_32` in characteristic 0 (WRITTEN PROOF; confirmed by an exhaustive
     characteristic-0 census at `(32, 8)`, section 6.4).
6. **New certificates (COMPUTED, verified standalone).**
   - At the production shape `d = n/4 - 2`, non-pullback `F_p` pencils exist at `(32, 6, 1153)`,
     above `n^2` (`log p / log n = 2.03`). The published certificates at such degrees stopped at
     1.69.
   - Every accident found at `577 <= p <= 1153` belongs to one of two symmetric families: a
     reflection fixing all fibres, or a reflection swapping two fibres.
   - At `(32, 4, 10177)` (`log p / log n = 2.66`) there is a pencil with a whole fibre in one
     parity class: a `PL(4)` counterexample.
   - So a hypothesis of the form `p > n^C`, with `C` around 2 and no lower bound on `n`, cannot
     replace `PL`. As the verdict notes, small certificates do not constrain statements
     restricted to large `n`.

**What would finish the job:** a proof, at one prime of about 158 bits, of `PL` with about
`n/6` test points and `PL*` with about `n/12` per class (or of the single statement `PL` with
`n/12`), for ratios of two degree-`d` locators on `mu_{2^30}` and on `mu_{2^29}`. In
characteristic 0 this comes from one fact: under the automorphism `zeta -> -zeta`, the conjugate
ratio `R^sigma` is constant on the test set whenever `R` is. No `F_p` substitute for that fact is
known (section 5.4).

### Candidate lemmas at a glance

| # | Candidate | Input | Status | Where |
|---|---|---|---|---|
| a1 | Even/odd parts of the three locators form two pencils with the same coefficients | characteristic-free | WRITTEN PROOF (trivial) | 2 |
| a2 | What survives `x -> x^2`: the Heron identity up to `alpha^2 beta^2 Y Omega_1^2` | characteristic-free | KERNEL-CHECKED (`heron`) | 2 |
| a3 | Unramified pencils give the squaring descent no power-sum congruence | characteristic-free with R1 | WRITTEN PROOF | 2 |
| a4 | At most `d - 1` same-fibre antipodal pairs unless the pencil is a pullback | characteristic-free | true (identities report); vacuous for separation (certificates: 0 to 8) | 2 |
| b1 | 2-adic valuation of (I1) in characteristic 0 is the place-above-2 identity | characteristic 0 | WRITTEN PROOF | 3 |
| b2 | 2-power residue characters of (I1) are the characters of the pencil relation | `F_p` | WRITTEN PROOF | 3 |
| b3 | "Every `F_p`-pencil satisfies the place-above-2 identity" | `F_p` | REFUTED (8 of 8 certificates; 3811 of 3812 accidents) | 3, 6.1 |
| c1 | `v_2(p - 1)` cancels from every residue condition of a pencil | `F_p` | WRITTEN PROOF | 4 |
| c2 | The 2-part of the pencil condition is a 2-adic Hilbert-symbol condition on a generator of `P` | `F_p` | WRITTEN PROOF (Hilbert reciprocity; `h` odd) | 4 |
| c3 | "Accidents depend on `v_2(p - 1)`", or "the dichotomy holds when `v_2(p - 1) = nu`" (or `> nu`) | `F_p` | REFUTED (certificates on both sides; 40-prime statistics) | 1, 6.3 |
| d1 | Theorem R: `PL(m)` and `PL*(k)` with `m + k = d + 1` and `3m > n/2` imply an `x^2`-pullback | `F_p`, conditional | KERNEL-CHECKED | 5.1 |
| d2 | Production: the named `PL` statements imply H_q, and no degree-`(2^28 - 1)` pencil (hence H_h) | conditional | KERNEL-CHECKED | 5.1, 7 |
| d3 | `PL(s)` for small `s` | `F_p` | REFUTED for `s <= 2,548,438` (`2^30`) and `s <= 1,274,219` (`2^29`) by pigeonhole | 5.2 |
| d4 | `PL(s)` and `PL*(s/2)` for `s >= 3n/log_2 p + 3` (Conjecture U) | `F_p` | CONJECTURED (union bound; small analogues) | 5.2, 6.2, 7 |
| d5 | Characteristic 0: `3(d-2) > N/2` implies a pullback; degree `N/4` comes from `mu_16`; no primitive degree-8 pencil on `mu_32` | characteristic 0 | WRITTEN PROOF (from the in-tree three-centre lemma); the `(32, 8)` case also COMPUTED | 5.3, 6.4 |
| d6 | "`p > n^C` implies the dichotomy" (respectively `PL(4)`) | `F_p` | REFUTED for `C <= 2.03` at the production shape `(32, 6)` with new certificates at `p = 1153`, and for `C <= 2.2` at `n = 16` (respectively `C <= 2.66` at `n = 32`) | 5.5, 6.1, 6.2 |

## 1. Setting, and the test every candidate must pass

`p` prime, `n = 2^nu`, `n | p - 1`, `G = mu_n = <g>` in `F_p`; exponent `i` stands for `g^i`. A
*pencil of degree `d`* is a triple of pairwise disjoint `d`-subsets `A, B, C` of `G` whose monic
locators are dependent: `Z_C = alpha Z_A + beta Z_B` with `alpha + beta = 1` and `alpha, beta` nonzero.
Write `phi = Z_A/Z_B`; it takes the values `0`, `infinity` and `lambda = -beta/alpha` on `A`, `B`
and `C`. Put `D = G \ (A u B u C)`. The *parity class* of `g^i` is `i mod 2`, so the even class is
`mu_{n/2}`. Antipodal symmetry means `x -> -x`, that is, `i -> i + n/2`; it preserves both classes.

Production shapes:
* `d = 2^28 - 2` at `n = 2^30` (the P1 rate-1/4 successor, hypothesis H_q). It is reduced to
  `d' = 2^27 - 1` at `n' = 2^29` by one antipodal descent.
* `d = 2^28 - 1` at `n = 2^30` (each of the two P1 rate-1/2 pencils, hypothesis H_h).

The characteristic-0 classification needs only an antipodal dichotomy at these shapes (see
section 5.3).

A true lemma about all `F_p`-pencils must hold for the eight certificates of the identities
report. COMPUTED by `certificates_invariants.py`:

| `(n, d, p)` | `v_2(p-1) - nu` | `log p / log n` | parity (even, odd) of `A, B, C` | same-fibre antipodal pairs (bound `d - 1`) | char-0 2-adic identity |
|---|---|---|---|---|---|
| (64, 11, 193) | 0 | 1.27 | (7,4) (7,4) (7,4) | 2 (10) | fails |
| (64, 11, 257) | 2 | 1.33 | (4,7) (4,7) (7,4) | 4 (10) | fails |
| (64, 11, 449) | 0 | 1.47 | (4,7) (4,7) (5,6) | 2 (10) | fails |
| (64, 14, 193) | 0 | 1.27 | (7,7) (7,7) (8,6) | 8 (13) | fails |
| (32, 7, 193) | 1 | 1.52 | (4,3) (4,3) (2,5) | 2 (6) | fails |
| (32, 7, 257) | 3 | 1.60 | (7,0) (2,5) (2,5) | 1 (6) | fails |
| (32, 7, 353) | 0 | 1.69 | (5,2) (4,3) (4,3) | 0 (6) | fails |
| (32, 6, 97) | 0 | 1.32 | (3,3) (3,3) (4,2) | 1 (5) | fails |

All eight certificates are Case I and unramified (`e_0 = e_inf = 1`). Two consequences:
* `v_2(p - 1) - nu` takes the values 0, 1, 2 and 3, so no lemma conditioned on `v_2(p - 1)` alone
  can hold at `n <= 64`.
* `log p / log n < 1.7` throughout. But the census of section 6.1 finds four new certificates at
  the production shape `d = n/4 - 2` with `p > n^2`, at `(32, 6, 1153)`, where
  `log p / log n = 2.03`. So lemmas conditioned on `p > n^2` fail at a production shape too.
  Accidents with `p > n^2` also exist at smaller degrees: `(16, 3, 449)`, `(16, 4, 337)`,
  `(32, 4, 10177)`, and `(32, 5, p)` up to `p = 4801`.

## 2. (a) Squaring, antipodes and even/odd parts

Write `Z_S(X) = E_S(X^2) + X O_S(X^2)` and `N_S(X^2) = Z_S(X) Z_S(-X)`. Then
`N_S(Y) = (-1)^d prod_{s in S} (Y - s^2)`, whose roots are the squared fibre with multiplicity two
at each antipodal pair inside `S`. Put `Omega(X) = Z_A(X) Z_B(-X) - Z_A(-X) Z_B(X) = X Omega_1(X^2)`,
with `deg Omega_1 <= d - 1`.

**Lemma A1 (even/odd pencils; WRITTEN PROOF).** `Z_C = alpha Z_A + beta Z_B` holds if and only if
both `E_C = alpha E_A + beta E_B` and `O_C = alpha O_A + beta O_B` hold. The roots of `E_S` and
`O_S` in `mu_{n/2}` include the squares of the antipodal pairs contained in `S`. None of them is
the square of a pair that meets `S` in exactly one point. *Proof.* Compare even and odd
coefficients. If `x, -x` are both in `S`, then `E_S(x^2) = (Z_S(x) + Z_S(-x))/2 = 0`, and similarly
for `O_S`. If `x` is in `S` and `-x` is not, then `E_S(x^2) = Z_S(-x)/2` is nonzero. Pairs disjoint
from `S` can give further roots. QED.

**Lemma A2 (what survives squaring; KERNEL-CHECKED as `heron`).** Let `H(a,b,c) = (c-a-b)^2 - 4ab`
be the Heron form. Then

  `H(alpha^2 N_A, beta^2 N_B, N_C) = alpha^2 beta^2 Y Omega_1(Y)^2`

as polynomials in `Y = X^2`. *Proof.* Put `a = Z_A(X)`, `a' = Z_A(-X)` and so on. Then
`c c' - alpha^2 a a' - beta^2 b b' = alpha beta (a b' + a' b)`, so
`H = alpha^2 beta^2 ((ab' + a'b)^2 - 4 a a' b b') = alpha^2 beta^2 (ab' - a'b)^2`. This is a
ring identity, proved in Lean by `ring`. QED.

The `Y^{2d-1}` coefficient of A2 is `alpha p_2(A) + beta p_2(B) - p_2(C) = alpha beta (p_1(A) - p_1(B))^2`.
This is Lemma R1 of the verdict at `j = 2 e_inf` with `e_inf = 1`. Lower coefficients give the
Newton relations among the squared fibres, and nothing beyond them.

**Lemma A3 (no linear input after squaring; WRITTEN PROOF from R1).** Let `s(S)` be the squared
multiset. Then `p_j(s(S)) = p_{2j}(S)`. The coefficients of `Z_A, Z_B, Z_C` agree in degrees
`d-1, ..., d-e_inf+1` (in-tree `SplitFiberNewton`). So the unweighted equalities
`p_j(s(A)) = p_j(s(B)) = p_j(s(C))` are forced for `2j < e_inf`. They fail at `2j = e_inf`, where
Newton gives `p_{e_inf}(A) - p_{e_inf}(B) = +-e_inf g_0`, which is nonzero.

R1 gives the Lagrange-weighted sum: `sum_i w_i p_{2j}(F_i)` is 0 for `2j < 2 e_inf` and equals
`e_inf g_0^2`, which is nonzero, at `2j = 2 e_inf`. The same holds at the reciprocal end.

For `e_0 = e_inf = 1`, the case left open in tree, the squared configuration therefore has no
forced unweighted power-sum equality. Those are the input of the in-tree descent. The weighted
relation also fails, already at its first frequency. QED.

Consequence. The in-tree descent of `QuarterSplitRamification` uses equal odd power sums, then a
norm bound, then antipodal symmetry, then squaring, then parity of the squared fibre size. For
unramified pencils it starts from nothing, at both levels. What does survive of squaring (A1, A2,
the span lemma of the identities report, and the bound `d - 1` on same-fibre antipodal pairs from
`Omega`) holds in every field, so it holds for all certificates. Observed same-fibre antipodal
counts on the certificates are 0 to 8.

**Status of (a): REFUTED as a separating input.** No statement derived from the squared pencil
identities separates `d = n/4` from `n/4 - 2`.

## 3. (b) Identity (I1) with 2-adic valuations

Recall (I1): for `x` in `A`, `x W(x) Z_B(x) Z_D(x) = -n/beta`, where `W = Z_A Z_B' - Z_A' Z_B`.
Cyclic permutations hold on `B` and `C`.

**Lemma B1 (the characteristic-0 2-adic content of (I1); WRITTEN PROOF).** Work in `Q(zeta_n)`
with `lambda = 1 - zeta`, normalised so that `v(lambda) = 1`. Then `v(zeta^a - zeta^b) = 2^{v_2(a-b)}`
and `v(n) = nu n/2`. Use `W(x) = -Z_A'(x) Z_B(x)` and `sum_{y != x} v(x - y) = v(n)`. Taking `v`
of (I1) at `x` in `A` gives `v(Z_C(x)) - v(Z_B(x)) = v(beta)`, that is,

  `V_{CB}(x) := sum_{c in C} 2^{v_2(x-c)} - sum_{b in B} 2^{v_2(x-b)} = v(beta)` for all `x` in `A`,

with cyclic permutations. In Case I,
`v(beta) = 2^{v_2(s_C - s_A)} - 2^{v_2(s_B - s_A)}`, where `s_S` is the exponent sum of `S`. Summed
over `A` this gives an integer identity between the 2-adic distance profiles of the three fibres.
The fibre size `d` enters only as the unit `d`. So "2-adic valuation of fibre sizes" has no
content in (I1); in an `F_p` argument it enters only through the parity of antipodally stable sets
(`even_card_of_stable`). QED.

B1 is the place-above-2 necessary condition of `grand-challenge-theory.md` section 9. It is far
from sufficient in characteristic 0: at `N = 16` it admits 10,368 cubic triples against 36 actual
ones.

**Lemma B2 (`F_p` has no valuation; WRITTEN PROOF).** Let `chi` be a character of `F_p^*` of order
`2^j`, and put `kappa(r) = chi(1 - g^r)`. Apply `chi` to (I1) on `A`. By the computation of B1, with
`chi` in place of `v`, the result is `chi(Z_C(x)/Z_B(x)) = chi(beta)`. In additive notation,

  `sum_{c in C} kappa(c - x) - sum_{b in B} kappa(b - x) = const` for `x` in `A`.

This is the character of the pencil relation `Z_C = beta Z_B` on `A`, not a new condition.
(TI section 2 noted the case `j = 1`.) QED.

**B3 (REFUTED): "every `F_p`-pencil satisfies B1".** COMPUTED:
* Each certificate takes 3 to 11 distinct values of `V` on its test fibre (see the table in
  section 1).
* In the `(32, 6)` census, 3561 of the 3562 accidental classes at `p = 97` and all 250 at
  `p = 193` violate B1 (`census_analysis.py`).

So B1 is a consequence of the characteristic-0 pencil, not of the `F_p`-pencil.

**Status of (b): REFUTED as an `F_p` input.** Its 2-adic content exists only in characteristic 0.
A lemma "for `p > T(n)` every `F_p`-pencil satisfies B1" would be a transfer statement of the same
kind as the open one, and B1 is known not to suffice anyway.

## 4. (c) The exact primes

`P1 - 1 = 2^36 (2^122 + 3)` and `P2 - 1 = 2^30 (2^129 + 13)`. So `mu_{2^30}` is a proper subgroup
of the 2-Sylow subgroup `mu_{2^36}` of `F_P1^*`, and it is the whole 2-Sylow subgroup of
`F_P2^*`.

**Lemma C1 (`v_2(p-1)` cancels; WRITTEN PROOF).** Let `chi` be any character of `F_p^*` and put
`kappa(r) = chi(1 - g^r)`. For `c` in `C`, `chi(phi(c)) = chi(c)^{|A|-|B|} prod_a kappa(a-c) / prod_b kappa(b-c)`,
and `|A| = |B|`. So the residue conditions of a pencil see `p` only through the function
`kappa : Z/n \ 0 -> mu_{ord chi}`. The quantity `v_2(p - 1)` only decides whether `chi(g)` is
trivial (`P1`: `g` is a 64th power, so `chi(g) = 1` for `chi` of order at most 64; `P2`: `g` is a
non-square), and `chi(g)` cancels. QED.

**Lemma C2 (the 2-part; WRITTEN PROOF).** Write `p - 1 = 2^v m` with `m` odd. By the Chinese
remainder theorem, `phi(c) = lambda` on `C` is equivalent to two conditions:
* the odd part: `phi(c)^{2^v}` is constant on `C`;
* the 2-part: `phi(c)^m` is constant on `C`.

For `P2` the 2-part is the condition that the `n`-th power residue symbol `(phi(c)/P)_n` is
constant. For `P1` the same holds with `2^36` in place of `n`. Heuristically the 2-part alone
already excludes production pencils. There are about `2^{2.0 n}` configurations, while the 2-part
of the condition on one fibre imposes `d - 1` conditions of 30 bits each, about `7.5 n` bits. So
the 2-part is not too weak to separate. It is too unstructured to prove anything, as the next
lemma shows.

**Lemma C3 (the 2-part is 2-adic arithmetic of `p`; WRITTEN PROOF, citing Hilbert reciprocity).**
Take `p = P2` and `K = Q(zeta_n)`, which contains `mu_n`. Let `P = P_g`, let `h` be the class
number of `K`, and write `P^h = (pi)`.

For a 2-unit `u` of `K`, the Hilbert symbols `(u, pi)_v` (`n`-th power) are trivial at every
place `v` other than `P` and `lambda = (1 - zeta)`:
* the infinite places are complex;
* at the other finite places both `u` and `pi` are units.

The product formula then gives `(u/P)_n^h = (u, pi)_lambda^{-1}`, up to inversion depending on the normalisation of the symbol.

The class number `h` is odd. This is classical: `Q(zeta_{2^nu})/Q(i)` is a 2-extension, totally
ramified at the single prime above 2 and unramified elsewhere, and `h(Q(i)) = 1`. So the 2-part of
the pencil condition is the system `(u_c, pi)_lambda = 1` (`c` in `C`). Here the `u_c` are the
explicit 2-units `R(zeta^c)/R(zeta^{c_0})` with `R = Z_A/Z_B` lifted to `Z[zeta_n]`. These are
conditions on the class of `pi` in `Q_2(zeta_n)^* / (Q_2(zeta_n)^*)^n`: literally the 2-adic
arithmetic of `p`. As `p` varies, these classes are equidistributed (Chebotarev in the Kummer
extension generated by the `n`-th roots of the 2-units). Nothing in the statement singles out
`d = n/4 - 2`. QED.

COMPUTED (`production_primes_2adic.py`). The 2-parts of small cyclotomic units at the two
primes, given as `v_2` of the 2-adic discrete log, that is, the largest `2^j` such that the unit is
a `2^j`-th power in the 2-Sylow quotient:

| unit | `P1` (2-Sylow `mu_{2^36}`) | `P2` (2-Sylow `mu_{2^30}`) |
|---|---|---|
| `2` | 3 | 2 |
| `-1` | 35 | 29 |
| `g` (order `2^30`) | 6 | 0 |
| `1 - i` | 2 | 1 |
| `1 + i` | 2 | 1 |
| `1 - zeta_8` | 0 (non-square) | 0 (non-square) |
| `1 - g` | 1 | 1 |

No pattern suggests that `kappa` is governed by `v_2(r)`, which is what would turn the 2-part
into the characteristic-0 identity B1. For instance, `1 - zeta_8` is a non-square while `1 - g` is
a square.

COMPUTED (`v2_statistics.py`, section 6.3). The accident counts at `(32, 5)` over the 40 primes
`p = 1 mod 32` below 5000 show no systematic dependence on `v_2(p - 1)`. The `n = 16` data are too
sparse to say more.

**Status of (c): REFUTED as an input on its own.** `v_2(p - 1)` cancels (C1). What remains is a
2-adic Hilbert-symbol condition with equidistributed data (C3). Certificates occur on both sides
of `v_2(p - 1) = nu`.

## 5. (d) A one-ratio reduction, and what it shows

### 5.1 Theorem R

Fix a field `K` of characteristic other than 2 containing `G = mu_n`, `n = 2^nu >= 4`. Let
`G_0 = mu_{n/2}` and `G_1 = g mu_{n/2}` be the two parity classes, each of size `n/2`. Fix a pencil
`(A, B, C)` of degree `d` on `G`. For `m, k >= 1` consider:

* `PL_m` (one class): if a fibre `S` has at least `m` points in `G_eps`, then the other two fibres
  are antipodally symmetric on `G_{1-eps}`;
* `PL*_k` (two classes): if a fibre `S` has at least `k` points in each class, then the other two
  fibres are antipodally symmetric.

Recall that for a pencil, the locator ratio of any two fibres is constant on the third.

**Theorem R (KERNEL-CHECKED: `reduction`, `pencil_parity_reduction`, `no_odd_degree`,
`loc_descent`, `pencil_descent`).** Suppose `m + k = d + 1`, `3m > n/2`, `PL_m` and `PL*_k`. Then
`A`, `B`, `C` are antipodally symmetric. Hence:
* if `d` is odd there is no such pencil;
* if `d` is even, `phi = phi_1(x^2)` with `phi_1` a pencil of degree `d/2` on `mu_{n/2}`.

*Proof.* Let `e_S` and `o_S` be the class counts of `S`.

1. If some fibre has `e_S >= k` and `o_S >= k`, then `PL*_k` makes the other two antipodally
   symmetric.
2. Otherwise every fibre has minority count at most `k - 1`, so its majority class carries at
   least `d - k + 1 = m` points.
   - *Two majorities differ.* Take fibres `S` and `T` with majority classes `eps` and `1 - eps`,
     and let `U` be the third. `PL_m` with tester `S` makes `T` and `U` symmetric on `G_{1-eps}`.
     With tester `T` it makes `S` and `U` symmetric on `G_eps`. So `U` is globally symmetric.
     Applying `PL_m` with tester `U` makes `S` or `T` globally symmetric as well.
   - *All majorities agree.* Then the three fibres put at least `3m > n/2` disjoint points into
     one class of size `n/2`, which is impossible.
3. In either case two fibres are symmetric. A symmetric `d`-set has an even (`d` even) or odd
   locator, that is, `Z_S(-X) = (-1)^d Z_S(X)`. The pencil relation then makes the third locator
   even or odd too, so the third fibre is symmetric (`pencil_closure`, KERNEL-CHECKED via
   `loc_comp_neg`, `stable_of_comp` and `comp_of_relation`).
4. A symmetric set has even size, because `x -> -x` has no fixed point on `G`
   (`even_card_of_stable`, KERNEL-CHECKED).
5. For even `d`, `Z_S(X) = Z'_S(X^2)`, where `Z'_S = prod_{\{s, -s\} subset S} (Y - s^2)` is the
   locator of the `d/2` distinct squares. The relation becomes `Z'_C = alpha Z'_A + beta Z'_B`,
   with the squared fibres pairwise disjoint (`loc_descent`, `pencil_descent`, both
   KERNEL-CHECKED).

QED.

The general one-ratio statements are:

* `PL_{n,p}(s)` (`PLone` in Lean): for all disjoint equal-size `A, B` in `mu_n` and every `T` in
  `G_eps \ (A u B)` with `|T| >= s` on which `Z_A/Z_B` is constant, `A` and `B` are antipodally
  symmetric on `G_{1-eps}`;
* `PL*_{n,p}(s)` (`PLtwo`): the same with `|T cap G_0|, |T cap G_1| >= s` and global symmetry in
  the conclusion.

They imply the pencil instances `PL_m` and `PL*_k`, because the locator ratio of two fibres is
constant on the third (`ratio_on_fibre`, `pencil_instances`, KERNEL-CHECKED). `PL_{n,p}(s)`
implies `PL_{n,p}(s')` for every `s' >= s`, and it also implies `PL*_{n,p}(s)`.

*Honesty remark.* The pencil instances alone are equivalent to the conclusion. If no pencil
exists, they hold vacuously; conversely, Theorem R shows they rule pencils out. So nothing is
gained by assuming them. The content of Theorem R is that the general statements `PL_{n,p}` and
`PL*_{n,p}`, which say nothing about pencils, imply H_q and H_h. These are properties of a single
locator ratio at one prime: no unexpected constancy on a large set of points of one parity class.

The Lean statements use an abstract domain `G` with a two-colouring `par` and class sizes at most
`N`. Instantiating `G = mu_{2^30}` (with `par` the exponent parity, `N = 2^29`) and
`G' = mu_{2^29}` (with `N = 2^28`, containing the squares of `G`) requires only:
* `0` is not in `G`;
* each class has `n/2` points;
* squares of `G` lie in `G'`;
* a pencil `Z_C = alpha Z_A + beta Z_B` is the relation `alpha Z_A + beta Z_B - Z_C = 0`, all of
  whose coefficients are nonzero.

These are WRITTEN (immediate).

**Corollary R1 (production; CONDITIONAL on the named `PL` statements; KERNEL-CHECKED as
`quarter_successor_excluded` and `half_degree_excluded`).** Take `m = floor(n/6) + 1`, the
least value allowed by `3m > n/2` (`thresholds_sharp`).

| shape | level | `m` | `k = d + 1 - m` | conclusion |
|---|---|---|---|---|
| H_q, `d = 2^28 - 2` | `mu_{2^30}` | 178,956,971 | 89,478,484 | pullback to `(2^29, 2^27 - 1)` |
| H_q, `d' = 2^27 - 1` | `mu_{2^29}` | 89,478,486 | 44,739,242 | contradiction (odd) |
| H_h, `d = 2^28 - 1` | `mu_{2^30}` | 178,956,971 | 89,478,485 | contradiction (odd) |

So, at `p = P1`:
* `PL(178,956,971)`, `PL*(89,478,484)` on `mu_{2^30}` and `PL(89,478,486)`, `PL*(44,739,242)` on
  `mu_{2^29}` imply **H_q**. With it, the P1 rate-1/4 MCA value `447,392,428` is decided
  (`quarter-successor-split-pencil.md`).
* `PL(178,956,971)` and `PL*(89,478,485)` on `mu_{2^30}` imply that no three-full-fibre pencil of
  degree `2^28 - 1` exists. This gives **H_h**, since both half-rate pencils
  (`half-successor-pencil-monodromy.md`) are of this type.

The same statements hold verbatim at `P2`, or at any prime with `2^30 | p - 1`. A single
hypothesis `PL(44,739,242)` at both levels implies all of them.

*The second level is the `F_p` form of the two-frequency lemma.* Squaring maps each parity class
of `mu_{2^30}` onto the class of the same parity in `mu_{2^29}`, two to one. Negation on
`mu_{2^29}` corresponds to the quarter rotation `x -> i x` on `mu_{2^30}`. Pulled back to
`mu_{2^30}`, the level-`2^29` hypothesis `PL(89,478,486)` therefore reads as follows. Let `A, B` be
antipodally symmetric, and let `Z_A/Z_B` be constant on an antipodally closed set of 178,956,972
points of one class. Then `A` and `B` are invariant under the quarter rotation on the other class.
This is the shape of the in-tree two-frequency lemma: test points in one residue class modulo 4
force quarter-rotation orbits.

### 5.2 Status of the hypotheses

* **Characteristic 0: true.** The in-tree three-centre lemma (`production-ratio-lifting.md`) is
  `PL(3)` over `C`, so `PL_m` and `PL*_k` hold for all `m, k >= 3`.
* **`F_p`, small `s`: false (pigeonhole, WRITTEN PROOF, recomputing the in-tree "five million
  protected sites").** Put `T` in `G_0` and take supports from `M = n/4` antipodal pairs of `G_1`,
  choosing `M/2` pairs with an orientation each. This gives at least `2^{1.5M}/(M+1)` supports,
  against fewer than `p^{s-1}` value tuples on `T`. When `2^{1.5M}/(M+1) > p^{s-1}`, two
  supports collide. Cancelling their common sites leaves disjoint, nonempty, antipode-free `A` and `B`
  with constant ratio on `T`. So `PL_{2^30, P1}(s)` fails for `s <= 2,548,438`, and
  `PL_{2^29, P1}(s)` fails for `s <= 1,274,219`. COMPUTED check of the construction
  (`pigeonhole_small.py`): at `n = 32`, `p = 193` it returns `A = {15,27,29}` and
  `B = {7,9,21}`, which are antipode-free with `Z_A/Z_B` constant on `T = {0,2,4}`.
* **`F_p`, large `s`: heuristically true (CONJECTURED).**
  - There are at most `3^n` pairs `(A, B)`. A one-class test set can be chosen in at most
    `2^{n/2}` ways, and each imposes `s - 1` conditions. So the expected number of
    counterexamples is at most `2^{n (log_2 3 + 1/2)} p^{-(s-1)}`. This is below 1 once
    `s > 2.085 n / log_2 p + 1`, which is 14.2 million at `2^30` and 7.1 million at `2^29`.
  - For `PL*` the bound is `2^{2.585 n} p^{-(2k-1)}`, below 1 once `k` exceeds 8.8 million at
    `2^30` and 4.4 million at `2^29`.
  - The required sizes are 12.6 times (`PL`) and 10.2 times (`PL*`) these thresholds. The
    expected numbers of counterexamples are `2^{-2.60e10}`, `2^{-2.55e10}`, `2^{-1.30e10}` and
    `2^{-1.27e10}`.
* **Small analogues (COMPUTED, `plcheck.c`, section 6.2).** The largest failing `s` decreases
  with `p` as the count predicts, and equals 2 (the characteristic-0 value) at large `p`.

In short, the production cases need `PL` only in a range that pigeonhole cannot reach and that
lies more than ten times above the counting threshold. That leaves a gap of a factor of about 70
between what pigeonhole refutes (2.55 million) and what Theorem R needs (179 million).

### 5.3 Characteristic-0 corollaries (WRITTEN PROOF from the in-tree three-centre lemma)

**C0.1.** Let `N >= 8`, `d >= 5` and `3(d - 2) > N/2`. Every complex three-full-fibre pencil of
degree `d` on `mu_N` is an `x^2`-pullback. *Proof.* Theorem R with `m = d - 2` and `k = 3`; the
hypotheses hold by the three-centre lemma. QED.

**C0.2.** For `N >= 16`, every complex pencil of degree `N/4` on `mu_N` is `phi_0(x^{N/16})`, with
`phi_0` a degree-4 pencil on `mu_16`. *Proof.* `3(N/4 - 2) > N/2` exactly when `N > 24`, so C0.1
applies at every level `N' >= 32`, and the degree stays `N'/4`. QED. There are 8 such classes on
`mu_16` up to rotation, reflection and `S_3`; this count is COMPUTED below.

**C0.3.** For `N >= 128` there is no complex pencil of degree `N/4 - 1` or `N/4 - 2`. *Proof.*
* `N/4 - 1` is odd, and `3(N/4 - 3) > N/2` holds for `N > 36`.
* `N/4 - 2` descends to the odd degree `N/8 - 1` on `mu_{N/2}`, and C0.1 applies there for
  `N > 72`.

QED.

So at the production shapes the characteristic-0 classification needs neither the two-frequency
lemma nor the base degrees 5, 7, 9, 10. One three-centre application per level, with the fibres
as test sets, suffices. Theorem R isolates exactly this input, and `PL` is its `F_p` form.

**C0.4 (the referee's falsification test for option 4(b)).** There is no primitive degree-8
three-full-fibre pencil on `mu_32` in characteristic 0. By C0.1, all of them are `x^2`-pullbacks,
whose correspondences contain the toric component `y = -x`. So option 4(b) survives its proposed
first test by necessity. This is no evidence for a mechanism: in characteristic 0 for `N >= 32`,
primitive examples simply do not reach `3(d - 2) > N/2`.

### 5.4 What `PL` needs in `F_p`

The characteristic-0 proof of `PL(3)` has two inputs:
* **(G_T)** The automorphism `sigma : zeta -> -zeta` fixes `T` in `mu_{n/2}` pointwise, so the
  conjugate ratio `R^sigma = Z_{sigma A}/Z_{sigma B}` is constant on `T` whenever `R` is. Here
  `sigma S = S_0 u (-S_1)`.
* **(U)** The quotient `rho = R/R^sigma = prod_{a odd} (1 - zeta^{a-x})^{v(a)}` (with antiperiodic
  `v`) is then constant on `T`. Log-sine independence then forces `v = 0`.

In `F_p` both `R^sigma` and `rho` are well defined. `PL_{n,p}(s)` would follow from:
* (G_T)(s): `R` constant on `s` even points implies `R^sigma` constant there;
* (U)(s): `rho` constant on `s` even points implies `v = 0`.

(U)(s) is itself a one-ratio statement of `PL` type, for odd-class supports tested on the even
class. (G_T) fails for the accidents (identities report). Nothing known controls either at
`s = n/6` and `p = 2^158`:
* the norm range needs `p > 2^{(2d+1)n/4}`;
* lattice transfers reach order 128 (single comparisons) and 256 (joint layouts in two fields);
* pigeonhole works only below `s` of about `0.0024 n`.

### 5.5 Other inputs considered

* **Size of `p` alone: REFUTED at `n = 16` and `n = 32`.**
  - At the production shape `d = n/4 - 2`, the four new certificates at `(32, 6, 1153)`
    (section 6.1) make "`p > n^C` implies the antipodal dichotomy" fail for `C <= 2.03`.
  - At `n = 16`, the accident `(16, 3, 449)` has `3d = 9 > 8` and odd `d`, with
    `log 449 / log 16 = 2.20`.
  - The accident `(32, 4, 10177)` of section 6.2 makes "`p > n^C` implies `PL(4)`" fail for
    `C <= 2.66`.
  - All `(32, 6)` accidents found with `p >= 577 > n^{1.8}` belong to the two symmetric families
    of section 6.1.
* **`n` large.** The first moment gives `p_crit(1/4)` of about 256, independent of `n`. So for
  `n >= 512` no admissible prime lies below it. The transfer is therefore expected to hold at
  every prime for `n >= 512` (CONJECTURED, identities report). This uses `n` quantitatively, but
  it supplies no mechanism.
* **Ramification:** the in-tree bound `e_0 + e_inf <= 100,527,252` is the one input known to work.
  Theorem R does not need it.
* **Galois stabiliser and monodromy:** covered by the norms report (`|T| <= 2` for accidents) and
  by the in-tree monodromy notes. Both are characteristic-free or two-prime.

## 6. Computations

All exact. The enumerator `penum.c` lists every split pencil with three full fibres in `mu_n` for
`n <= 32`. It works in the discrete-log domain. For each dihedral-canonical `A` and each `B`, it
looks for a value of `Z_B/Z_A` taken `d` times; an exact pigeonhole block filter selects the
candidates. `census_analysis.py` canonicalises classes under rotations, reflections and `S_3`.
It re-verifies each class in `F_p` and tests it over `Z[zeta_n]`.

### 6.1 Censuses

*Validation.* The runs reproduce the identities report's census exactly:
* `n = 16` at every prime listed there;
* `(32, 5)` at all 40 primes `p = 1 mod 32` below 5000: 14373, 1003, 323, 95, 41, 21, 14, 3, 6, 4,
  5, 2, 2, 1, 1, 1 and 1 classes at `p` = 97, 193, 257, 353, 449, 577, 641, 673, 769, 929, 1153,
  1249, 1601, 1697, 2081, 2593 and 4801, and none at the other 23;
* `(32, 6)`: 3565 classes (3 of characteristic 0) at `p = 97`, and 253 (3) at `p = 193`;
* `(32, 7, 193)`: 4 classes.

*Characteristic 0 at `n = 16`*, computed at `p = 65537`, where no accident occurs at these
degrees:
* `d = 3`: 3 classes;
* `d = 4`: 8 classes. Two are primitive, namely the two E2 classes
  `({0,1,2,9},{3,11,12,14},{4,6,7,15})` and `({0,1,6,9},{4,7,10,15},{5,8,13,14})`. The other six
  are `x^2`-pullbacks.

With C0.2, this lists every characteristic-0 degree-`N/4` pencil for every `N >= 16`, up to the
pullback `x -> x^{N/16}`.

*`n = 16` over all 81 primes `p = 1 mod 16` below 5000, and 65537.* Accidental classes occur only
at `p <= 449` (`d = 3`), `p <= 337` (`d = 4`) and `p = 17` (`d = 5`).

*`n = 32`, `3d > 16`.* COMPUTED (`census_analysis.py`, `outputs/census_summary.out`):

| `(n, d)` | `p` | `log p / log n` | classes | char 0 | accidental (none of them pullbacks for `p >= 577`) | Case II |
|---|---|---|---|---|---|---|
| (32, 6) | 97 | 1.32 | 3565 | 3 | 3562 (3 pullbacks) | 467 |
| (32, 6) | 193 | 1.52 | 253 | 3 | 250 (2 pullbacks) | 82 |
| (32, 6) | 257, 353, 449 | up to 1.76 | 92, 50, 40 (identities report) | 3 | 89, 47, 37 | |
| (32, 6) | 577 | 1.83 | 12 | 3 | 9 | 6 |
| (32, 6) | 641 | 1.86 | 12 | 3 | 9 | 4 |
| (32, 6) | 673 | 1.88 | 15 | 3 | 12 | 3 |
| (32, 6) | 769 | 1.92 | 5 | 3 | 2 | 2 |
| (32, 6) | 929 | 1.97 | 8 | 3 | 5 | 2 |
| (32, 6) | **1153** | **2.03** | 7 | 3 | **4** | 2 |
| (32, 7) | 193 | 1.52 | 4 | 0 | 4 | 1 |
| (32, 7) | 257, 353 | up to 1.69 | 1, 1 (the certificates) | 0 | 1, 1 | |

**New certificates above `n^2` at a production shape.** At `(32, 6, 1153)`:
* `d = n/4 - 2`, `3d = 18 > 16`, and `p > n^2`;
* there are four classes of non-antipodal pencils, none of them a pullback. Over `C` every
  degree-6 pencil on `mu_32` is antipodal, so these violate the antipodal dichotomy;
* `new_certificates.py` verifies them standalone. For example `A = {0,1,2,3,12,23}`,
  `B = {4,7,11,24,28,31}`, `C = {9,14,15,20,21,26}`, with `g = 286` and
  `Z_C = 676 Z_A + 478 Z_B`.

The published certificates stopped at `p = 449`.

All 41 accidental classes at `577 <= p <= 1153` are symmetric (`accident_symmetry.py`). They fall
into two families:
* 19 have a reflection `x -> g^c/x` fixing every fibre, so `phi` factors through the degree-2 map
  `x -> x + g^c/x`;
* 23 have a reflection exchanging two fibres (the inversion family of the identities report).

One class belongs to both. These families impose about half as many conditions, which accounts
for their persistence to larger `p`. At production, the identities report puts their first moment
at `exp(-1.4e10)`.

*Invariants of the accidents (`census_analysis.py`, `census_32_6.jsonl`, `census_32_7.jsonl`).* At
`(32, 6, 97)`, among 3562 accidental classes:
* 3 are `x^2`-pullbacks, 467 are Case II and 58 are ramified;
* the char-0 2-adic identity holds for 1 class;
* the parity violation index takes the values `{3: 292, 4: 1837, 5: 1177, 6: 253}` (one-class) and
  `{0: 5, 1: 24, 2: 1131, 3: 2402}` (two-class).

Every non-pullback accident violates `PL(3)`: its one-class index is at least 3. At `(32, 7, 193)` all four
classes have one-class index 5 and two-class index 3.

### 6.2 Parity-lemma failure profiles (`plcheck.c`, `pl_heuristic.py`)

`PLmax` is the largest `s` for which some disjoint equal-size pair fails `PL(s)`, taken over all
support sizes `m` (at `n = 16`), or over `m <= 5` (at `n = 32`). Characteristic 0 has
`PLmax = 2`.

| `n` | `p` | `PLmax` |
|---|---|---|
| 16 | 17, 97, 113 | 4 |
| 16 | 193, 337, 449, 577 | 3 |
| 16 | 1153, 4129, 65537 | 2 |
| 32 (`m <= 5`) | 97, 193, 257, 353, 449, 577, 1153 | 5 (the cap `PLmax <= m`) |
| 32 (`m <= 5`) | 10177 | 4, coming from `m = 4`; 3 at `m = 5` |
| 32 (`m <= 5`) | 1,000,033 and 1,073,741,857 | 2 |
| 32 (`m <= 6`) | 1,000,033 | 2 (0.8 failures of multiplicity 3 predicted at `m = 6`, none observed) |

The cap `PLmax <= m` holds because `Z_A - v Z_B` has degree at most `m`.

The value 4 at `p = 10177` comes from an accidental pencil. The census `penum 32 4 10177`
(COMPUTED) finds 142 classes, of which 2 are accidents. One of them is
`A = {0,3,7,10}`, `B = {2,8,12,30}`, `C = {13,18,24,29}`, with `Z_C = 706 Z_A + 9472 Z_B` in
`F_10177` and generator `g = 7318`:
* the fibre `B` lies entirely in the even class;
* `A` is not antipodally symmetric on the odd class (`C` is).

`pl4_certificate.py` verifies this standalone.

So `PL(4)` fails on `mu_32` at a prime with `log p / log n = 2.66`. This is the largest ratio
found for a parity-lemma failure, and it is consistent with Conjecture U, which at this prime
asserts only `PL(11)`.

Counting check (n = 32). Compare the number of failing `(A, B, class, value)` of multiplicity
exactly `c` with the random-value prediction `2 #pairs (p-1) C(r,c) (p-1)^{-c} (1 - 1/(p-1))^{r-c}`,
where `r = (n - 2m)/2`:

| `p`, `m = 5` | `c = 3` obs / pred | `c = 4` obs / pred | `c = 5` obs / pred |
|---|---|---|---|
| 97 | 8,907,463 / 8.50e6 | 193,608 / 1.79e5 | 3,884 / 2.64e3 |
| 257 | 1,322,074 / 1.26e6 | 10,906 / 9.88e3 | 81 / 54.3 |
| 353 | 706,620 / 6.72e5 | 4,224 / 3.83e3 | 34 / 15.3 |

At `p = 10177`, `m = 5`, `c = 3` the counts are 870 observed and 822 predicted; at
`p = 1,000,033` nothing of multiplicity 3 occurs (0.085 predicted). The model is accurate to within
10% below the top multiplicity. At `c = m`, where `Z_A - v Z_B`
splits completely in one class, the observed count exceeds the model by a factor of 1.5 to 2.2.
The production hypotheses sit far below the top multiplicity (`s` about `(2/3) d`), in the regime
where the model is accurate.

### 6.3 `v_2(p - 1)` (`v2_statistics.py`)

Observed and generically predicted accidental classes at `(32, 5)`, grouped by
`min(v_2(p - 1) - 5, 3)`. Each group covers all 40 primes `p = 1 mod 32` below 5000 with that
value.

| group | primes | observed | predicted | ratio |
|---|---|---|---|---|
| 0 (as at `P2`) | 19 | 14,480 | 12,670 | 1.14 |
| 1 | 11 | 1,068 | 842 | 1.27 |
| 2 | 7 | 19 | 7.6 | 2.5 |
| >= 3 | 3 | 329 | 259 | 1.27 |

Group 2 contains no prime below 641. Its excess comes from 641 and 1153 (14 and 5 observed
against 6.6 and 0.63 predicted). This is the heavy tail of the symmetric families at larger `p`
noted in the identities report. It is equally visible at `p = 929` (group 0: 4 against 1.5) and
`p = 577` (group 1: 21 against 10.1). There is no systematic dependence on `v_2(p - 1)`.

### 6.4 The referee's test at `(32, 8)` in characteristic 0

COMPUTED (`penum 32 8 1000033 2 affine`, 387 s; `census_32_8_char0.py`). Characteristic-0
pencils are stable under `zeta -> zeta^u` (`u` odd). So letting `A` run over representatives of
the affine group `x -> ux + s` (21,283 of them) meets every characteristic-0 class, and every
characteristic-0 pencil reduces to an `F_1000033`-pencil. The census finds:
* 7 classes, all of characteristic 0 (exact test in `Z[zeta_32]`), and **all 7 are
  `x^2`-pullbacks**;
* their closure under the affine group consists of 8 dihedral classes, **exactly the
  `x^2`-pullbacks of the 8 degree-4 classes on `mu_16`** of section 6.1.

So every characteristic-0 three-full-fibre pencil of degree 8 on `mu_32` is an `x^2`-pullback, and
there is no primitive one. This confirms C0.4 by an independent exhaustive computation that does
not use the three-centre lemma. In particular the referee's first falsification test for option
4(b) has a negative answer.

## 7. The strongest conditional statement

**Theorem (KERNEL-CHECKED: `quarter_successor_excluded`, `half_degree_excluded`; CONDITIONAL on
the displayed hypotheses).** Let `p` be any prime with `2^30 | p - 1`, for instance `P1` or `P2`.
* If `PL(178,956,971)` and `PL*(89,478,484)` hold on `mu_{2^30}`, and `PL(89,478,486)` and
  `PL*(44,739,242)` hold on `mu_{2^29}`, then there is no split pencil of degree `2^28 - 2` with
  three full fibres on `mu_{2^30}` in `F_p`. At `p = P1` this is H_q.
* If `PL(178,956,971)` and `PL*(89,478,485)` hold on `mu_{2^30}`, then there is no split pencil of
  degree `2^28 - 1` with three full fibres on `mu_{2^30}` in `F_p`. At `p = P1` this implies H_h.

Consequences for the benchmark table (CONDITIONAL on the same hypotheses at `p = P1`):
* **P1 MCA rate 1/4:** 447,392,428 errors is safe. The split-pencil equivalence of
  `quarter-successor-split-pencil.md` says failure there needs the excluded pencil. So the first
  failure is at least **447,392,429**.
* **P1 MCA rate 1/2:** 268,435,457 errors is safe. The punctured four-list needs two
  three-full-fibre pencils of degree `2^28 - 1` (`first-prime-punctured-four-list.md`,
  `half-four-fiber-parity.md`). So the first failure is at least **268,435,458**.

These are the integers the verdict lists as "decided conditionally on H_q and H_h". By referee
correction F1 they are not new bounds: the in-tree equivalences already give them from H_q and
H_h, which the one-ratio statements imply.

For the half rate, the in-tree four-fibre argument (`half-four-fiber-parity.md`, "A requirement at
the first named production endpoint") already isolates a requirement of the same kind. Through
its heavy classes of 89,478,483 sites, it needs at least 44,739,242 distinct complex values of one
protected ratio to reduce to a single element of `F_P1`. Theorem R reaches the same cell through
either of the two three-full-fibre pencils alone, without the four-fibre table.

Here `PL(s)` and `PL*(s)` are the one-ratio statements `PLone` and `PLtwo` of section 5.1. They
concern a single ratio `Z_A/Z_B` of disjoint equal-size locators and no pencil. The Lean theorems
take them as hypotheses on an abstract domain whose classes have at most `2^29` (respectively
`2^28`) points.

**Conjecture U (CONJECTURED; consistent with all data in section 6).** For every `n = 2^nu >= 16`,
every prime `p = 1 mod n`, and every `s >= 3 n / log_2 p + 3`, both `PL_{n,p}(s)` and
`PL*_{n,p}(ceil(s/2) + 1)` hold.

At `P1` this needs `s >= 20.4` million at `2^30` and `s >= 10.2` million at `2^29`, so Conjecture
U implies both conclusions above.
* It asks for a margin of about 1.44 over the union-bound threshold `2.085 n / log_2 p + 1`.
* It is consistent with pigeonhole, which refutes `PL` only for `s <= 1.5 (n/4) / log_2 p + 1`
  (about `0.37 n / log_2 p`).
* It is consistent with every small-analogue profile in section 6, but those profiles test it
  only weakly. At `n = 16` it asserts `PL(s)` for `s >= 14.7` (`p = 17`), `10.3` (`p = 97`), `7`
  (`p = 4129`) and `6` (`p = 65537`), against `PLmax` of 4, 4, 2 and 2. At `n = 32` with the primes
  used here it is vacuous or untested, since the support sizes `m <= 6` cap `PLmax`.

**What would finish the job.** Either of the following:
* (i) a proof of `PL(s)` and `PL*(s/2)` for `s` about `n/6` at one prime of 158 bits, at levels
  `2^30` and `2^29`;
* (ii) an `F_p` substitute for (G_T) of section 5.4.

Equivalently, (i) is a root count for a single polynomial in a subgroup. Let `A, B` be disjoint
equal-size subsets of `mu_n` and `v` nonzero. Then (i) asks:
* if `Z_A - v Z_B` has more than `(2/3)|A|` roots in one parity class, then `A` and `B` are
  antipodally symmetric on the other class;
* if it has at least `|A|/3` roots in each class, then they are antipodally symmetric.

This uses `m - 1 < (2/3) d` and `k` of about `d/3` at both levels. It is a statement about the
roots of one polynomial in a subgroup, not about points on a curve. So the per-component no-go of
the point-counting report does not apply to it. It is false at small `p`: the `(32, 7, 257)` certificate and the
`(32, 4, 10177)` pencil each have a whole fibre in one class. It is heuristically true at 158 bits. No method for it is
known.

## 8. Reproduction

All scripts are in `scripts/probes/transfer_separating_inputs/`, use only the C and Python
standard libraries, and are exact.

| file | purpose |
|---|---|
| `penum.c` | exhaustive census of three-full-fibre pencils on `mu_n`, `n <= 32` (`gcc -O3 -march=native -pthread -o penum penum.c`; `./penum n d p threads [affine]`). With `affine`, `A` runs over representatives under `x -> ux + s` (`u` odd): this finds every characteristic-0 class, but may miss accidents |
| `plcheck.c` | parity-lemma failure profile for all disjoint equal-size pairs (`./plcheck n p mmax threads`) |
| `pencil_tools.py` | shared exact arithmetic: `F_p` and `Z[zeta_n]` locators, pencil tests, canonical classes, invariants |
| `census_analysis.py` | classes, characteristic-0 test, Case I/II, ramification, parity indices, 2-adic identity; writes `census_<n>_<d>.jsonl` |
| `certificates_invariants.py` (`.out`) | the eight certificates (section 1 table) |
| `v2_statistics.py` (`v2_statistics_*.out`) | accident counts against the first moment by `v_2(p - 1)` (section 6.3) |
| `pl_heuristic.py` | `plcheck` histograms against the random-value model, and the production numbers of section 5.2 |
| `production_primes_2adic.py` (`.out`) | 2-adic structure of `P1`, `P2` (section 4) |
| `pl4_certificate.py` (`.out`) | standalone check of the `PL(4)` counterexample at `(32, 4, 10177)` (section 6.2) |
| `pigeonhole_small.py` (`.out`) | the pigeonhole construction of section 5.2 at `n = 32`, with verified counterexamples |
| `new_certificates.py` (`.out`) | standalone check of the four `(32, 6, 1153)` certificates (section 6.1) |
| `accident_symmetry.py` (`.out`) | symmetry types of the accidental `(32, 6)` classes at `p >= 577` (section 6.1) |
| `census_32_8_char0.py` (`.out`) | the characteristic-0 census at `(32, 8)`, compared with the pullbacks from `mu_16` (section 6.4) |
| `run_batch.sh` | the batch of census and `plcheck` runs used here (machine time about 3 hours at 3 threads) |
| `outputs/` | `plcheck` outputs (`pl_16_*.txt`, `pl5_32_*.txt`, `pl_32_1000033.txt`), `pl_heuristic.out`, `census_summary.out`, and the small raw census files used by the analyses (`outputs/raw/`) |

Lean: `ArkLib/Research/ProximityGap/Frontier/TransferParityReduction.lean`. It contains 17
`#print axioms` lines, all reporting only `propext`, `Classical.choice` and `Quot.sound`, and the
`lean-check.sh` wrapper prints OK. Headline theorems:
* `reduction`, `pencil_parity_reduction`, `no_odd_degree` (Theorem R);
* `pencil_closure`, `loc_descent`, `pencil_descent` (the algebra);
* `ratio_on_fibre`, `pencil_instances`, `quarter_successor_excluded`, `half_degree_excluded`
  (section 7);
* `heron` (section 2);
* `production_*` and `thresholds_sharp` (side conditions).

No existing file was edited. The ledgers (`PROGRESS.md`, `DOSSIER.md`, `full-prize-review.md`,
`grand-challenge-theory.md`) are left to the integrator. Suggested ledger entries:
* `grand-challenge-theory.md` section 6 ("The transfer wall"): add the reduction of section 7 and
  the characteristic-0 corollary C0.3.
* `grand-challenge-theory.md` section 7, step D: replace "classification of degenerate few-head
  configurations" for the two production shapes by `PL(n/6)` at one prime.
