STATUS: EXHAUSTED (necessity audit answered: at every bracket radius the coding targets force no Gauss-period or additive-energy bound on mu_n through any family on record; Lean separations proved over extension fields and up to Moebius class over prime fields; nothing here closes or moves a target)

# Lane 22: necessity audit (do the coding targets imply the character-sum wall?)

Branch `claude/pp1216-l22-necessity-audit`. Lean file:
`ArkLib/Research/ProximityGap/Frontier/_S16L22NecessityAudit.lean` (namespace `S16L22`, 15 audited
theorems, every one `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `native_decide`).
Probes: `scripts/probes/s16_l22_*` with outputs `_out_s16_l22_*`.

Labels: **[L]** Lean, axiom-clean, this branch. **[P]** reproducible exact probe, this branch.
**[A]** analysis only (written argument, not checked by a kernel or exhaustively). **[T]** in-tree
result of another session, cited. A reduction is not a proof of either side, and nothing below is
a statement about the truth of (A), (B) or (C) at production.

## 0. Answer in six lines

1. **What a list bound is.** On monic words of degree `t`, the list of `RS[D, k]` at agreement `t`
   is exactly the fibre of the map `T ↦ (e_1(T), ..., e_{t-k}(T))` on `t`-subsets of `D` [L,
   `listBoundAt_iff_card_topFibre_le`]. At every bracket radius at `n = 2^30`, `t - k > 4,194,303`
   simultaneous symmetric-function conditions: not a Gauss-period or energy statement.
2. **The only additive consequences** come from one condition (`t = k + 1`, or through a quotient
   `x ↦ x^d`: subset sums of `μ_{n/d}` at `e = n - k - d`) [L, `card_sumFibre_le`,
   `card_sumFibre_pullback_le`, `card_equalSumPairs_le_of_listBound`]. At `n = 2^30`, all four
   rates and all four budget regimes of the bracket tables, every such consequence is **vacuous at
   every radius inside or below the list bracket**; it is nontrivial only at radii where the list
   bound is already known to fail [P, `s16_l22_quotient_necessity.py`: 0 of 66 inside/below rows].
3. **Extension fields: a clean separation** [L, `listBound_survives_baseChange_period_bound_does_not`].
   With `μ_n ⊆ K ⊊ L`, every list bound `B` with `B(B+1) < |K|` over `K` holds unchanged over `L`,
   while the Gauss periods of `μ_n` in `L` have a nonzero frequency with no cancellation at all.
   So "list bound ⇒ Gauss-period bound in the code's field" is false in the extension-field
   setting of deployed systems. Lane 21 found the same decoupling for MCA from the other side.
4. **Prime fields: the coding side is a Moebius-class invariant** [L,
   `forall_listBoundAt_moebius_iff`]; the arithmetic side is not [P, `s16_l22_moebius_orbit.py`:
   at `p = 1153` the class of `μ_16` has `E_2` from 496 to 792]. Any argument from list bounds to
   arithmetic must therefore bound the whole class at once. And a domain with **no cancellation**
   (the progression `{1..16}`, `max|η| = 0.99999 n`) has the list values of `μ_16` at `n = 16`
   for all `p ≥ 193`, and a smaller list at `p = 337` (3 against 4) [P,
   `s16_l22_domain_compare.cpp`, section 4].
5. **Small cases** [P]: over 1,242 primes at `n = 16`, list-size exceptions occur at 3 primes
   (17, 97, 337) and not at the other 54 primes with an `E_3` accident; for fixed `n` the largest
   Gauss period rises toward `n` as `p` grows while the list size falls to its characteristic-0
   value. No correlation that would support a coding ⇒ arithmetic implication.
6. **Consequence.** The (C) walls of lanes 07, 08, 10, 11, 12, 14 are walls of one sufficient route,
   not necessary conditions as far as any proved or probed implication goes. What (A)/(B) force at
   the brackets is (i) an inverse statement about rational centres (the Step A of
   `grand-challenge-theory.md`, not a character sum) and (ii) absence of mod-`p` accidents among
   short relations of roots of unity (norm-band / lattice statements, lanes 02, 03, 12, 17, 18),
   which matter only near the ceilings.

## 1. Inventory of in-tree converse and equivalence results (task 1)

| Result | Direction | Hypotheses / range | Reaches `n = 2^30` at a bracket radius? |
|---|---|---|---|
| `_R390PerFrequencyShadowEnergyConverse` [T] | sup-norm of `η_b` ⇔ DC-subtracted energy (up to `2e(log m + 1)`) | any `G ⊆ F` | arithmetic ⇔ arithmetic only; no coding object |
| `_TwoSidedCapstone.epsMCA_le_iff_worstCaseIncidenceBounded` [T] | `ε_mca ≤ B/q` ⇔ worst-case bad-scalar count `≤ B` | any code | coding ⇔ coding (incidence of syndrome balls), no period |
| `FarCosetExplosion.epsMCA_ge_far_incidence` [T] | `ε_mca ≥` far-line incidence / `q` | any code | incidence of syndrome **balls** in `F^n/C`, no period |
| `IncidencePeriodBridge` [T] | incidence `I(s₀,s₁)` = sum of periods | ambient space `V = F` (one-dimensional) | degenerate: `I = |G|` for every far line (file says so) |
| `CharSumDeltaStarBridge`, `_WallCapstone` [T] | periods ⇒ `δ*` floor | naive budget `|G| + qB ≤ qε*` | sufficiency only, and vacuous at the prize budget (file says so) |
| `_OneWallTwoFaces` [T] | moment face and incidence face each suffice | abstract | records that **no** bridge exists |
| `ReciprocalEnergyFailure` [T] | low order-4 energy alongside MCA failure | one reciprocal (Moebius) chart at a 246-bit prime | energy small does not give MCA; the converse direction of this lane's item 4 |
| lane 12, `paley-prize-bridge.md` [T, written] | every Paley↔RS link | sponsor regime | links run list ⇒ Paley, or other codes, or `k+1`, `k+2` agreements |
| `puncture-transfer.md` [T] | MCA safety ⇒ list safety, same budget | `2^128 ≤ q ≤ 2^229`, `n ≤ 2^30` | yes; so everything (B) forces, (A) forces in that range |
| this lane, Part 1 [L] | list bound ⇔ top-coefficient fibre bound | monic words of degree `t ≥ k`, any field | yes, but the fibre is a `t - k > 4,194,303`-condition window |

No in-tree theorem goes from a coding statement to a bound on `η_b` or `E_r` of `μ_n`. Lane 12's
Proposition B (list at a rational centre = fibre count of the power-sum map, written proof) is
the statement of Part 1 below, here kernel-checked.

## 2. Lean results (task 4)

All in `ArkLib/Research/ProximityGap/Frontier/_S16L22NecessityAudit.lean`. Commits: `2b91f7aa96`
(Parts 1–2, previous worker), `80a215ad25` (Parts 3–4), `98988e9f53` (roots-of-unity instance). `#print axioms` for all 15:
`[propext, Classical.choice, Quot.sound]`.

**Part 1. Lists are fibres of the top coefficients** (any field, any domain).
- `card_topFibre_le`: a list bound `B` at agreement `t` bounds the fibre
  `{T ⊆ D, |T| = t : deg(W - loc T) < k}` by `B`, for every polynomial `W`.
- `listBoundAt_iff_card_topFibre_le`: for `W` monic of degree `t ≥ k`, equivalence.
- `card_sumFibre_le`: agreement `k + 1`: the `(k+1)`-subsets with sum `s` are at most `B`.
- `card_pullbackFibre_le`: quotient amplification through any `Q` with fibres of size `≥ c`.

**Part 2. Base change** (`K ⊆ L` finite, `D ⊆ K`).
- `listCount_le_baseChange`, `listCount_baseChange_le` (`B(B+1) < |K|`): list bounds over `K` and
  over `L` coincide. Proof: a `K`-linear functional separating `B + 1` codewords (found by counting,
  `exists_separating_functional`) projects an `L`-list injectively into a `K`-list.
- `exists_ne_zero_period_eq_card`: if `|K| < |L|`, every additive character of `L` has a nonzero
  frequency `b` with `∑_{x ∈ D} ψ(bx) = |D|`.
- `listBound_survives_baseChange_period_bound_does_not`: both together.

**Part 3. The one-condition consequence through a quotient, in energy form.**
- `listBoundAt_mono`, `coeff_sumWord_sub_loc` (helpers).
- `card_sumFibre_pullback_le`: `Q` of degree `d ≥ 1`, every `y ∈ Y` with `≥ c` preimages in `D`,
  `m ≥ 1`. A list bound `B` at the code's own dimension `k = m·d` and agreement `(m+1)c` for
  `(X^{m+1} - sX^m) ∘ Q` gives `#{T ⊆ Y : |T| = m+1, ∑T = s} ≤ B`. For `D = μ_n`, `Q = X^d`,
  `Y = μ_{n/d}`, `c = d`: errors `e = n - k - d`.
- `card_sumFibre_rootsOfUnity_le` (with `le_card_pow_fibre`): the same with explicit parameters:
  `ζ` a primitive `d·n'`-th root of unity in any field, `D = {ζ^i}`, `Y = {ζ^{d i}}`, `k = m·d`,
  agreement `(m+1)·d`; the fibre hypothesis is proved.
- `card_equalSumPairs_le`, `card_equalSumPairs_le_of_listBound`: hence
  `#{(T, T') : ∑T = ∑T'} ≤ B · C(|Y|, m+1)`, a restricted additive energy of the **small** group
  `μ_{n/d}` at depth `m + 1`.

**Part 4. Moebius invariance** (any field; prime fields included).
- `forall_listBoundAt_image_add_iff`: translation (codeword `f ↦ f(X + c)`, Mathlib `taylor`).
- `forall_listBoundAt_image_inv_iff` (`k ≥ 1`, `0 ∉ D`): inversion (codeword `f ↦ X^{k-1} f(1/X)`,
  Mathlib `reflect`; the word is twisted by `x^{k-1}`).
- `forall_listBoundAt_moebius_iff` (`k ≥ 1`, `c ∉ D`): the RS codes on `D` and on
  `{1/(x - c) : x ∈ D}` satisfy exactly the same uniform list bounds at every agreement.

What these do **not** say. None bounds a list or a period at production. Part 2 does not apply to
prime fields. Part 4 does not say that any particular Moebius image of `μ_{2^30}` has large
periods; the arithmetic spread along the class is probe evidence at `n = 16` only (section 4).
For MCA, the in-tree `MCAEquivariance.mcaEvent_rs_rotate` and `MCAMobius.mcaEvent_rs_inversion`
[T] give the dihedral part; invariance of MCA under a general Moebius map follows from monomial
equivalence of the two codes (lines map to lines, agreement sets are preserved) [A], not
formalized here.

## 3. What the list bound forces at production parameters (tasks 2, 4) [P + A]

`scripts/probes/s16_l22_quotient_necessity.py` (pure stdlib, output
`_out_s16_l22_quotient_necessity.txt`) evaluates Part 3 at `n = 2^30`, rates 1/2–1/16, every
`d = 2^b` with `d | k`, and the four regimes of `full-prize-review.md`: first designated prime
(`B = 2^30`), second (`2^31`), BLS12-381 scalar prime (`2^126.86`), primes just below `2^256`
(`2^127.99`). For each row it computes `C(n', m+1)` (`n' = n/d`), the largest
characteristic-zero fibre `F0(n', t) = C(n'/2 - s₁, (t - s₁)/2)`, `s₁ = t mod 2` (2-power roots of
unity: vanishing sums are unions of antipodal pairs; formula checked against brute force for
`n' ≤ 16`), and the norm bound `(2n')^{n'/4}` above which no mod-`p` accident exists [A: a
difference of two subset sums is `∑_{i < n'/2} c_i ζ^i`, `c_i ∈ {-2..2}`; Parseval over the
`n'/2` embeddings and AM–GM give `|N| ≤ (∑ c_i²)^{n'/4} ≤ (2n')^{n'/4}`, while a nonzero element
of the degree-one prime above `p` has norm `≥ p`].

Classes: `vacuous` (`C ≤ B`: the forced statement holds for every set), `ceiling` (`F0 > B`: the
list bound fails at that `e`, since the `F_p` fibre contains the characteristic-0 fibre),
`provable` (nontrivial, `F0 ≤ B`, `p` above the norm bound: true by Lam–Leung), `arithmetic`
(nontrivial, `F0 ≤ B`, `p` below the norm bound).

Summary over all regimes, rates and `d` (class, position of `e` in the list bracket):

| class | inside bracket | below floor | at/above ceiling |
|---|---:|---:|---:|
| vacuous | 54 | 12 | 10 |
| ceiling | 0 | 0 | 348 |
| provable | 0 | 0 | 6 |
| arithmetic | 0 | 0 | 10 |

So every nontrivial additive consequence of a list bound through these families sits at a radius
where the list bound is already false. Example rows (first designated prime): rate 1/2, `d = 2^24`,
`e = 520,093,696`, 33-subsets of `μ_64`: `C = 2^60.6`, `F0 = 2^28.2 ≤ 2^30`, norm bound
`2^112 < p` (provable); the list ceiling there is 494,925,579. Rate 1/4, `d = 2^23`,
`e = 796,917,760`: `F0 = 2^48.4 > 2^30`, a ceiling, matching the order of the sponsor-table
ceiling 796,917,761. These quotient families are the reserved-fibre ceiling constructions seen
from the other side.

Mod-`p` accidents in practice [P, `s16_l22_subset_sum_accidents.cpp`]: exact subset-sum fibres of
`μ_8` and `μ_16` in `F_p` for every `p ≡ 1 mod n'` up to 20,000 and 2,100,000 (19,478 primes for
`μ_16`). Accidents (a fibre above `F0`) occur at 1 prime for `μ_8` (17) and 35 primes for `μ_16`,
the largest 4801, far below the norm bound `2^20`.

**Deeper windows are not additive.** With `j ≥ 2` conditions the forced statement is a bound on
joint fibres of `(e_1, ..., e_j)`, equivalently (Newton, `char F > j`) of the power sums
`p_1, ..., p_j`: a statement about additive phases of degree `≤ j` (lane 12, Proposition B). Its
marginal on `e_1` alone is a bound `B · p^{j-1}`, vacuous [A]. At the bracket radii on `μ_n`
itself `j = n - k - e > 4,194,303` (rate 1/16 sponsor list ceiling; 12,582,916 at rate 1/2).

## 4. Exact small cases (task 3) [P]

**Sweep.** `s16_l22_small_cases.cpp` (previous worker, commit `2a503ba69c`): `n = 16`,
`(k, e) ∈ {(8,5), (10,4), (6,6), (12,3)}`, all 1,188 primes `p ≡ 1 mod 16` below `10^5` plus 54
log-spaced primes up to 974,198,593; exact largest list `L(e)` over all words (Hankel method,
cross-checked by brute force, `_out_s16_l22_bruteforce_check.txt`), configuration count `W`, `E_2`
to `E_5`, and `max_b |η_b|`. Analysis in `_out_s16_l22_analyse_small_cases.txt`:

- `(8,5)`: `L = 3` at 1,239 primes; `L = 4` at 97 and 337; `L = 6` at 17. `E_2` accidents at 17,
  97, 113, 193, 257, 337: three of six change `L`. 57 primes have an `E_3` accident; 3 change `L`.
  Configuration accidents with `E_2 = E_3` at the characteristic-0 value: 1201, 1553, 2593.
- `(10,4)`: `L = 5` except `L = 11` at 17. `W` differs from characteristic 0 at 998 primes up to
  237,857 without any change of `L`. A Fisher test associates `E_4` accidents with `W`
  accidents in `[10^4, 10^5)` (p < 0.001); neither affects `L`.
- `(6,6)` and `(12,3)`: `L` constant at all 1,242 primes, while 53 and 50 primes have energy
  accidents.
- Gauss periods: `max |η_b|/√n` grows with `p` (mean 0.99 below 100, 3.77 in `[10^6, 2·10^7)`,
  trivial bound 4) while `L` falls to its characteristic-0 value. Opposite directions.
- Base change (`F_{p^2}`, 36 rows with `μ_16 ⊆ F_p`): `(L, W, degenerate)` identical to the prime
  field in all 36, and `max |η| = n` exactly in all 36 (Part 2, observed).

**Moebius class** [P, `s16_l22_moebius_orbit.py`, commit `b98d1faa72`, rerun bit-identical]:
`D_c = {1/(x - c)}` has the list profile of `μ_16` (Part 4, and confirmed by
`s16_l22_domain_compare.cpp` with `DOMAIN=moeb5` at 97 and 337). Along the class: `p = 97`:
`E_2 ∈ [984, 1104]`, `max|η|/√n ∈ [1.66, 2.26]`; `p = 337`: `E_2 ∈ [608, 912]`,
`max|η|/√n ∈ [2.08, 2.55]`; `p = 1153`: `E_2 ∈ [496, 792]` (18 values, from the Sidon value
`2n² - n` up). `μ_16` is never the energy minimiser of its class.

**Domain comparison** [P, `s16_l22_domain_compare.cpp`]: exact largest list `L` at `n = 16`, `(k,e) ∈ {(8,5), (10,4)}`, ten primes from 97 to
974,198,593, five domains: `μ_16`, the progression `{1,...,16}`, three random 16-sets
(`_out_s16_l22_domain_compare_n16.txt`, runner `s16_l22_domain_compare_run.sh`). Values of `L` at
`p ≥ 12289` (characteristic-0 regime):

| domain | `L(8,5)` | `L(10,4)` | `max|η|/√n` at `p = 12289` | `E_2` |
|---|---:|---:|---:|---:|
| `μ_16` | 3 | 5 | 3.03 | 720 |
| progression `{1..16}` | 3 | 5 | 3.99999 (no cancellation) | 2736 |
| random (3 seeds) | 2 | 2 (at `p = 974,198,593`) | 2.72–2.87 | 496–504 |

The progression has the same `L` as `μ_16` at every prime `≥ 193` for `(8,5)` except `p = 337`,
where its list is smaller (3 against 4), and at every prime `≥ 113` for `(10,4)`, with Gauss period `0.99999·n` and the largest energy of the five. Random sets
have smaller lists and the smallest energy. So among these domains the list excess over random is
shared by the two orbits of one-parameter subgroups of `PGL_2` (dilations: `μ_16`; translations:
the progression), whose periods and energies are at opposite extremes; it does not track
cancellation. Consistency check: `DOMAIN=moeb5` reproduces the `μ_16` values at 97 and 337.
Small `n`, small field sizes: evidence about which statistics matter, not about production.

## 5. Forward constructions (task 2) [A + P]

- **Large Gauss period ⇒ coding object?** Over `F_{p^2}` with `μ_n ⊆ F_p` the period is `n` at
  `p - 1` frequencies and the lists are the base-field lists (Part 2). Over `F_p` the progression
  `{1..16}` has essentially no cancellation and the same list profile as `μ_16` (section 4). A large
  period does not by itself produce a large list.
- **Excess additive relations ⇒ coding object?** One-condition relations give lists only at
  agreement `k + 1`, or through a quotient at `e = n - k - d` (Part 3); at `n = 2^30` these sit at
  or above the ceilings (section 3), where they are the known ceiling constructions. Lanes 03 and
  17/18 study the deeper relation types (split pencils, `k`-term vanishing sums); their accident
  primes are norm-bounded.
- **Subfield mechanism (lane 10) in an extension field** is exactly Part 2: it destroys
  cancellation and leaves lists unchanged. Lane 21: in that setting the MCA threshold is set by a
  base-field list effect (CS25 pole line), not by periods.

## 6. Consequence for the campaign (task 5) [A]

- **Artefacts of the route.** The (C) walls of lanes 07, 08, 10, 11, 12, 14 are walls of the route
  `(C) ⇒ (A)/(B)`. No proved or probed implication runs back from (A)/(B) at a bracket radius to
  any Gauss-period or energy bound on `μ_n`; over extension fields the implication is false
  (Part 2), and over prime fields any such argument must be Moebius-invariant (Part 4). The
  in-tree sufficiency route is itself vacuous at the prize budget (`CharSumDeltaStarBridge`).
- **What is necessary instead.** (i) At rational centres the lists inside the windows are
  characteristic-0 objects (lane 12, Proposition A, from `LowDegreeCenterListRigidity`); keeping
  the floors where they are needs an inverse theorem (an over-budget list comes from a rational
  centre), which is a statement about rational functions, not about character sums. (ii) Near the
  ceilings (`r/n` below about 0.061 in the sponsor regime) field arithmetic can enter, and it
  enters as **absence of mod-`p` accidents among short relations of roots of unity**: lattice
  short-vector statements (lane 02 norm band, lane 03 accident censuses, lanes 17/18). Those are
  the walls that are necessary for (B) near the ceilings, in the weak form "no unexpected short
  vanishing sum mod `p`", and they are much weaker than square-root cancellation.
- **For (A).** For `2^128 ≤ q ≤ 2^229`, MCA safety implies list safety with the same budget
  (`puncture-transfer.md` [T]), so everything above applies to (A) in that range. Collaborative
  decoding failure (lane 23) is a different condition from MCA badness and adds no arithmetic.

## 7. Refuted or closed routes

- "List bound ⇒ Gauss-period bound in the code's field": false over every proper extension with
  `μ_n` in the base field, for every `B` with `B(B+1) < p` [L].
- "Domain-uniform list bound ⇒ domain energy or period bound": refuted at `n = 16` by the Moebius
  class and by the progression `{1..16}` [L for the invariance, P for the arithmetic].
- "Additive (one-condition) consequences of a list bound bite inside a bracket at `n = 2^30`": no,
  0 of 66 inside/below rows are nontrivial [P + L].
- "Accident primes for energy are accident primes for lists": no correlation at `n = 16`; 3 of 57
  `E_3`-accident primes change `L` [P].

## 8. Open leads, ranked

1. **(Most useful) An inverse theorem at the list floors** (Step A of `grand-challenge-theory.md`):
   an over-budget list at a floor radius comes from a rational centre. This lane shows it is the
   necessary content there, and it has no character-sum component.
2. **Accident-free range for the deeper quotient windows** (`j ≥ 2` conditions on
   `(m+j)`-subsets of `μ_{n/d}`): a norm bound in the style of section 3 for power-sum windows
   would show which ceiling-band radii are characteristic-0 statements. Overlaps lane 02.
3. Why do the two one-parameter-subgroup orbits (`μ_n`, progressions) share list excess over
   random domains at `n = 16`? A structural explanation (configurations invariant under the
   subgroup) would say which part of the `μ_n` list profile is "orbit" and which is arithmetic.
   Probe-level only so far.
4. Formal MCA analogue of Part 4 (general Moebius maps, not only the dihedral ones in tree). Low
   value: it would not change the verdict.
