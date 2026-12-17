# Swarm 2026-12-16 — open leads

At most eight leads, deduplicated across the lane reports under [`reports/`](reports/) and
ranked by expected value for moving a bracket of target (A) or (B) on a field the prize admits.
The prize contract covers every finite field with `q < 2^256`. The sponsor bracket table covers
the primes `P_BLS ≤ p < 2^256`. Lanes 22 (necessity audit) and 24 (rigidity band) are running
and are not re-proposed here.

One finding frames the ranking: **no lead below narrows a cell of the prime-field bracket table
except lead 2**, and lead 2 is main-line work that no swarm lane attempted. Leads 1, 3, 4 and 5
concern extension fields. Leads 6 to 8 give nothing for the brackets.

Priors are the lane's own where a lane gave one, and otherwise this synthesis's estimate,
marked as such. Leads 1, 3, 6, 7 and 8 combine results from two lanes that neither lane
combined. They rest on readings and arithmetic done for this file, not on new Lean or probes.

---

## 1. Field-generic Lean MCA floors on every field of order at least P_BLS

**Statement.** Let `F` be a finite field with `BlsScalarSubgroup.P ≤ |F| < 2^256` and
`prizeDimension j ≤ ringChar F`, and let `D : Fin (2^30) ↪ F` be any injection. If
`RankReview.mcaAnswer D prizeThreshold (prizeDimension j) = some e`, then
`PositiveJetCoverMca.safe j + 1 ≤ e`. Concretely the floors are 334,447,657 / 576,430,942 /
739,320,307 / 847,967,371. The named instance is Goldilocks⁴: `GaloisField (2^64 − 2^32 + 1) 4`,
order about `2^256 − 2^226`, characteristic about `2^64`.

**Rests on.** Main's `FieldSizeProjection.binary_bound` (commit `811e2b5d2c`), which lane 19
audited, and lane 21's extension-field tables. `binary_bound` proves
`epsMCA ≤ 2^-b` at radius `mcaRadius j = PositiveJetCoverMca.safe j` for any finite field with
`ringChar F ≥ k` and `⌊P_BLS/2^128⌋·2^b ≤ |F|`. It has no condition on the shape of the grid.
`⌊P_BLS/2^128⌋·2^128 ≤ P_BLS`, so `b = 128` holds whenever `|F| ≥ P_BLS`; for Goldilocks⁴ the
arithmetic gives `b = 129`. What is missing is the glue to the operational answer:
`SponsorRegimeBracket.mca_floor_of_safe` is stated for `ZMod p` only. It needs a finite-field
version, plus `epsMCA_eq_mcaError`, which is already field-generic.

**Why untried.** `FieldSizeProjection` is on `main` but not on the integration branch. Lane 21
worked on that branch. Its field table (§8.4) says that above Johnson, proven MCA floors exist
only for prime fields, and it lists only Johnson-range published floors for `|F| ≥ 2^221`:
314.4M–314.5M / 536.8M–536.9M / 694.1M / 805.3M. Lane 19 audited `FieldSizeProjection` but read
it only at the two named primes, where it gives 31 and 32 bits. Main's
`field-size-projection.md` says that its hypotheses allow extension fields, but no theorem
instantiates them or states an `mcaAnswer` floor.

**What it gives.**

- A Lean MCA floor on Goldilocks⁴ and on every other admissible field of order in
  `[P_BLS, 2^256)`. It sits about 20M / 40M / 45M / 43M errors above the Johnson-range floors in
  lane 21's table.
- With the field-generic Lean ceilings (`McaPoleProduction.production_all`,
  `SponsorPaddedDeepMca.production`), Goldilocks⁴ would get the same Lean MCA bracket as the
  prime fields, for example [334,447,657, 520,093,680] at rate 1/2.
- At rate 1/4 lane 21's probe-only CS25 ceiling for Goldilocks⁴ is 791,360,787.
- The prime-field table does not change.
- The list analogue (target B) would need the same generalisation of `FlagBlsHalf104.safe`,
  `FlagBlsEighth.safe`, `FlagBlsSixteenth.safe` and `LowerRateExchange`. They are stated for
  `ZMod p`, with a budget check `budget ≤ P/2^128`; whether their proofs use more than that was
  not checked.

**Prior.** Synthesis estimate: about 70% for MCA, because the floor glue looks field-generic but
was not read line by line. About 40% for the list side.

## 2. Formalise the written prime-field floors

**Statement.** End-to-end Lean theorems `written floor ≤ e` for `mcaAnswer` and `listAnswer`,
for every prime `P_BLS ≤ p < 2^256`. The MCA floors are 344,548,886 / 588,103,005 / 751,767,825 /
860,030,152; the list floors are 351,392,825 / 599,662,225 / 763,069,706 / 869,444,372.

**Rests on.** Lane 19's audit (§1 item 2, §3). Every written floor moved in the audited range is
UNVERIFIED-WRITTEN. The attached Lean files (`PrizeEighth`, `PrizeSixteenth`, `PrizeCascade`,
`RetainedCascade` and others) prove arithmetic and counting lemmas only. None of them states an
`epsMCA` or `Lambda` bound.

**Why untried.** It was outside every swarm lane. It is main-line work on the geometric steps of
the notes. At half rate `full-prize-review.md` already records that the graded third-order Lean
proof gives 77 bits through 344,548,885 errors and that 128 bits needs additional geometry.

**What it gives.** It is the only lead that narrows the prime-field table: the MCA brackets by
10.1M–12.4M errors and the list brackets by 6.4M–9.1M (lane 19). No cell closes.

**Prior.** Lane 19 gives none. Synthesis estimate: about 15% per rate for a lane-sized effort,
lower at half rate because of the recorded geometric gap.

## 3. A re-budgeted cover certificate for extension fields just below P_BLS

**Statement.** For `F = F_{p0^8}` with `p0 = 3·2^30 + 1` (order `2^252.68`, budget
`⌊|F|/2^128⌋ ≈ 2^124.68`), and for `M31^8` (`2^248`, budget about `2^120`): find a
positive-jet cover profile whose exceptional-scalar count fits that budget at radii `r_j`
somewhat below `safe j`. Then conclude `epsMCA ≤ 2^-128` at `r_j` by the argument of
`FieldSizeProjection.absolute_error`.

**Rests on.** Lane 21 lead 2 (about 10%: an extension-field MCA floor above Johnson, by porting a
main-line safety proof to characteristic about `2^31.6`). Also main's `absolute_error`. Lane 21's
F_{p0^e} ceilings (§2.3 of LEDGER.md).

**Why untried.** Lane 21 named the characteristic as the obstacle. `absolute_error` needs only
`ringChar F ≥ k`, and `p0 ≥ 2^29`, so the obstacle is the count. The present count
`⌊P_BLS/2^128⌋ = 2^126.86` gives `binary_bound` 125 bits on `F_{p0^8}` (synthesis arithmetic:
`limit·2^125 ≤ p0^8 < limit·2^126`) and 121 bits on `M31^8`.

**What it gives.**

- The first above-Johnson Lean MCA floor on these fields, against lane 21's certified CS25
  ceilings for `F_{p0^8}`: 502,974,254 / 776,368,177 / 919,327,038 / about 993,615,008.
- The size of the radius loss from a budget about 4.5 times smaller is unknown.
- The prime-field table does not change.

**Prior.** Synthesis estimate: about 30%. It depends on whether the cover profile in
`PositiveJetCoverMca` can be regenerated for another budget, which was not checked.

## 4. Do the designated-prime constructions transfer to F_{p0^5}?

**Statement.** Let `F = F_{p0^5}` (order `2^157.9`, budget `B ≈ 0.949·2^30`) with the
base-field domain `μ_{2^30} ⊂ F_{p0}`. Does `F` have more than `B` MCA-bad scalars at at most
313,174,699 errors at rate 1/2, and correspondingly at 480,946,859 / 536,870,912 / 536,870,912?
These are the designated prime 1's Lean ceilings from `DesignatedPrimeJohnson.first_four`
(septic cores and the KKH26 evaluation code).

**Rests on.** Lane 21 lead 3, together with lane 21's `card_bad_scalars_le`. Base-valued lines
have at most `|K| = p0 ≈ 3·2^30` bad scalars, which is above `B`, so the cap does not exclude
them at `e = 5`. For `e ≥ 6` the budget `2^61.5` exceeds `p0`, so `e = 5` is the only extension
degree where this construction class is still open.

**Why untried.** Lane 21 raised it in its second pass and left it unsettled.

**What it gives.** If it transfers, the `F_{p0^5}` MCA ceiling at rate 1/2 drops from
502,974,251 (certified probe) to about 313M, and similarly at the other rates. `F_{p0^5}` has no
MCA floor at all (`n/|F| = 2^-127.9`), so this alone produces no bracket.

**Prior.** 5% (lane 21).

## 5. Close the kernel-checked F_{p0^6} ceilings to their certified values

**Statement.** `epsMCA_pole_ceiling_p0_sextic` and its three siblings at the certified counts
502,973,390 / 776,367,361 / 919,326,371 / 993,614,487. Today they are at 503,054,336 /
776,470,528 / 919,601,152 / 993,787,904.

**Rests on.** Lane 21 lead 1 and §8.2. The obstacle is a lower bound on `C(2^30, t)` without
4096-block superadditivity: a Robbins-bound lemma that `norm_num` can check, or a 32768-block
(about 502,988,800 at rate 1/2, if the kernel handles `32768!`).

**Why untried.** Lane 21 stopped at the 4096-block `decide` proofs.

**What it gives.** 80,946 / 103,167 / 274,781 / 173,417 errors off the Lean ceilings of one
extension field. Nothing for the prime-field table.

**Prior.** 15% (lane 21).

## 6. Lane 12's computed pair structure inside lane 07's bilinear chain, at the designated primes

**Statement.** At `P1`, `P2` and the G139 prime, lane 12's computed `PhiWindowInjective`
gives, through `phiWindowInjective_iff_additiveEnergy_eq`, `T2 = 3n² − 3n` and `r2(c) ≤ 2` for
every `c ≠ 0`. Feed this into `production_depth5_of_bilinearSzT`. Its side condition
`C·T2 ≤ 2^74` becomes `C ≤ 2^12.4`.

**Rests on.**

- Lane 07 §5. The logged Lewko transfer has constant `C ≈ 1728·a·b`, with `a ≈ 84` levels of
  `r2` and `b ≈ 114` levels of `r3`. Lane 07 writes that `r2` takes few values only if
  `max r(c ≠ 0) = 2` is proved, which is a `T2` statement.
- Lane 12 (summary items 1–2; LEDGER.md §2.1) computed exactly that statement at three moduli.

**Why untried.** The two lanes ran in parallel.

**What it gives.**

- With `r2` off zero in `{1, 2}` plus the value at zero, `a` drops to about 3. Then
  `C ≈ 1728·3·114 ≈ 2^19.2` (synthesis arithmetic), still about `2^6.8` above `2^12.4`.
- Collapsing `b` as well would need bounded `r3` away from a small set, essentially "no
  six-term relations on `μ_{2^30}`". Lane 12's lead 3 says no method decides this, and its
  heuristic expected count is `2^-12`.
- Even with `b` of a few levels, `1728·3·b` stays above `2^12.4`: by about `2^1.5` at `b = 3` and `2^2.5` at `b = 6`.
  The route would also need a constant-factor improvement in the dyadic step.
- Nothing for the brackets. At best, depth five of the (C) ladder at two named primes,
  conditional on a computation.

**Prior.** Below 2% (synthesis estimate). It is listed because it is the one place where a
computed fact at the prize primes enters a Lean consumer directly.

## 7. Lane 18's torsion-coset engine on lane 13's unexplained μ_24 occupants

**Statement.** Every one of the 1680 primitive middle-band syzygy triples on `μ_24`, `d = 8`
(lane 13), of which 1056 have trivial dihedral stabiliser, lies in an explicit union of
torsion-coset families. The families would be computed as lane 18 computed Theorem A, by
intersecting maximal cosets, with the minimal vanishing sums of 24th roots of unity in place of
the antipodal pairs of the 2-power case.

**Rests on.** Lane 13 open lead 1. In the one inspected example, `B` and `A ∪ C` are invariant
under `x ↦ −x` while `A` and `C` are not. Lane 18 Theorem A found an asymmetric family T
(trivial stabiliser) that symmetry enumeration missed.

**Why untried.** Lane 18's engine relies on Lam–Leung for 2-powers. At `n = 24` the vanishing
sums include 3-term relations (Conway–Jones), so the engine needs extending.

**What it gives.** Nothing for the brackets: lane 13 places the whole syzygy picture on the
already-dead rate-1/2 strip route. It would explain a census.

**Prior.** Synthesis estimate: about 25%.

## 8. Exact accident-prime sets from lane 20's resultant divisibility

**Statement.** For `n = 32, 64`, the primes `p ≡ 1 (mod n)` at which IL_3 fails mod `p`
(lane 18), and the two-congruence accident primes on `μ_64` (lane 17), are exactly the prime
divisors of an explicit finite list of resultants. This would be Lean-certified in the style of
`exists_collision_iff`, using `prime_pow_card_dvd_patternResultant` (lane 20) for one direction.

**Rests on.** Lane 18 open lead 3 (an explicit transfer threshold for IL_3). Lane 17's complete
accident lists on `μ_64`. Lane 20's root-multiplicity theorem, which turns a vanishing pattern
into `p^{|T|}` dividing a resultant.

**Why untried.** Each lane worked with norms or sweeps. None used lane 20's divisibility to make
the bad-prime set exact and certifiable.

**What it gives.** Nothing for the brackets. At `n = 2^30` the same machinery gives only
almost-all-primes statements, and lane 20's quantifier check says those settle no target.

**Prior.** Synthesis estimate: about 60% at `n = 32`, lower at `n = 64` (norm sizes).
