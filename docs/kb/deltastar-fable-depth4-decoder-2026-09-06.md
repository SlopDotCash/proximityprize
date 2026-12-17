# δ* — depth four of the maximal-cancellation decoder ladder is discharged (lane depth4-decoder, 2026-09-06)

Tracker: SlopDotCash/proximityprize #164 (CORE / production completion).  Lane: Fable
`depth4-decoder`, branch `claude/fable-depth4-decoder-2026-09-06`.
Lean: `ArkLib/Research/ProximityGap/Frontier/_FBDepthFourSectorDischarge.lean`.
Probe: `scripts/probes/fb_depth_four_sector.py` → `scripts/probes/_out_fb_depth_four_sector.txt`.

Classification (dossier v4 §6 vocabulary): **unconditional components** (axiom-clean Lean
theorems, the production depth-four sector bound and its centered/signed forms), one
**conditional reduction** (production `DCEnergyBound` from depths `5–110` only, explicit residual
budget), **reproducible computational evidence** (exact production integer arithmetic — also
kernel-checked — plus a norm-guarded toy census and an `r`-scan).  No new refutation.  Production
`DCEnergyBound` and the CORE remain **OPEN / ON-BGK**; nothing here touches depth `≥ 5`.

## 1. The obligation, stated exactly

**Depth three (what G89 proved).**  `G89ProductionDepthThreeCollisionAbsorption.production_depth_three_collision_sector_absorbed`:
for any finite alphabet `A` with `|A| = 2^30` and injective `ι : A → B` (`B` an additive
cancellative monoid),

```text
Fintype.card (MaxCancellationCollisionSector A B ι 110 3) ≤ 219‼ · (2^30)^110 .
```

Chain: G83M maximal cancellation → G87 occurrence-correct decoder → G88 equal-sum core fiber
`|EqualSumCorePair 3| ≤ n^5` → G81 corrected padding envelope → G82 kernel comparison with the
full Wick budget.  Via the G97 bridge `depthFiber G r s ≤ |Sector(r,s)|`, this is the raw
cardinality of the depth-three slice of the equal-sum pair cube, and G97's
`production_shallow_caps_affordable` adds depths `0–2`: depths `0–3` total `2^-25.5` of Wick.

**The ladder (G96/G97/G101).**  With `q = |F|`, `n = |G| = 2^30`, `r = 110`:

```text
DCEnergyBound G 110  ⟺  Σ_{s=0}^{110} actualDepthAnomaly G 110 s ≤ q · 219‼ · n^110        (G101, exact)
actualDepthAnomaly G 110 s = q · depthFiber G 110 s − allPairsDepthFiber G 110 s             (signed, relation-weighted)
DCEnergyBound G 110  ⟸  ∀ s ≤ 110, q·depthFiber s ≤ q·cap s + allPairs s,  Σ cap s ≤ 219‼·n^110   (G96 centered consumer)
```

**Depth four (the first open decoder-side sector, per AGENTS.md 2026-08-16).**  The `s = 4`
instance of the centered hypothesis:

```text
q · depthFiber G 110 4  ≤  q · cap₄  +  allPairsDepthFiber G 110 4 ,    cap₄ affordable inside Wick.
```

Why it was open: the elementary equal-sum fiber bound `|EqualSumCorePair 4| ≤ n^7` gives a
canonical envelope `2^{+2.09}` × Wick (G82/G84 cutoff), and G95 proves that raw cardinalities
cannot satisfy the caps at *all* depths simultaneously (`n^{2r}/q ≫ Wick`), so the deep masses
must be the signed quantities above.  At depth four, however, the population allowance is
negligible: `allPairs_4 ≤ n^8 · C(110,4)^2 · 106! · n^106` (drop the equal-sum constraint) is
`≤ 2^-122 · q · cap₄` for the cap below.  So the honest depth-four obligation is the raw
inequality `depthFiber G 110 4 ≤ cap₄` with `cap₄` a *fixed fraction* of Wick, leaving the rest to
depths `5–110`.

## 2. Verdict

**(i) Provable by the canonical-slot technique — YES, and now proved.**  Four in-tree bricks were
never composed after the `_G86SharpReconstructionIdentity` build repair (DISPROOF_LOG
`[466-G87P-G87W-g86-deferral]`, 2026-07-11): the deferred weld waited for a "sharp envelope" that
G98 later supplied for the *actual* sector.

```text
depthFiber G 110 4
  ≤ |MaxCancellationCollisionSector {x//x∈G} F val 110 4|                       (G97  depthFiber_le_sectorCard)
  ≤ |EqualSumCorePair 4| · C(110,4)^2 · 106! · n^106                              (G98  card_collisionSector_le_canonical)
  = addREnergy 4 G · C(110,4)^2 · 106! · n^106                                    (G97  card_equalSumCorePair_subtype_eq_addREnergy)
  = equalSumQuadPairs G · (…)                                                     (NEW  equalSumQuadPairs_eq_addREnergy_four)
  ≤ (M+1) · n^6 · (…),   M = max_{c≠0} pairCount G c                              (G87P equalSumQuadPairs_le)
  ≤ (2^24+1) · n^6 · C(110,4)^2 · 106! · n^106  =: productionDepthFourCap          (G87W/G103F Stepanov: M ≤ 4·(2^11)^2)
```

and the kernel checks `10 · (shallowCaps₀₋₃ + productionDepthFourCap) ≤ 219‼ · n^110`.

Exact numbers (probe Part A, all integer assertions; also `norm_num`-checked in Lean):

| quantity | log₂(· / Wick) |
|---|---|
| depth-4 cap with `M = n/5` (G87P kernel value) | `−0.228` |
| depth-4 cap with `M = 2^24` (G87W Stepanov, used here) | `−3.906` |
| depth-4 cap with `M = 4n^{2/3}` (classical heuristic, not a theorem here) | `−5.906` |
| trivial fiber `n^7` canonical cap (the old cutoff) | `+2.094` |
| shallow caps depths 0–3 (G97) | `−25.478` |
| depths 0–4 together | `−3.906` (exact residual fraction `0.933290`) |

**(ii) Refutable by a countermodel — NO.**  The production statement is a theorem.  The toy
census (Part B) exercises every identity used, exactly, at 12 cells `(n, r)` with `n ∈ {4,…,16}`,
`r ∈ {4,5,6}`, at two cyclotomic-norm-guarded primes each (`p ≡ 1 (mod n)`, `p > (2r)^{φ(n)}`,
trial-division certified): `E_4 = Σ_a quadCount(a)^2`, `quadCount = pairCount ∗ pairCount`,
`E_4 ≤ (M+1)n^6`, `Σ_s allPairs_s = n^{2r}`, `Σ_s depthFiber_s = E_r`, `depthFiber_0 = allPairs_0`,
and the bridge `depthFiber_4 ≤ E_4 · C(r,4)^2 (r−4)! n^{r−4}`; all counts agree between the two
guarded primes (field-independent, i.e. characteristic-zero cyclotomic counts), while the
unguarded control `p = 17` (the G330 exceptional collision prime for order 8) gives a different
`E_4` (`987784` vs `190120`).  Toy cells are in the `r ≈ n` regime where the depth-4 cap is
comparable to the toy Wick budget (`log₂ ∈ [−4.5, +3.2]`); they say nothing about production and
are not claimed to.

**(iii) Cleaner named Prop — YES.**  `DepthFourCenteredBound G r cap` (the `s = 4` G96 instance)
follows, at every `(F, G, r ≥ 4)`, from pair-sum concentration `∀ c ≠ 0, pairCount G c ≤ M` with
the explicit cap `(M+1)·|G|^6·C(r,4)^2·(r−4)!·|G|^{r−4}` (`depthFourCenteredBound_of_concentration`).
At production shape the concentration input is the in-tree Stepanov theorem G103F
(`card_collision_le_four_sq`), so the depth-four obligation reduces to *nothing open*.

## 3. Lean results (`_FBDepthFourSectorDischarge.lean`)

All headline declarations report `[propext, Classical.choice, Quot.sound]` under
`lake env lean` (lock-free `fable-lean.sh`, private oleans of the 36-module import closure).

* `addREnergy_eq_sum_sq_sumFiber`, `card_sumFiber_four_eq_quadCount`,
  `equalSumQuadPairs_eq_addREnergy_four` — the missing identity (G95's internal fiber expansion
  exported; the word cube ↔ nested-pair bijection).
* `card_depthFourSector_le_of_concentration`, `depthFiber_four_le_of_concentration`,
  `DepthFourCenteredBound`, `depthFourCenteredBound_of_concentration` — parameter-free
  reduction at every `(F, G, r ≥ 4)`.
* `pairCount_le_stepanov_production` — `pairCount G c ≤ 2^24` for symmetric `G ⊆ ZMod p`,
  `x^{2^30} = 1` on `G`, `2^41 ≤ p` (G87W identity + G103F at `B = 2^11`).
* `production_shallow_and_four_le_tenth_wick` — kernel arithmetic: depths `0–4` use `< 1/10` Wick.
* **`production_depth_four_collision_sector_absorbed`** — the depth-four analogue of G89: the
  genuine depth-four collision sector of the production subgroup fits one full Wick budget, no
  analytic hypothesis.
* `production_centered_bound_four` (G96 form), `production_actualDepthAnomaly_four_le` (G101
  signed form, `≤ q · productionDepthFourCap`).
* **`production_dcEnergyBound_of_deep_centered_bounds`** — production `DCEnergyBound G 110` from
  centered bounds at `5 ≤ s ≤ 110` whose caps fit
  `219‼·n^110 − productionShallowCaps − productionDepthFourCap` (`≥ 9/10` of Wick).
* `rootSet`, `rootSet_symm`, `rootSet_pow`, `production_depth_four_rootSet_absorbed`,
  `production_dcEnergyBound_rootSet_of_deep_centered_bounds` — the concrete root set
  `{x : x^{2^30} = 1}`; only the standard cyclic-group root count `|rootSet| = 2^30` (true whenever
  `2^30 ∣ p − 1`) is left as a hypothesis, as in G87W/G89.

## 4. Scaling and honest scope

* **Production-point specific.**  Probe Part C (`n = 2^30`): the Stepanov cap fits Wick for
  every `r ≥ 106` (`r = 100`: `+5.47`; `r = 110`: `−3.91`; `r = 158`: `−49.5`); the `n/5` cap fits
  exactly from `r = 110`.  The prize depth is `r ≈ ln q ≈ 110`, so the discharge holds at the
  moment order the sup-norm optimization actually uses, with a thin `2^-3.9` margin; a lower
  moment order (`r ≤ 105`) would need the true concentration (`ρ ≤ 10` in the G103F probe;
  `4n^{2/3}` classically), not the formal `2^24`.
* **Depth five is the wall.**  G102 proves no envelope in `(cardinality, pair-sum concentration)`
  can absorb depth five (interval×Sidon hybrid exceeds the depth-5 budget by `> 2^16` at exactly
  the Stepanov level), and G95 forces the deep masses to be the signed `q·fiber − population`
  quantities.  The residual obligation is therefore: centered bounds at `5 ≤ s ≤ 110` with caps
  summing to `≤ 0.933 · 219‼ · n^110`.  This is the CORE square-root-scale face in the depth
  dialect; nothing here bounds it.
* The `2^-122` negligibility of the depth-four DC allowance is an arithmetic remark (probe), not a
  Lean theorem (a population-sector decoder bridge would be needed); it is not used anywhere —
  the Lean centered/signed forms follow from the cap bound and `allPairs ≥ 0` alone.
* Subgroup facts `−G = G`, `x^{2^30} = 1`, `|G| = 2^30`, `2^41 ≤ p` are hypotheses satisfied by
  the adversarial order-`2^30` subgroup at every prize prime (`p ≡ 1 (mod 2^30)`, `p ≥ 2^158`).

## 5. Reproduction

```bash
# Lean (lock-free; build the 36-module closure into a private olean dir first, in the order of
# scratchpad depth4-chain.txt, then):
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/_FBDepthFourSectorDischarge.lean
# Probe (exact integers; ~10 s):
nice -n 10 python3 scripts/probes/fb_depth_four_sector.py
```
