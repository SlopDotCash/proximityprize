STATUS: DONE (stopped, superseded) — joint pinned re-optimisation of the small profiles gains 0.5–0.9M (probe) but stays 1.7–1.9M below lane 30's S16L30LargeProduction; no new production theorem; best Lean floors of this lane remain `S16L27PinnedShiftedProduction.production`

# Lane 27 — formalise one written prime-field floor (written-floor-formalisation)

Evidence labels: **[L]** axiom-clean Lean theorem in this branch or on `main`; **[P]** probe
(script + recorded output); **[W]** written argument only. Nothing here closes a cell; every cell
stays a bracket.

## Task 0 — choice of cell (2026-12-17, base `57e804487a`)

**Cell: MCA, rate 1/16** (the same engine also serves 1/8, 1/4, 1/2; see below).
Current state on `main` (`full-prize-review.md`, `bounds-2026-12-17.md`):

| Cell | Lean floor (first failure ≥) | Lean theorem | Written floor | Gap |
|---|---:|---|---:|---:|
| MCA 1/16 | 848,161,506 | `CubicParentMca.production` | 860,141,825 | 11,980,319 |
| MCA 1/8 | 739,421,221 | `CubicParentMca.production` | 751,767,825 | 12,346,604 |

Why this cell and this step:

- Every written MCA floor at every rate sits on the same chain, whose **first** link above the
  Lean V4 bracket is `sponsor-mca-interpolation-progress.md` ("shortened cuts"): after
  interpolation, on a component whose witnesses share `h` sites, the next agreement cut only
  needs the `k-h` Taylor coefficients of the quotient by the locator of those sites, so each
  cut costs `(k-h)(n-h)/(A-h) ≤ kn/A` instead of the dimension-sensitive product
  `∏ (n-k+j+1)/(A-k+j+1)` used by the Lean engine
  (`PowerBatchedSharpRegularAgreement`, `dimensionSensitiveIncidenceProduct`).
  Every later written note (prolonged jets, fixed-scalar tangents, Hilbert cuts, … ,
  `sixteenth-scaled-windows.md`) modifies this base. No written floor can be formalised end to
  end without this step, so it is the step "closest to Lean" for all rates.
- `main` already formalised the shortened cut **for list decoding only**
  (`0705d7783f`, `a3d094fac6`, `9f707c1feb`: `LocalIncidence`, `PinnedTaylor`,
  `PinnedJetCuts`, `PinnedLocalTests`, `PinnedJetCount`, `PinnedBls*`). The note
  `local-pinned-jet-cuts.md` states these steps "do not give a numerical list or MCA
  threshold"; no MCA version exists on `main` (checked `git log origin/main` through
  `392b971b5f`; the parallel session's MCA work since then is on the interpolation-rank side:
  `CubicParentMca`, `ThirdTaylorParent*`).
- The parallel session is actively *raising written* 1/16 floors (`c816410154`, `5219aa2eb6`),
  not formalising them. Rate 1/16 is preferred by the brief; 1/8 is the second target.

## Task 1 — the written argument for MCA 1/16 and its Lean status

Chain (from `full-prize-review.md`, "MCA progress at length 2^30"), base first:

| # | Step (note) | 1/16 floor after step | Status |
|---|---|---:|---|
| 0 | V4 bracket (`SponsorRegimeBracketV4`) | 843,055,105 | [L] |
| 1a | tilted interpolation count with block covers (`sponsor-mca-interpolation-progress.md` §1, §6) | — | [L]-analogue: Lean uses its own, stronger certificates (`PositiveJetCover*`, `CubicParent*`) |
| 1b | monomial-region embedding of degree `D_*=3Hq²(2v-q)` (§2) | — | [W]; library has bidegree (`affineDegree_comap_bidegreeMap_span_singleton_le`) and capped-bidegree mixed volumes, not the index-capped region |
| 1c | shortened Taylor cut, price `(k-h)(n-h)/(A-h) ≤ kn/A` (§3) | — | [W] for MCA; [L] for list (`PinnedLocalTests.local_tests`, `LocalIncidence.card_le`) |
| 1d | singular stages on a lower-dimensional cut (§4) | — | [L]-analogue: `SeparantChain`, `ClassCapMixedChain` |
| 1e | several profiles, gcd and residual intersection (§6) | 852,680,511 | [W] |
| 2 | prolonged jets: graph of `P'''`, Segre product (`mca-prolonged-jets.md`) | 853,145,779 | [W] |
| 3 | fixed-scalar tangents (`mca-fixed-scalar-tangents.md`) | 854,083,335 | [W]; `McaJetTangent` proves the polynomial linearisation lemmas only |
| 4–22 | component descent, quotient, third quotient/flags, two-stage, multiplicity transfer, higher variation, adaptive contact, Hilbert cuts, separant, capped rank, mixed orders, graph components, small surfaces, signed minor, sixteenth minor, sixteenth interval | 859,957,825 | [W]; attached Lean files check arithmetic only (lane 19 audit) |
| 23–27 | `pp26-sixteenth`, `pp26-clips`, `quadratic-contact-rebates`, `sixteenth-contact-windows`, `joint-linear-terminal`, `sixteenth-scaled-windows` | 860,141,825 | [W] + Lean arithmetic |

Steps 2 onward use Bézout on Segre products and graphs, projective Hilbert-function degree
bounds of non-rectangular regions and linearisation arguments for which the library has no
counterpart; lane 13 rates them "months". Step 1c is the one step with a ready library
counterpart (the list version) and it applies on top of the Lean interpolation profiles.

## Task 2 — plan and progress

Target: an axiom-clean MCA analogue of the pinned list count, then a production theorem of the
shape of `CubicParentMca.production` with the pinned stage price.

Probe (analysis only, arithmetic): `scripts/probes/s16_l27_pinned_mca_scan.py` keeps the exact
`CubicParentMca` support profiles (same rank tables) and replaces the engine's stage price by
`R^(r+1)(H b^(r+1) + (r+1) t a b^r)`, `a=2H`, `b=max(1,2(t-1))`, `R=kn/A`:

| Rate | Lean `A` now | pinned price / budget at that `A` | least `A` with pinned price | safe errors | gain |
|---|---:|---:|---:|---:|---:|
| 1/2 | 739,067,953 | 0.156 | 737,967,347 | 335,774,477 | 1,100,606 |
| 1/4 | 497,046,147 | 0.216 | 495,960,132 | 577,781,692 | 1,086,015 |
| 1/8 | 334,320,604 | 0.297 | 333,420,103 | 740,321,721 | 900,501 |
| 1/16 | 225,580,319 | 0.386 | 224,858,781 | 848,883,043 | 721,538 |

These are targets, not results, until the Lean count exists.

### Proved so far (Lean, axioms `propext, Classical.choice, Quot.sound` only)

All files are new leaves under `ArkLib/Research/ProximityGap/Frontier/`.

| Theorem | File | Commit | Content |
|---|---|---|---|
| `exists_lift`, `card_le_escape` | `_S16L27PinnedMcaIncidence.lean` | `639e4eff04` | scaled bidegree lift; local incidence where small subfamilies are paid for by linear slices |
| `jointCut_mem`, `aeval_jointCut`, `card_le_of_private_hits` | `_S16L27PinnedMcaTests.lean` | `91242ef1ed`, `9cfda3df5d` | shortened cut in joint (challenge, jet) coordinates; affine-pair escape |
| `fixed_center` | `_S16L27PinnedMcaCount.lean` | `9cfda3df5d` | fixed-centre count of regular bad line challenges ≤ `embeddedDegree r v h * (kn/A)^(r+1)` |
| `finite_bad_card_le`, `regular_exceptional`, `certificate_exceptional`, `line_of_stage_budget` | `_S16L27PinnedMcaStage.lean` | `adaf16a668` | one exceptional set per stage, per certificate, and the base-field line statement for a supplied cap |
| `chain_bound` | `_S16L27PinnedMcaChain.lean` | `541a1b9905` | pinned charge of a second-order separant chain with class caps, integer price `Rc ≥ kn/A` |

All are **conditional** on numeric hypotheses (`k ≤ A ≤ n`, char bound, the escape condition
`(n-k)/max 1 (2h) + 2 ≤ kn/A`, and a cap on the chain sum). They formalise step 1c only.

Probe [P] `scripts/probes/s16_l27_pinned_mca_production.py` (output
`_out_s16_l27_pinned_mca_production.txt`) gives integer constants for the exact Lean formula
`pcost`: the A values in the table above, with heights 6876 / 6674 / 6453 / 5857 and all checks
passing. The production theorem (re-deciding `counts` at the new `(A, H)` and the payment
inequality) is **not written**; the floors in the table remain targets.

### Production theorem (2026-12-17, after merging `origin/main` at `3d3cf31ef3`, then `6b71501a31`)

`ProximityGap.S16L27PinnedMcaProduction.production` in
`ArkLib/Research/ProximityGap/Frontier/_S16L27PinnedMcaProduction.lean` (commit `8e4fe9d90a`,
merged at `59512b165f`). The constants are in `_S16L27PinnedMcaConstants.lean` (`c2d5c5af02`).
Axioms for `counts`, `price_le`, `escape`, `payment`, `recover`, `safety`, `all_width` and
`production`: `[propext, Classical.choice, Quot.sound]` only. There is no `sorry` and no
`native_decide`.

The theorem covers every prime `P_BLS ≤ p < 2^256`, every smooth length-`2^30` domain and every
rate. It proves `mcaAnswer = some e` with `safe j + 1 ≤ e ≤ CubicParentMca.ceiling j`.
`safety` and `all_width` hold on every injective grid at every width. The kernel checks every
numeric hypothesis by `decide` / `decide +kernel`:
- the interpolation count `counts`, at the new `(A, H)`;
- the escape condition `escape`;
- the price bound `price_le`;
- the payment `H + pcost ≤ ⌊P_BLS/2^128⌋`;
- the profile facts `facts`.

| Rate | `A` | `H` | Lean safe errors (`safe`) | first failure ≥ | best on `main` (`ShiftedCubicMca`) | gain | written floor |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 737,967,347 | 6876 | 335,774,477 | 335,774,478 | 334,677,595 | +1,096,882 | 344,548,886 |
| 1/4 | 495,960,132 | 6674 | 577,781,692 | 577,781,693 | 576,699,985 | +1,081,707 | 588,133,423 |
| 1/8 | 333,420,103 | 6453 | 740,321,721 | 740,321,722 | 739,433,443 | +888,278 | 751,767,825 |
| 1/16 | 224,858,781 | 5857 | 848,883,043 | 848,883,044 | 848,180,422 | +702,621 | 860,141,825 |

The upper ends are unchanged (`CubicParentMca.ceiling`). This raises the Lean bracket only; the
remaining distance to the written floors is 8.8M / 10.4M / 11.4M / 11.3M errors.

### Shaped profiles and retained heights (2026-12-17, merged `origin/main` at `bea133d49d`)

Probe [P] `scripts/probes/s16_l27_pinned_shaped_scan.py` (`_out_s16_l27_pinned_shaped_scan.txt`)
uses exact integers and the same formula as the Lean `pcost` / `pcostShifted`. It finds the
least `A` for each profile set, with and without height retention. Height retention charges a
top-jet stage at counter `z` at height `H - z`. The escape condition is checked at height
`H - top`.

| Rate | cubic, no shift | cubic, shift | shaped, no shift | shaped, shift |
|---|---:|---:|---:|---:|
| 1/2 | 335,774,477 | 335,774,564 | 335,774,477 | 335,774,564 |
| 1/4 | 577,781,692 | **577,781,914** | 577,775,952 | 577,776,170 |
| 1/8 | 740,321,721 | 740,322,072 | 740,334,099 | **740,334,393** |
| 1/16 | 848,883,043 | 848,883,506 | 848,899,131 | **848,899,590** |

Lean [L], all axiom-clean (`propext, Classical.choice, Quot.sound`), with every numeric
hypothesis decided by the kernel:
- `_S16L27PinnedShapedConstants.lean`, `_S16L27PinnedShapedProduction.lean` (`85e1927a9f`):
  shaped profiles, no shift. `S16L27PinnedShapedProduction.production` gives safe counts
  335,774,477 / 577,781,692 / 740,334,099 / 848,899,131. It takes the better profile at each
  rate.
- `_S16L27PinnedShiftedChain.lean` (`a11308bcad`): `certificate_exceptional_shifted`,
  `line_of_stage_budget_shifted` and `chain_bound_shifted`. Each stage is charged at
  `max (height stage) h₀`, and `ShiftedJetHeight.Stays` is threaded through the chain.
- `_S16L27PinnedShiftedCubic.lean`, `_S16L27PinnedShiftedShaped.lean`,
  `_S16L27PinnedShiftedProduction.lean` (`aec22adf9d`):
  `S16L27PinnedShiftedProduction.production` gives the bold column above.

| Rate | Lean safe (`S16L27PinnedShiftedProduction.safe`) | first failure ≥ | over `ShiftedCubicMca` (main) | written floor |
|---|---:|---:|---:|---:|
| 1/2 | 335,774,564 | 335,774,565 | +1,096,969 | 344,548,886 |
| 1/4 | 577,781,914 | 577,781,915 | +1,081,929 | 588,133,423 |
| 1/8 | 740,334,393 | 740,334,394 | +900,950 | 751,767,825 |
| 1/16 | 848,899,590 | 848,899,591 | +719,168 | 860,141,825 |

The upper ends are unchanged (`CubicParentMca.ceiling`). This is a bracket, not a closure.

### Leads 1 and 2: low-stage heights and joint profile re-optimisation (2026-12-17, probe only)

Probes [P]: `scripts/probes/s16_l27_pinned_joint_lib.py` and `s16_l27_pinned_joint_scan.py`,
with output in `_out_s16_l27_pinned_joint_scan.txt`. Exact integers. The rank model is the best
rectangular cover plus a searched cubic-Taylor parent per cell (`h<2, i<7, j<11, k<11`), using
the closed form of `check_parent`. On the ShapedCubicMca profiles it reproduces the Lean ranks
exactly.

- **Lead 2 (charge r = 0, 1 stages at H − z): no gain.** Removing the low-stage charge entirely
  changes the least A by 0 at every rate. The `Rc` and `Rc²` terms are below the integer
  resolution of the `Rc³` top-stage charge. Charging them at H − z cannot help.
- **Lead 1 (joint descent over m, W, shapes, v, caps, top).** Under the pinned price the optimum
  moves to larger profiles. The descent was stopped before convergence at 1/16:

| Rate | joint descent safe | over `S16L27PinnedShiftedProduction.safe` | profile | lane 30 `S16L30LargeProduction.safe` |
|---|---:|---:|---|---:|
| 1/2 | 336,294,226 | +519,662 | m=52, W=21, top=9, v=71 | 338,165,785 |
| 1/4 | 578,681,535 | +899,621 | m=52, W=32, top=14, v=95 | 580,540,356 |
| 1/8 | 740,892,689 | +558,296 | m=48, W=37, top=15, v=118 | 742,834,877 |
| 1/16 | 848,969,028 (stopped) | +69,438 | m=46, W=44, top=17, v=152 | 850,690,764 |

The 1/2 profile was put through the full Lean pipeline as a trial: the kernel decided the counts,
escape and payment, and the file checked cleanly with `pg-iterate` in 364 s. That trial file was
not committed. Lane 30's larger certified profiles (m ≈ 74–95) are 1.7M–1.9M above every
joint-descent value. The integrator asked to stop small-profile work, so no
`_S16L27PinnedJointProduction` was published. Larger profiles and step 1d belong to lane 30.
