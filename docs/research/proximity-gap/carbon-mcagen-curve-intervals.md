# Unique-decoding CA/MCA discharges, a Johnson curve-MCA closed form, and extra $2^{30}$ certificates

- **Lean module**: [`CarbonMCAGenCurveIntervals.lean`](../../../ArkLib/Research/ProximityGap/Frontier/CarbonMCAGenCurveIntervals.lean)
- **Arithmetic probe**: [`probe_carbon_mcagen_curves.py`](../../../scripts/probes/probe_carbon_mcagen_curves.py)

## 0. Scope

Everything in this module is either a statement inside the unique-decoding radius or the Johnson
radius, where the mathematics is known, or a numerical instantiation of a certificate scheme that
was already on `main`. Nothing here determines a threshold, and nothing here moves any of the open
benchmark integers of [`full-prize-review.md`](full-prize-review.md).

- Sections 1 and 2 wire counting theorems that were already proved on `main`
  ([`Curves.lean`](../../../ArkLib/Extensions/Data/CodingTheory/ProximityGap/CapacityBounds/UniqueDecoding/Curves.lean)
  `card_goodCoeffs_le`,
  [`LossyCurves.lean`](../../../ArkLib/Extensions/Data/CodingTheory/ProximityGap/CapacityBounds/UniqueDecoding/LossyCurves.lean)
  `lossyMcaError_le`) into `epsCA` and `epsMCA` bounds, the named residual
  `CodingTheory.bchks25_rs_epsCA_item2_residual`, and the two residual hypotheses `hT492` and
  `hbound` of `rs_epsCA_small_loss_r4_10`.
- Section 3 simplifies the closed form of the existing Johnson power-curve theorem.
- Section 4 adds numerical certificates to `JohnsonBudgetLadder` and `FineGridFirstOrderSecurity`.

All eighteen printed axiom reports contain only `propext`, `Classical.choice`, `Quot.sound`
(`extendedRungs_valid` uses `propext` alone).

## 1. What is kernel-checked

1. **Discharge of `CodingTheory.bchks25_rs_epsCA_item2_residual` (ABF26 T4.9.2, Issue #87).**
   - `rs_epsCA_curves_udr`: for $0 < \delta_{\mathrm{fld}} < \delta_{\mathrm{int}}$ and
     $\delta_{\mathrm{fld}} \le (1-\rho)/2 - 1/n$, the degree-$M$ curve correlated-agreement error is at
     most $M \max(T_1, T_2)/|F|$, where
     $T_1 = (1-\rho-\delta_{\mathrm{fld}})/(\delta_{\mathrm{fld}}(1-\rho-2\delta_{\mathrm{fld}}))$ and
     $T_2 = \delta_{\mathrm{int}}/(\delta_{\mathrm{int}}-\delta_{\mathrm{fld}})$.
   - `rs_epsCA_udr_unconditional`, `bchks25_rs_epsCA_item2_holds`: the affine-line bound
     $\varepsilon_{\mathrm{ca}} \le \max(T_1, T_2)/|F|$ for all
     $0 \le \delta_{\mathrm{fld}} < \delta_{\mathrm{int}}$ in the same range, over every finite field and
     injective domain. `bchks25_rs_epsCA_item2_holds` is a term of type
     `CodingTheory.bchks25_rs_epsCA_item2_residual` itself, so the residual is discharged, not
     restated. The case $\delta_{\mathrm{fld}} = 0$ is new here and uses that two codewords on a
     line force both rows into the code; there the first term of the maximum is $0$ by Lean's
     convention $x/0 = 0$, so the bound proved is $1/|F|$. The residual's hypothesis
     $\delta_{\min}/3 \le \delta_{\mathrm{fld}}$ is not used.
   - `rs_epsCA_small_loss_r4_10_unconditional`: supplies the two hypotheses `hT492` and `hbound` of
     `rs_epsCA_small_loss_r4_10`, giving
     $\varepsilon_{\mathrm{ca}}(C, \delta_{\mathrm{fld}}, \delta_{\mathrm{fld}}) \le \max(T_1/|F|,\ (n\delta_{\mathrm{fld}}+\gamma)/(\gamma|F|))$.
     The other hypotheses of that theorem remain: $\delta_{\min}/3 \le \delta_{\mathrm{fld}}$,
     $0 < \gamma < 1$, the no-boundary-crossing condition `hcross` and the unique-decoding guard.
2. **Lossy MCA equals lossless MCA below one coordinate of loss.**
   - `isLossyMCA_iff_isMCA_of_mul_card_lt_one`, `lossyMcaError_eq_mcaError_of_mul_card_lt_one`: if
     $0 \le \mathrm{loss}$ and $\mathrm{loss}\cdot n < 1$ then `lossyMcaError G MC δ loss = mcaError G MC δ`.
   - `rs_mcaError_powers_udr_unconditional`, `rs_epsMCA_udr_unconditional`: with
     $\mathrm{loss} = \gamma/n$ and $\delta_{\mathrm{int}} = \delta_{\mathrm{fld}} + \gamma/n$, for
     $0 < \delta_{\mathrm{fld}} \le (1-\rho)/2 - 1/n$ and $0<\gamma<1$,
     $$\varepsilon_{\mathrm{mca}}(\mathrm{RS}[F, D, k], \delta_{\mathrm{fld}}) \le \max\!\left(\frac{1 - \rho - \delta_{\mathrm{fld}}}{\delta_{\mathrm{fld}}(1 - \rho - 2\delta_{\mathrm{fld}})|F|},\; \frac{n\delta_{\mathrm{fld}} + \gamma}{\gamma |F|}\right),$$
     and $M$ times that bound for degree-$M$ power curves on interleaved codes. No hypothesis about
     ABF26 Lemma 4.6 or floor crossings is needed. This is a unique-decoding-range bound of order
     $n/|F|$.
3. **Closed form up to Johnson.** `interleaved_powers_johnson_poly_bound`:
   $\mathrm{mcaError}(\text{powers of degree }\ell, \mathrm{RS}[F,D,k]^{\bowtie \kappa}, \delta) \le 342\,\ell\,n/(|F|\,\rho\,\eta^3)$
   for $\eta > 0$, $\ell \ge 1$, $\delta \le 1 - \sqrt{(k-1)/n} - \eta$, $2 \le k \le n-1$, every
   finite interleaving index $\kappa$, every finite field and injective domain. It follows from
   `exists_johnson_curve_exactPowerAgreement_line_mul` and `johnsonExceptionCount_lt_closed`.
4. **Certificates at $n = 2^{30}$.**
   - `extendedRungs`, `extendedRungs_valid`, `extendedRung_le_mcaDeltaStar`: twenty further valid
     rungs of `JohnsonBudgetLadder` at $\beta \in \{32, 34, 104, 112, 120\}$, each giving
     $1 - A/2^{30} \le \delta^*$ for $|F| \ge 2^{128+\beta}$ on every injective domain and at every
     positive interleaving width. On prime fields the $\beta \ge 104$ rungs are dominated by
     `ScaledSquarefreeSafety` (Section 2).
   - `johnson_floor_attained_at_248`: for $|F| \ge 2^{248}$, $\delta^* \ge 314{,}491{,}699/2^{30}$ at
     rate $1/2$ and $\delta^* \ge 1/2$ at rate $1/4$.
   - `moderate_field_smooth_interval`, `moderateFailureRadius_lt_universal`: for smooth domains,
     a rung of `extendedRungs` or `productionRungs` at the rate's dimension with exponent $\beta$, and
     $2^{128+\beta} \le |F| < 2^{181}$, $1 - A/2^{30} \le \delta^* \le (15/32,\,47/64,\,55/64,\,119/128)$
     at the four rates; the upper ends lie below the earlier `universalFailureRadius`
     $(63/128,\,95/128,\,111/128,\,239/256)$.
   - `slot_certificates_8192`, `safeRadius8192_improves`, `budgetWindow_8192_endpoints`,
     `prime246_8192_intervals`: four first-order slot certificates on the reference grid $N = 8192$.
     For primes in `BudgetWindow` with a smooth domain, $\varepsilon_{\mathrm{mca}} \le 2^{-128}$ at
     `safeRadius8192Wide` and $> 2^{-128}$ at `failureRadius`; over `FourRateListPrime246.K`,
     `safeRadius8192Prime246` $\le \delta^* \le$ `failureRadius` at every positive width. These
     lower endpoints improve on `FineGridProductionMcaIntervals` but not on the best safe radii
     already in the tree; see "Size of the $N = 8192$ gains" in Section 2.

## 2. Corrections to the first version of this note

- **Johnson floors.** The finite-length Johnson radius used in this repository is
  $1-\sqrt{(k-1)/n}$, so the largest error count below it is $2^{30} - (\lfloor\sqrt{n(k-1)}\rfloor + 1)$:
  $314{,}491{,}699$ at rate $1/2$ and $536{,}870{,}913$ at rate $1/4$. The $\beta = 120$ rung attains
  the first. At rate $1/4$ it has agreement $2^{29} = \sqrt{nk}$, which is radius exactly $1/2$ and
  $536{,}870{,}912$ errors, one short of the finite-length floor. The rungs at rates $1/8$ and $1/16$
  stop one and four errors short ($694{,}116{,}761$ and $805{,}306{,}366$ against
  $694{,}116{,}762$ and $805{,}306{,}370$). These are lower bounds on $\delta^*$ only.
- **The $\beta = 32$ rungs add nothing.** For $|F| \ge 2^{160}$ they give $214{,}748{,}365$,
  $345{,}131{,}300$, $433{,}626{,}506$, $492{,}131{,}669$ safe errors. The bound of
  `rs_epsMCA_udr_unconditional` in this same module, evaluated at $(n-k)/2 - 1$ errors with
  $\gamma = 1/2$, is about $2^{30}/|F| \le 2^{-130}$ for those fields, so safety already holds through
  $268{,}435{,}455$, $402{,}653{,}183$, $469{,}762{,}047$, $503{,}316{,}479$ errors. That evaluation
  is exact rational arithmetic and is not stated as a Lean theorem. At $\beta = 34$ the rate-$1/2$
  rung ($230{,}130{,}574$) is also dominated, the rate-$1/4$ rung equals $(n-k)/2 = 402{,}653{,}184$,
  and only the rate-$1/8$ and rate-$1/16$ rungs ($543{,}935{,}006$ and $655{,}601{,}980$ errors) exceed
  the unique-decoding radius.
- **Size of the $N = 8192$ gains, and what already dominates them.** The safe radii of
  `FineGridProductionMcaIntervals` are $(1269/4096,\,2174/4096,\,2788/4096,\,3201/4096)$. Against
  them, on `BudgetWindow` the radii $(1269/4096,\,4349/8192,\,2788/4096,\,6403/8192)$ raise rates $1/4$
  and $1/16$ by $1/8192$ each, and on `FourRateListPrime246.K` the radii
  $(2539/8192,\,2175/4096,\,2788/4096,\,6403/8192)$ raise rate $1/2$ by $1/8192$, rate $1/4$ by
  $2/8192$ and rate $1/16$ by $1/8192$. One step of $1/8192$ is $131{,}072$ errors.
  These are not new safe radii for the repository. `ScaledSquarefreeSafety`, already in the tree,
  bounds the affine-line `mcaError` by $2^{-128}$ on every injective domain of length $2^{30}$ (smooth
  or not) at larger or equal radii, and `epsMCA_interleaved_eq` carries such bounds to every width:
  - `uniform_security` row 9 ($2175/4096 = 4350/8192$ at rate $1/4$) and row 11
    ($3202/4096 = 6404/8192$ at rate $1/16$) need $p \ge 2^{235}$, so they hold on every
    `BudgetWindow` prime; row 8 ($1270/4096 = 2540/8192$ at rate $1/2$) needs $p \ge 2^{243}$.
  - `prime246_production` gives $(1270,\,2175,\,2789,\,3202)/4096$ on `FourRateListPrime246.K`.

  So on `BudgetWindow` the radii here are one step of $1/8192$ below the in-tree ones at rates $1/4$
  and $1/16$ (two steps at rate $1/2$ when $p \ge 2^{243}$) and equal at the other rates. On
  `FourRateListPrime246.K` they are one step below at rates $1/2$ and $1/16$, two steps below at rate
  $1/8$ and equal at rate $1/4$. What the $N = 8192$ theorems add is the packaging of these weaker
  radii with the `failureRadius` ends into two-sided statements. A scratch check during the build
  repair confirmed in Lean that rows 9 and 11 apply to every `BudgetWindow` prime and that
  $2175/4096 \le \delta^*$ at rate $1/4$ there at every width.
- **Which fields.** The public theorems cover prime fields in `BudgetWindow`
  ($\lfloor p/2^{128}\rfloor$ between about $2^{113.1}$ and $2^{117.1}$) with a smooth domain, and
  the single prime $65\cdot 2^{239}+1$ (itself in `BudgetWindow`). BLS12-381, Pasta and BN254 lie
  above that window and no $N = 8192$ theorem here is stated for them; of this module's Section 4
  results only the field-uniform rung bounds (`extendedRung_le_mcaDeltaStar`,
  `johnson_floor_attained_at_248`) apply to them, besides the field-independent Sections 1 to 3.
  The private lemmas `rates_8192_wide` and `rates_8192_p55` do bound `mcaError` at the safe radii on
  any injective $2^{30}$-point domain over a prime $p \ge 2^{240}$ (rates $1/4$, $1/16$) or
  $p \ge 2^{243}$ (rates $1/2$, $1/4$), but they are not exported and give no upper endpoint.
- **The $\beta \ge 104$ rungs on prime fields.** Every rung with $\beta \ge 104$ needs
  $|F| \ge 2^{232}$, and on every prime field with $p \ge 2^{225}$ rows 0 to 3 of
  `ScaledSquarefreeSafety.uniform_security` already give the larger radii
  $(1266,\,2171,\,2785,\,3199)/4096$ on every injective domain (a `decide` check during the build
  repair compared each rung with these rows). For $p \ge 2^{246}$, which includes the BLS12-381,
  BN254 and Pasta scalar fields, rows 8 to 11 give $(1270,\,2175,\,2789,\,3202)/4096$. On prime fields
  these rungs and `johnson_floor_attained_at_248` are therefore dominated; their remaining content
  is for fields that are not prime, such as $\mathrm{GF}(2^{256})$.
- **The probe.** As delivered, `probe_carbon_mcagen_curves.py` asserted
  $\lfloor\sqrt{2^{30}(2^{28}-1)}\rfloor = 536{,}870{,}911$. The value is $536{,}870{,}910$, so the
  script stopped with an `AssertionError` before its later checks. The assertion is corrected and the
  script now passes all twenty rung checks, the four binomial ceilings and the four slot
  certificates. It re-implements the Lean predicates in Python and is not itself evidence.

## 3. Build note

The first delivered version of the module did not finish under the shared machine's memory guard
(killed at 9 GB, and again at 14 GB plus 4 GB of swap). The cause was not `extendedRungs_valid`,
whose twenty per-rung `decide` calls elaborate at baseline memory, but four proof branches of
`budgetWindow_8192_endpoints` and `endpoints_8192_p55`. Each fixed the rate index to a numeral and
then ran `simp only [prizeDimension, …]`. Because the equation lemma of `prizeDimension` holds by
`rfl`, `simp` uses it without recording a proof, and the kernel has to check
`prizeDimension 1 ≡ Fintype.card (Fin (2^30)) / prizeDenominator 1` by unfolding. Its `Nat` literal
extension then evaluates `Fintype.card (Fin (2^30))` by enumerating the $2^{30}$ elements of
`Fin (2^30)` (`Fintype.card (Fin n)` is the length of `List.finRange n = List.ofFn id`, built by the
tail-recursive `Fin.foldr.loop`). The same step at $n = 2^8, 2^{10}, \dots, 2^{18}$ took
$33$ ms, $86$ ms, $0.31$ s, $2.0$ s, $8.4$ s and $43$ s of kernel time, with about 4 GB of memory at
$2^{18}$; a run that also contained $2^{20}$ was stopped at 9 GB. The branches now rewrite with the
private lemma `prizeDimension_8192`, which is proved with `rw [prizeDimension, Fintype.card_fin]`
and checks in under 10 ms. No statement changed. The module now checks in one wrapper run at the
default 9 GB cap, with a peak of about 0.7 GB of Lean heap.

> **Status of the thresholds.** For the prime fields of `BudgetWindow`, which include
> $65\cdot 2^{239}+1$, the strongest single theorems that state both ends at $n = 2^{30}$ are those of
> [`FineGridProductionMcaIntervals.lean`](../../../ArkLib/Research/ProximityGap/Frontier/FineGridProductionMcaIntervals.lean)
> and, slightly narrowed, the $N = 8192$ ones here. Combining the larger safe radii of
> `ScaledSquarefreeSafety` (Section 2) with the same `failureRadius` ends gives narrower brackets that
> no single theorem states yet. Where in these brackets the thresholds lie is open. Neither benchmark
> prime is among these fields: `P1` $= 2^{30}(2^{128}+192)+1$ and `P2` $= 2^{30}(2^{129}+13)+1$ lie
> below $2^{160}$, the smallest field-size hypothesis of Section 4. The field-independent bounds of
> Sections 1 to 3 do apply to them. Evaluated at $(n-k)/2 - 1$ errors with $\gamma$ close to $1$, the
> bound of `rs_epsMCA_udr_unconditional` is below $2^{-128}$ at each rate for `P1` and `P2` (exact
> arithmetic, not a Lean statement); that error count is below the lower end of every benchmark MCA
> cell in [`grand-challenge-theory.md`](grand-challenge-theory.md). The bound of
> `interleaved_powers_johnson_poly_bound` exceeds $2^{-128}$ at these field sizes for every admissible
> $\eta$.
