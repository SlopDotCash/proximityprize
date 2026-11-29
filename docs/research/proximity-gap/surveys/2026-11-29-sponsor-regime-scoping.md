# Sponsor-regime scoping: hidden-derivative bounds and the q ~ 2^256 bracket

Reference: origin/main 622f3c924 (read-only checkout). I did not run Lean. Here
"kernel-checked" means three things hold for the declaration. It is in the
`ResearchProximityPrize` build graph: `ArkLib/Research/ProximityGap.lean` imports
`PROXIMITY_PRIZE_WORKBENCH`, which imports `All.lean`, and `All.lean` imports every file cited
below. Its file has no `sorry` and no `axiom`. Its file ends with `#print axioms` lines. The
upstream directories `HiddenDerivative/**`, `MutualCorrelatedAgreement/**`,
`ListDecodability/**` and `Polynomial/Differential/**` contain no `sorry`.

Every number below is exact integer arithmetic at `n = 2^30`, done by the scripts in
`scripts/probes/sponsor_regime/`. Those scripts replicate the Lean definitions term for term, and `validate.py`
reproduces in-tree kernel certificates exactly in 57 checks (see §5). Throughout, "e safe" means the
closed ball or line test passes with `e` errors. The first failing count `e*` then satisfies
`e* >= e + 1`.

**Field classes.** I read `q = 2^192, 2^224, 2^256` as prime fields `F_p` with `2^30 | p - 1`
and `B = floor(p/2^128)` in `[2^64, 2^65)`, `[2^96, 2^97)` and `[2^127, 2^128)`. The last class
is `2^255 <= p < 2^256`, the top of the sponsor range `|F| < 2^256`. The named BLS12-381 scalar
prime `P_BLS ~ 2^254.857` (`Frontier/BlsScalarSubgroup.lean`) sits just below that class. A
literal binary field `GF(2^m)` has no subgroup of order `2^30`. It also fails every
hidden-derivative characteristic hypothesis. Only `JohnsonBudgetLadder`, which has no
characteristic hypothesis, applies there.

Johnson counts (largest `e` with `(n-e)^2 > n(k-1)`): 314,491,699; 536,870,913; 694,116,762;
805,306,370 at rates 1/2, 1/4, 1/8, 1/16.

---

## 0. Answers in brief

1. **Strongest kernel-checked bounds.**
   - Lists: order two (`SecondOrderAllWidthLists`) gives at most `C n^2` words, with `C < 2^34`,
     at radii 1293, 2220, 2838 and 3245 per 4096. It needs `p >= 2^222`. At `q = 2^192` only
     order one is usable (`CarbonListTightFirstOrder`).
   - MCA: order one (squarefree route, `ScaledSquarefreeSafety`) gives at most `2^bits n^2`
     bad scalars. Order two (`StratifiedSecondOrderProduction`) gives at most
     `H + C sum t^3 = O(n^3)` bad scalars at rates 1/4, 1/8, 1/16. That theorem is
     instantiated only for `ZMod P_BLS`.
   - At `q = 2^192` no beyond-Johnson MCA certificate exists within these charges. I checked
     this by search (`fo_mca_64.py`). Only the Johnson ladder applies.
   - §1.6 has the full table of safe counts.
2. **Higher order.**
   - Order two is already instantiated, with counts of degree 2 (lists) and 3 (MCA) in `n`.
   - Order three is out of reach for MCA. Each order-3 stage pays `(2k)^4 ~ n^4`, and
     `HigherOrderFieldBudget.production_order_le_two` proves the product-estimate version
     impossible.
   - Order three is within reach for lists. The count is `O(n^3 v^5)` and fits `2^127` for
     `v <= 126`. It is not formalised. Exactly one ingredient is missing: the order-3 origin
     rank bound, the analogue of `SecondOrderOriginBlocks.origin_rank` and
     `source_card_lower`. With it, the rate-1/2 radius would be **0.320181**
     (343,791,976 errors).
   - Continuum reach of the formalised partition-support family at rate 1/2, for d = 1 to 4:
     **0.31010, 0.31818, 0.32386, 0.32817**. This confirms 0.3101 and 0.3182. It corrects
     0.3230 to 0.3239 and 0.3258 to 0.3282.
3. **Bracket at q ~ 2^256** (§3).
   - Lists: [338,952,192; 528,482,305], [581,959,680; 796,917,761],
     [743,964,672; 931,135,489], [850,657,280; 1,002,438,657].
   - MCA: [332,922,880; 528,482,305], [570,425,344; 796,917,761],
     [734,003,200; 931,135,489], [843,055,104; 1,002,438,657]. The last three safety ends are
     for `ZMod P_BLS`. For every prime `p >= 2^246` they are 570,163,200; 731,119,616;
     839,385,088.
   - One consolidated theorem exists for lists, `prime_production_rank_brackets`. It carries
     only the order-one floor. None exists for MCA at this field size. §4 gives the
     assembly plan.

---

## 1. Exact statements of the strongest kernel-checked bounds

Notation: `t-s` below is natural (truncated) subtraction, as in Lean.
`cappedTent(L,w) = w(L+1-w)` if `2w <= L+1`, otherwise `floor((L+1)^2/4)`.

### 1.1 Lists, order one

**Upstream** `ReedSolomon.HiddenDerivative.finite_firstOrder_list_bound_of_shiftedHeightSlotCount_tight`
(`ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/FirstOrder/ListBound.lean`).

- Field `F`. Naturals `D A m M mu k h n K`.
- Hypotheses: `0 < D`, `k <= D+1`, an injective `domain : Fin n ↪ F`, any received word, and
  the slot surplus
  `firstOrderCurveShiftedRowSlotBound D A m M mu n 1 h < firstOrderCurveShiftedHeightSlotCount D A m M mu 1 h`.
- Further hypotheses: `1 < K`, `k <= K`, `0 < k`, `k <= A`, and
  `ringChar F = 0 ∨ max (K-1) mu < ringChar F`.
- Conclusion: every finite family of polynomials of degree `< k` with at least `A` agreements
  has size at most `firstOrderTightListWeight n A k K (2K-3) mu M`.
- There is also a uniform version, `..._sharp`, with bound
  `n * firstOrderListWeight K mu M / (A-k+1)`.

**Downstream wrapper used at n = 2^30**:
`ProximityGap.CarbonListTightFirstOrder.tight_interleaved_list_of_slots`
(`Frontier/CarbonListTightFirstOrder.lean`).

- Hypotheses: `0<b`, `2<=k`, `k<A<=N`, `mu<N`, and `ringChar F = 0 ∨ b*N <= ringChar F`.
- Cost hypothesis `tightCostHolds N k A mu M C`:
  `Z(mu,M)(A-k) + U_k(mu,M)(N-k) <= C N (A-k)`.
  - `Z = sum_{j=1}^{mu-M} j`.
  - `U = sum_{i<min(mu,M)} u_k(mu-i, min(M-i,mu-i))`.
  - `u_k(j,r) = 1` if `j<=1`, else `(j-r) min(2k(j-1), k(2r-1)) + 2kr(j-1)`.
- Slot hypothesis `rowSlots N m M mu h < columnSlots k A m M mu h`.
  - `rowSlots = sum_{t<=mu} N cappedTent(m-(t-M), min(t,M)+1) (h+1-t)`.
  - `columnSlots = sum_{t<=mu} (min(t,M)+1)(mA-kt)(h+1-t)`.
- Conclusion: `Λ(width-interleaved RS[D, bk], 1 - A/N) <= C b N` for every injective `D` of size
  `bN` and every width.
- The list weight does not involve `h`, so lists can take `h` arbitrarily large.

**Strongest instantiation**: `ultra_fine_65536_interleaved_bounds`.

- Radii 20314, 34801, 44611, 51226 per 65536, with `C < 2^31`.
- `prime_production_rank_brackets` applies this to every prime `2^189 <= p < 2^256`.

### 1.2 Lists, order two and general order

- **Instantiated**: `ProximityGap.SecondOrderAllWidthLists.all_width` and `production_budget`.
  - For every prime `p`, every `b>0` and every `dom : Fin (4096 b) ↪ ZMod p`, at every width:
    `Λ(1 - A0/4096) <= listFactor (4096 b)^2`.
  - `(A0, listFactor) = (2803, 13190740336)`, `(1876, 8440423840)`, `(1258, 6515819463)`,
    `(851, 2395867711)`.
  - At `n = 2^30` and `p >= 2^222`, the list is at most `floor(p/2^128)`.
- **The chain behind it.** Each ingredient is general in the order `d` unless marked.
  1. `Frontier/HigherJetBigrading.nonzero_labels` (all `d`). A nonzero origin-matrix entry
     joins a source monomial and a target monomial with equal jet degree `t` and equal
     weight. Source weights are `X:1`, `Y_j:d-j`. Target weights are `T:1`, `E:d-1`,
     `Y'_j:d-j`.
  2. `rank_le_sum_min` (all `d`). The rank is at most the sum over blocks of
     `min(#rows, #cols)`.
  3. `Frontier/SecondOrderOriginBlocks.origin_rank` (**d = 2 only**). The rank is at most
     `blockBudget m W v`.
  4. `source_card_lower` (**d = 2 only**). It gives
     `sourceBudget D L W v = sum_t countBelow(t,W+1)(L-Dt)`.
  5. `Frontier/PartitionOriginCertificate.certificate_of_origin_rank` (all `d`). Hypotheses:
     `0<D`, `L <= mA`, `k <= D+1`, received curve of degree `<= ℓ`, eligible jets of degree
     `<= nu`, origin rank `<= r`, and `n r < |support|`. It yields a
     `SymbolicReceivedCurve.Certificate` of height `n r (ℓ nu)/(N - n r)`.
  6. Upstream `ReedSolomon.close_list_bound_of_curve_certificate_directJetCoarse` (all `d`,
     `ListDecodability/Capacity/CurveCertificate.lean`). Hypotheses: `0<k`, `k<=A`, and
     `ringChar F = 0 ∨ max (k-1) (max d nu) < ringChar F`. Conclusion:
     `|list| <= nu^2 (n(1+2K(nu-1))/(A-k+1))^d` with `K = max k (d+1)`.
- **A sharper formalised bound that is not yet used in tree.** Compose
  `exists_closePolynomial_list_of_curve_certificate_actualStages` with
  `directJetStageCharge_sum_le_commonOrderSum` (both upstream, all `d`, `DirectJetList.lean`).
  - Result: `|list| <= sum_{j<=nu} P_d j (1+2K(j-1))^d`, with
    `P_d = prod_{t<d} (n-k+t+1)/(A-k+t+1)`.
  - At `d = 2` this is about `(1-ρ)^2/4` times the coarse bound, which allows about twice the
    jet degree at the same budget.

### 1.3 MCA, order one

**Strongest route (squarefree):** `ProximityGap.ScaledSquarefreeSafety.error_of_squarefree_slots`
and `security_of_squarefree_slots`.

- Built on upstream `exists_finite_firstOrder_symbolic_certificate_of_heightSlotCount`,
  `Squarefree.exists_baseExceptional_retainedSquarefreeLineAgreement_of_certificate` and
  `mcaError_affineLine_le_of_exactAgreement`.
- Field: any finite field with `ringChar F = 0 ∨ max (bk-1) M < ringChar F`.
- Parameters: `2<=k<A<=N0` and `1<=M<=v`.
- Slot hypothesis: `rowSlots N0 m M v h < columnSlots k A m M v h`, at the actual height `h`.
- Charge hypothesis: `charge(N0,k,v,M,h,θ) <= 2^bits N0^2`, where `θ = (N0-k)/(A-k)`,
  `f = v(2M+1)`, `g = h(2M+1)` and

  `charge = (2f-1)g + θ(g + f + 4kfg) + N0 f + (48k^2 h + 16k) θ^2 v M + 8 k N0 θ v M`.
- Conclusion, on every `dom : Fin (b N0) ↪ F` at every radius `r <= 1 - A/N0`:
  `mcaError(AffineLine, RS[dom, bk], r) <= 2^bits (b N0)^2 / |F|`.
- Hence the line is 128-bit safe once `2^(128+bits) n^2 <= p`.
- This charge bounds the upstream `finiteLengthMcaEnvelope` from above, via the private lemma
  `envelope_scaled`; the two agree up to normalisation. Its dominant term,
  `48 k^2 h θ^2 v M`, is smaller by a factor of about `M/2` than the hybrid route of
  `FineGridFirstOrderSecurity.security_of_slots`. The hybrid route needs
  `p >= 2^128 K n^2` with
  `K >= (2mu-1)h + Θ(h+mu) + 4Θρ mu h + mu + 8ρΘ^2 T + 24ρ^2 h Θ^2 T + 4ρΘT` and
  `T >= stageStaircase mu M`.
- **Strongest instantiation.** `ScaledSquarefreeSafety.uniform_security` has twelve rows:
  - Rate 1/2 at `A0 = 2826`, requiring `p >= 2^243`.
  - Rates 1/4, 1/8, 1/16 at `A0 = 1921`, `1307`, `894`, requiring `p >= 2^235`, `2^246`,
    `2^235`.
  - `bls_production` packages these for the BLS field.
- The canonical upstream asymptotic, `FirstOrder.exists_exceptional_firstOrderMca_of_bounded_certificate`
  (`140 C^6 n^2 / s^4`), is numerically weaker.

### 1.4 MCA, order two and general order

**Stratified stage count:** `ProximityGap.StratifiedSecondOrderProduction.exact_of_degree_charges`.
This statement holds at every order `d`.

- Input: a line certificate `SymbolicReceivedCurve.Certificate A k 1 v d h dom (f + Z w)`.
- Hypotheses: `d < k`, `k <= L <= A`, `h <= H`, and
  `ringChar F = 0 ∨ max (k-1) v < ringChar F`.
- Stage hypothesis: for all `r <= d`, `stageUnit r n k L A H <= C`, where `τ = 2k` and

  `stageUnit r = (Hτ^{r+1} + (r+1)(1+τH)τ^r) (n-L+1)/(A-L+1) P_r(n,A,k) + (n-L) τ^r P_r(n,L,k)`.
- Budget hypothesis: `H + C sum_{t<=v} t^{d+1} <= cap`.
- Conclusion: there is an exceptional set of at most `cap` scalars. Outside it, every
  agreeing polynomial is an exact correlated pair.
- `SecondOrderPrimeFieldCuts.eps_of_exact` converts this to `epsMCA <= cap/|F|`.
- **Instantiated**: `StratifiedSecondOrderProduction.bls_three_rates`, on `ZMod P_BLS` with
  `cap = floor(P_BLS/2^128)`. Closed radii 2176/4096, 2800/4096 and 3216/4096 at rates 1/4,
  1/8, 1/16. Its `exact_recovery` holds over every field meeting the characteristic guard.
- **Product version**: `PartitionOriginCertificate.exact_line_of_origin_rank`, for all `d`.
  - Exceptional count at most `polynomialCurveProductAgreementConstant g nu H d · n^(d+1)`.
  - The constant is `H + 2^d nu^{d+2} g^{-d} (H(d+1)(3d+5)/g + 3)`.
  - `HigherOrderFieldBudget.production_order_le_two` proves `d <= 2` whenever this fits
    `p < 2^256` at `n = 2^30`.

### 1.5 MCA without characteristic hypothesis (Johnson regime)

`ProximityGap.JohnsonBudgetLadder.Rung.Valid.secure` and `production_secure` apply to every
finite field with at least `2^(128+β)` elements, on every injective domain. They give
`mcaError <= 2^-128` at radius `1 - A/n`. There are 52 rungs, `β = 36..96`, all below Johnson.

### 1.6 Evaluation at n = 2^30: largest error count certified safe

The columns are:
- **in-tree**: an already kernel-checked instance, with its field requirement.
- **re-inst.**: the same kernel-checked general theorem, instantiated with parameters I found
  and verified exactly (at `b = 1, N = n` or with the stated profile). Each needs one new
  `decide` instance, at the sizes in the right-hand column.
- **sup**: the supremum over all parameters of that route. This is the continuum limit when
  the budget does not bind.

**LIST**

| q (B) | route | 1/2 | 1/4 | 1/8 | 1/16 | parameters (re-inst.) |
|---|---|---:|---:|---:|---:|---|
| 2^192 (2^64) | in-tree d=1 `prime_production_rank_brackets` (p >= 2^189) | 332,824,576 | 570,179,584 | 730,906,624 | 839,286,784 | |
| | re-inst. d=1, tight cost `C <= 2^34` | 332,916,842 | 570,304,841 | 731,081,097 | 839,473,582 | (m,M,mu)=(3870,1198,5340),(3130,1425,5870),(2840,1567,7250),(2600,1677,9076) |
| | d=2 | useless: the common-order bound `<= 2^64` forces `v <= 2` (`v <= 3` at rate 1/16) | | | | |
| 2^224 (2^96) | in-tree d=2 `SecondOrderAllWidthLists.production_budget` (p >= 2^222) | 338,952,192 | 581,959,680 | 743,964,672 | 850,657,280 | |
| | re-inst. d=2, common-order bound `<= 2^96` | 340,738,154 | 583,891,566 | 745,796,097 | 852,879,932 | (m,W,v)=(320,141,436),(294,185,536),(269,205,657),(243,219,799) |
| | d=3 | useless: the bound `<= 2^96` forces `v <= 2` or `3` | | | | |
| 2^256 (2^127) | in-tree d=2 (as above) | 338,952,192 | 581,959,680 | 743,964,672 | 850,657,280 | |
| | re-inst. d=2 at m=800 (bound about 2^102, not binding) | 341,281,120 | 584,597,594 | 746,505,004 | 853,532,953 | (m,W)=(800,353),(800,503),(800,613),(800,721) |
| | sup d=2 (continuum) | 0.31818 n | 0.54483 n | 0.69557 n | 0.79518 n | |
| | **d=3, not formalised**, common-order `<= 2^127` | 343,791,976 | 589,897,482 | 752,565,291 | 859,049,193 | (m,W,v)=(93,52,126),(89,70,160),(85,81,203),(80,89,255) |

**MCA**

| q (B) | route | 1/2 | 1/4 | 1/8 | 1/16 | parameters (re-inst.) |
|---|---|---:|---:|---:|---:|---|
| 2^192 (2^64) | in-tree Johnson ladder β=64 (any field, q >= 2^192) | 314,371,491 | 536,714,875 | 693,962,012 | 805,167,589 | below Johnson |
| | hidden derivative, d=1 or d=2 | none beyond Johnson (search, `fo_mca_64.py`) | | | | |
| 2^224 (2^96) | in-tree d=1 squarefree case 0 (p >= 2^224) / `RateIntervalJohnsonGain` (p >= 2^219) | 331,874,304 | 547,608,331 | 704,854,181 | 816,043,788 | |
| | in-tree squarefree tier 1 at p >= 2^225 (misses p < 2^225 by one bit) | 331,874,304 | 569,114,624 | 730,071,040 | 838,598,656 | |
| | re-inst. d=1 squarefree, charge `<= 2^96` | 331,876,984 | 569,065,769 | 729,980,125 | 838,599,850 | (m,M,mu,h)=(248,76,342,32121),(236,107,443,41586),(236,130,603,58142),(236,155,826,79764) |
| | d=2 stratified | useless: count `>= 2^95.9`–`2^100.3` already at v=2, H=1 (only v <= 2 fits, at rate 1/16), and `>= 2^104` at v=10 (`feasibility_checks.py`) | | | | |
| 2^256 (2^127) | in-tree d=1 squarefree cases 8-11 (p >= 2^243/2^235/2^246/2^235) | 332,922,880 | 570,163,200 | 731,119,616 | 839,385,088 | |
| | in-tree d=2 `bls_three_rates` (ZMod P_BLS only) | n/a | 570,425,344 | 734,003,200 | 843,055,104 | |
| | re-inst. d=1 squarefree, rate 1/2 | 332,956,764 | | | | (m,M,mu,h)=(16000,4960,22077,16155073801) |
| | re-inst. d=2 stratified, count `<= 2^127` | 328,827,014 (below d=1) | 570,824,825 | 734,270,244 | 843,328,860 | (m,W,v,H,L)=(24,9,33,6182,542871621),(26,15,48,4700,277623645),(26,19,65,4716,143551600),(26,23,89,4370,75754719) |
| | sup d=1 | 332,969,542 (0.310102 n) | 0.531208 n | 0.680941 n | 0.781892 n | |

The d=1 supremum at rate 1/2 is exactly `1 - a1(1/2)`, where
`a1(R) = (3R + 2 sqrt(R(5-R)(2-R)))/(8-R)` is upstream `firstOrderRateThreshold`. At rates
1/8 and 1/16 the formalised slot inequality converges above `1 - a1`. The limits I extrapolate
are 0.680941 and 0.781892, against 0.680911 and 0.781546 from the formula. The in-tree
certificate at 51226/65536 = 0.781647 already exceeds `1 - a1(1/16)`.

---

## 2. Order two and three: what the formalisation gives

**Degree counting at n = 2^30, B < 2^128.**

| order | list count | MCA count | feasible within 2^128? |
|---|---|---|---|
| d=1 | `~ k θ mu M`, linear in `n` | `~ 48 k^2 θ^2 h v M`, quadratic in `n` | both; budget not binding at 2^127 |
| d=2 | `~ θ^2 k^2 v^4`, degree 2 | `~ 32 H k^3 θ^3 v^4/4`, degree 3 | lists yes (budget not binding at 2^127); MCA yes but budget-bound (optimal `v = 33, 48, 65, 89` at 2^127) |
| d=3 | `~ (8/5) θ^3 k^3 v^5`, degree 3 | `~ 80 H k^4 θ^3 v^5/5`, degree 4 | lists only for `v <= 126` (rate 1/2); MCA no |
| d=4 | degree 4, `~ θ^4 k^4 v^6` | degree 5 | no: the list bound `<= 2^127` forces `v <= 1, 2, 2, 3`, i.e. multiplicity `m ~ 1` |

**d = 2: yes, already instantiated.**
- Lists: `SecondOrderAllWidthLists`, at most `C n^2` words with `C < 2^34`, rate-1/2 radius
  1293/4096 = 0.31567.
- MCA: `StratifiedSecondOrderProduction`, an `O(n^3)` count at rates 1/4, 1/8, 1/16.
- Re-instantiation improves both (§1.6).
- At rate 1/2, second-order MCA is budget-limited at 0.306244 (328,827,014 errors), below
  first order. This explains why the tree has only three second-order MCA rates.

**d = 3 MCA: no.**
- Every order-3 stage costs `stageUnit 3 >= H(2k)^4 θ^3 (n-L+1)/(A-L+1)`. Even before the
  factor `sum_{t<=v} t^4 ~ v^5/5`, that is about `16 H ρ^4 θ^3 n^4`.
- Exactly, minimising over `L` at `H = 1` (`feasibility_checks.py`), the count is at least
  `2^133.1 / 2^131.1 / 2^129.0 / 2^127.0` at `v = 2`, and `2^139.0 / 2^136.9 / 2^134.9 / 2^132.8`
  at `v = 5`, in rate order.
- So every certificate with `v >= 5` exceeds every budget `B < 2^128`.
- The product-estimate version is formally excluded by
  `HigherOrderFieldBudget.production_order_le_two`.
- **Theorem needed:** an exceptional-set count at order 3 that does not pay `(2k)^{r+1}` per
  stage. Nothing of this kind is in the tree or the literature cited there. Work required: new
  mathematics, not instantiation.

**d = 3 lists: obtainable with one new theorem.**
- What is already general in `d`:
  - `HigherJetBigrading.nonzero_labels` and `rank_le_sum_min`.
  - `PartitionOriginCertificate.certificate_of_origin_rank`.
  - Upstream `exists_closePolynomial_list_of_curve_certificate_actualStages` and
    `directJetStageCharge_sum_le_commonOrderSum`, or `..._directJetCoarse`.
  - The RatFunc interleaving transfer `Lambda_interleaved_le_ratFunc`.
- **Missing:** the order-3 analogue of `SecondOrderOriginBlocks.origin_rank` and
  `source_card_lower`, the theorem `ThirdOrderOriginBlocks.origin_rank`. Precisely:

  `rank(pointMatrix (d:=3) m hD 0 0) <= sum_{t<=v} sum_{z<W+m} min(C3(t,W+m-(z+t)) - C3(t,W-(z+t)), C3(t,W+1) - C3(t,W-z))`,

  where `C3(t,L) = #{(x1,x2,x3) : x1+x2+x3 <= t, x1+2x2+3x3 < L}`. The source count is
  `sum_t C3(t,W+1)(L-Dt) <= |partitionSupportExponents D 3 W L hD|`.
- Proof plan, by the d = 2 pattern:
  - Rows in block `(t,z)` are `(c2,c3,e)` with weights `(1,2,3)`,
    `s = c2+2c3+3e` and `W-z-t <= s < W+m-z-t`.
  - Columns in block `(t,z)` are `(b1,b2,b3)` with weights `(1,2,3)` and
    `W-z <= b1+2b2+3b3 <= W`.
- I checked these block formulas against brute-force enumeration of the real row and column
  monomials for d = 2, 3, 4 (`bigrading_check.py`).
- **Radius it gives** under `B = 2^127` (`p >= 2^255`), with the common-order bound:
  - rate 1/2: 0.320181 (343,791,976 errors; `m=93, W=52, v=126`; `r0 = 12,677,501`,
    `N = 13,612,363,055,480,517`);
  - rate 1/4: 589,897,482;
  - rate 1/8: 752,565,291;
  - rate 1/16: 859,049,193.
- With only the coarse bound the rate-1/2 value is 339,834,417 (`m = 45`).
- At `B = 2^96`, d = 3 is infeasible.
- **Work required.** Define `Slice3` / `C3` with a kernel-evaluable form. Prove the two
  encodings, `jet_cap` at d = 3 and the source injection. Then a kernel replay of about
  18,000 block terms at `v = 126`. Then the rational budget sum. By analogy with the 400 lines
  of the d = 2 files, I estimate 400–700 lines.

**Continuum reach (confirm or correct).**
- The figures are exact finite-`m` optima at `n = 2^30`, extrapolated by 1/m Richardson.
  - d = 2, 3: `m <= 800`.
  - d = 4: `m <= 400`.
- Values for the formalised partition-support family, at rates 1/2 / 1/4 / 1/8 / 1/16:
  - d=1 (first-order capped support): 0.310102 / 0.531208 / 0.680941 / 0.781892.
  - d=2: 0.31818 / 0.54483 / 0.69557 / 0.79518.
  - d=3: 0.32386 / 0.55369 / 0.70481 / 0.80334.
  - d=4 (rate 1/2): 0.32817.
- At rate 1/2 the campaign figures 0.3101 and 0.3182 are **confirmed**. 0.3230 and 0.3258 are
  **too low**: the correct values are 0.3239 and 0.3282.
- The campaign values came from the heuristic occupancy LP in
  `docs/kb/deltastar-hdd-cap-design-2026-09-06.md`. That note itself calls the LP a local
  heuristic, and its own c/m fits are higher. My finite-`m` values agree with its discrete
  results, for example d=3, m=64 gives about 0.3185 against its 0.31866.
- These are interpolation-step thresholds. With the budget at n = 2^30, the reach is:
  - lists: d = 1 → 0.3101, d = 2 → 0.3182, d = 3 → 0.3202, d = 4 → none;
  - MCA: d = 1 → 0.3101, d = 2 → 0.3062 at rate 1/2, d = 3 → none.

---

## 3. Sponsor-regime bracket, q ~ 2^256, n = 2^30

Field family: primes `p` with `P_BLS <= p < 2^256` and `2^30 | p-1`. This covers
`2^255 <= p < 2^256`; BLS12-381 has 2-adicity 32. The domain is a smooth domain of order
`2^30`. Each entry is [largest kernel-checked safe count, smallest kernel-checked failing
count]. The first failure `e*` lies in [safe+1, fail].

| challenge | rate | safe (theorem) | fail (theorem) |
|---|---|---|---|
| LIST | 1/2 | 338,952,192 `SecondOrderAllWidthLists.production_budget` (p >= 2^222) | 528,482,305 `SmoothReservedListBoundary.first_failure_le` |
| LIST | 1/4 | 581,959,680 (same) | 796,917,761 (same) |
| LIST | 1/8 | 743,964,672 (same) | 931,135,489 (same) |
| LIST | 1/16 | 850,657,280 (same) | 1,002,438,657 (same) |
| MCA | 1/2 | 332,922,880 `ScaledSquarefreeSafety.uniform_security` case 8 (p >= 2^243) | 528,482,305 `SmoothReservedMcaBoundary.failure` + `production_counts` |
| MCA | 1/4 | 570,425,344 `StratifiedSecondOrderProduction.bls_three_rates` (ZMod P_BLS); 570,163,200 for every p >= 2^235 (case 9) | 796,917,761 (same) |
| MCA | 1/8 | 734,003,200 (BLS); 731,119,616 for every p >= 2^246 (case 10) | 931,135,489 (same) |
| MCA | 1/16 | 843,055,104 (BLS); 839,385,088 for every p >= 2^235 (case 11) | 1,002,438,657 (same) |

Notes on the table:

- **Failure side.** Both failure theorems hold for every field with `|F| < 2^256` and a smooth
  domain of length at least 256 (512 at rate 1/16). The count is `(h - h/d - 2)(n/h) + 1` with
  base length `h = 256` (512 at rate 1/16).
  `SmoothPrizeCapacityTable.failures` gives the weaker radii 127/256, 191/256, 223/256,
  479/512.
- **No earlier kernel-checked failure at B ~ 2^128.** The power-map lift with `h = 128`
  (`FourRateSmoothMcaLift`) needs `B <= 2^117` (`BudgetWindow`).
- **Window widths.**
  - Lists: 0.17651, 0.20020, 0.17432, 0.14136.
  - MCA: 0.18213, 0.21094, 0.18359, 0.14844.
- **Room above the safe column with the formalised theorems** (re-instantiation, §1.6):
  - Lists, d=2: 341,281,120 / 584,597,594 / 746,505,004 / 853,532,953.
  - MCA, d=1 at rate 1/2: 332,956,764.
  - MCA, d=2 at the other rates: 570,824,825 / 734,270,244 / 843,328,860.
- **With the d = 3 list theorem of §2:** 343,791,976 / 589,897,482 / 752,565,291 /
  859,049,193.

---

## 4. Is there one consolidated Lean theorem?

**Lists: yes, but with the weaker first-order floor.**
`ProximityGap.CarbonListTightFirstOrder.prime_production_rank_brackets` says:

- For every prime `2^189 <= p < 2^256`, every smooth `D : I ↪ ZMod p` with `|I| = 2^30`, every
  rate `j` and every positive width:
  `RankReview.listAnswer D prizeThreshold (prizeDimension j) width = some e` with
  `productionSafeFloor j <= e <= productionReservedCeiling j`.
- The values are `[332824577, 528482305]`, `[570179585, 796917761]`, `[730906625, 931135489]`,
  `[839286785, 1002438657]`.
- `prime246_production_rank_brackets` instantiates it on `FourRateListPrime246.K`.
- The stronger second-order floor is kernel-checked but not wired into a `listAnswer` bracket.

**MCA: no theorem at q ~ 2^256.**
- The consolidated MCA brackets in tree are `FineGridProductionMcaIntervals.endpoints`,
  `prime246_intervals` and `ProductionMcaIntervals.endpoints`.
- They hold only on `FourRateSmoothMca128.BudgetWindow`, where
  `floor(q/2^128) ∈ [10994250290001056506599803605439163, 175865058349821587478617952204192862]`,
  that is `2^241.08 <= q <= 2^245.08`.
- There they give `epsMCA <= 2^-128` at 1269, 2174, 2788, 3201 per 4096, and failure at
  31/64, 95/128, 111/128, 239/256. In errors: 332,660,736 / 569,901,056 / 730,857,472 /
  839,122,944 safe, and 520,093,696 / 796,917,760 / 931,135,488 / 1,002,438,656 failing.
- Their failure side needs `B <= 2^117` and does not extend to `B ~ 2^128`.

**Assembly plan** for

`theorem sponsorBracket {p} [Fact p.Prime] [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P <= p) (hhi : p < 2^256) (D : Fin (2^30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) (width) [NeZero width] : (∃ e, listAnswer D prizeThreshold (prizeDimension j) width = some e ∧ L j <= e ∧ e <= productionReservedCeiling j) ∧ (∃ e, mcaAnswer D prizeThreshold (prizeDimension j) = some e ∧ M j <= e ∧ e <= ![528482305,796917761,931135489,1002438657] j)`

where `L = ![338952193,581959681,743964673,850657281]` and
`M = ![332922881,570425345,734003201,843055105]`.

**List safety.**
1. Apply `SecondOrderAllWidthLists.production_budget (hp : 2^222 <= p)` at `i = j` and
   `dom := D`. Here `262144*4096 = 2^30` and `262144 * c.k = prizeDimension j`.
2. Convert with `FourRateList128.budget_cast p`.
3. Apply `RankReview.listAnswer_correct D prizeThreshold k width` at
   `z = (4096 - c.A)·2^18 / 2^30`. This gives `z < e/n`, so `e >= 2^18 (4096 - c.A) + 1`.
   This is the same pattern as `first_failure_fine_grid`.
- Side conditions: `2^222 <= p` from `hlo`, the identity `1 - c.A/4096 = gridPt(...)` as reals,
  and `z <= 1`.

**List failure.**
- Apply `SmoothReservedListBoundary.first_failure_le D j width (by decide) hhi` and evaluate
  `126*2^22+1` and the like, as in `prime_production_rank_brackets`.

**MCA safety, rate 1/2.**
1. Apply `ScaledSquarefreeSafety.uniform_security (b := 262144) (i := 8) D (r := 1 - 2826/4096)`
   with `hp : 2^(128+55)*(2^30)^2 = 2^243 <= p`.
2. Rewrite `ENNReal.ofReal (1/2^128) = ((prizeThreshold : ℝ≥0) : ℝ≥0∞)`. The proof `ht` in
   `FineGridProductionMcaIntervals.endpoints` does this.
3. Apply `RankReview.mcaAnswer_correct D prizeThreshold k` at `gridPt 332922880`, which gives
   `e >= 332922881`.

**MCA safety, rates 1/4, 1/8, 1/16.**
1. Apply `StratifiedSecondOrderProduction.exact_recovery (i := j-1) D u w`. Its char guard is
   `max(k-1, v) < p`, which is trivial.
2. Bound `cap = P_BLS/2^128 <= p/2^128` by `Nat.div_le_div_right hlo`.
3. Apply `SecondOrderPrimeFieldCuts.eps_of_exact` (needs `A <= (1-δ)n` at
   `δ = errorsPer4096/4096`), then `BoundarySecurityBudget.count_ratio_le_iff`. This gives
   `epsMCA <= 1/2^128`.
4. Rewrite with `epsMCA_eq_mcaError` and apply `mcaAnswer_correct`.
- Without the `P_BLS <= p` hypothesis, use `uniform_security` cases 9–11 instead. They need
  `2^235`, `2^246`, `2^235`, and the floors become 570163201, 731119617, 839385089.

**MCA failure.**
1. Apply `SmoothReservedMcaBoundary.failure D j 1 (by decide) hhi le_rfl` at width 1.
2. Rewrite with `epsMCA_interleaved_eq` (`InterleavingStabilityMCA.lean`) and
   `epsMCA_eq_mcaError`, then apply `mcaAnswer_correct`.
3. Evaluate with `SmoothReservedMcaBoundary.production_counts`.

**Reindexing.**
- MCA: state the theorem on `Fin (2^30)`, as `FineGridProductionMcaIntervals` does.
- Lists: for a general index type `I`, use `CarbonListTightFirstOrder.lambda_reindex_le`
  (private, so copy it) or the equivalence trick of `tight_interleaved_list_of_slots`.

**Named field instance:** take `p := BlsScalarSubgroup.P` with `hlo := le_rfl`. BLS has
2-adicity 32, so a smooth `D` of order `2^30` exists. The existing file only constructs order
256, so `D` is taken as a hypothesis, as in `prime246_intervals`.

**To reach the improved floors:**
- Add `decide` instances of the profiles in §1.6. The kernel sums are no larger than existing
  ones: `ScaledSquarefreeSafety` already replays 19,648-term sums.
- For lists, swap the coarse step for
  `exists_closePolynomial_list_of_curve_certificate_actualStages` plus
  `directJetStageCharge_sum_le_commonOrderSum`.

---

## 5. Scripts

All scripts are in `scripts/probes/sponsor_regime/` and use exact integers or Fractions (float only for
screening, then exact re-verification).

- `hdcore.py` — Lean-faithful replicas: `rowSlots`, `columnSlots`, `cappedTent`,
  `tightCostHolds`, squarefree `charge`, `finiteLengthMcaEnvelope`, `countBelow`,
  `blockBudget`, `sourceBudget`, the general-d block bound, `dimensionSensitiveIncidenceProduct`,
  the direct-jet sums, `regularPowerBatchedAgreementSharpBound` and `stageUnit`.
- `feasibility_checks.py` — the order-2 and order-3 infeasibility bounds and the window widths.
  Output: `feasibility_checks.out`.
- `validate.py` — 57 checks that reproduce in-tree kernel certificates exactly. These are the slots in
  `FineGridFirstOrderSecurity`, the ultra-fine slots and costs, the 12 squarefree cases, the
  `SecondOrderPrimeFieldCuts` counts, the `SecondOrderAllWidthLists` counts, and the
  stratified BLS counts and stage caps. All 57 PASS (`validate.out`).
- `so_validate.py` — checks the vectorised block sums against the pure-integer ones and
  recomputes the in-tree order-2 list profile at full scale. That profile, `m=107, W=45`, gives
  338,953,449 at `b = 1` against 338,952,192 on the 4096-grid. Output: `so_validate.out`.
- `fo_list_budget.py` — the first, slow version of the budgeted search. I stopped it before
  it finished; `fo_list_refine.py` replaces it.
- `intree_table.py` — error counts of the in-tree instances.
- `fo_opt.py`, `fo_fast.py`, `fo_list_refine.py`, `fo_limit_fast.py`, `fo_mca_opt.py`,
  `fo_mca_big.py`, `fo_mca_64.py` — first-order list and MCA optimisation and limits.
  - Outputs: `fo_list_2_34.out`, `fo_limit.out`, `fo_limit_fast.out`, `fo_mca_96.out`,
    `fo_mca_127.out`.
- `so_opt.py`, `prefix_tables.py`, `so_continuum.py`, `so_list_budget.py`, `so_mca_opt.py` —
  order-d partition-support certificates, budgets and continuum limits.
  - Outputs: `so_cont_*.out`, `so_budget_*.out`, `so_mca_127.out`.
- `bigrading_check.py` — brute-force check of the order-d block formulas, d = 2, 3, 4.
- `verify_d3.py` and `verify_so_mca.py` — independent pure-integer re-verification, including
  minimality at `A-1`, of the d=2/d=3 list certificates and the d=2 MCA certificates. Outputs:
  `verify_d3.out`, `verify_so_mca.out`.

Caveats:
- The "re-inst." numbers are exact arithmetic for the stated Lean hypotheses, but they are not
  kernel-checked until someone adds the `decide` instances.
- The order-2 list re-instantiations also need the short composition
  `exists_closePolynomial_list_of_curve_certificate_actualStages` +
  `directJetStageCharge_sum_le_commonOrderSum`. With the in-tree coarse bound instead, the
  rate-1/2 value at `B = 2^96` is 339,841,718 (`m = 160`).
- The order-1 MCA re-instantiations use `error_of_squarefree_slots` at `b = 1, N0 = 2^30`, with
  `bits = 36` (q = 2^224) or `bits = 67` (q = 2^256). The order-1 list re-instantiations use
  `tight_interleaved_list_of_slots` at `b = 1, N = 2^30`.
- The d = 3 list numbers depend on the unformalised block bound. That bound is checked by
  brute force on small cases and follows the d = 2 proof structure.
- Continuum values are extrapolations with an uncertainty of about 1e-5 in the radius.
