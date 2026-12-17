STATUS: EXHAUSTED

# Lane 20 — almost-all-primes bounds and per-prime certificates

Branch `claude/pp1216-l20-almost-all-primes`. **No target moved.** Nothing in this lane is a
bound for a given field. Targets (A), (B), (C) are as open as before.

Evidence labels: **[L]** kernel-checked Lean (axioms `propext`, `Classical.choice`,
`Quot.sound` only), **[C]** exact computation with a script in `scripts/probes/`,
**[S]** statistical evidence from a randomized test (pseudo-random samples), **[P]** written
argument in this report, **[H]** heuristic, **[T]** already in tree.

## 0. Verdict on the integrator's estimate

1. **It is correct, line by line** [C]. On exact data at `n = 16, 32, 64`, `k = 2, 3`, all
   primes `p ≡ 1 (mod n)` up to `2^24` (`2^22` for `n = 64`): the multiplicity statement
   `p^j | Res` holds at every prime, the ledger inequality holds, and the average of `E_k(p)`
   is the heuristic `n^{2k}/p` up to the predicted loss of a factor about `n` (measured 19 to
   40 at `n = 64`, predicted `(n/2)·μ_k/ln 2 ≈ 29`).
2. **The mechanism is already in tree in a weaker form** [T]. The FS arc of 2026-07-09 has the
   resultant, its nonvanishing, the divisibility `p | Res`, a height bound and a Markov ledger
   at every depth:

   | File | What it covers | Depth | Quantifier over primes | Explicit exceptional count |
   |---|---|---|---|---|
   | `_FS10ExactEnergyAlmostAllPrimes.lean` | excess is zero, so the depth-3 energy equals `15n³−45n²+40n` exactly | 3 only | any finite family of primes `≥ 2^s` | at most `n⁶·((k+4)·n/s)` primes; no proportion |
   | `_FS1Depth3AnnihilatorLedger`, `_FS6AlmostAllPrimesWickRung` | Markov ledger with a threshold `T` and its depth-3 Wick-headroom instance | 3 | same | `n⁶·((k+4)n/s)/T` (the form FS10 instantiates at `T = 1`) |
   | `_FS14DepthGenericLedger.badPrime_capG` | Markov ledger at every depth `r` | all `r` | same | `n^{2r}·((k+1+b)·n/s)/T` |
   | `_FS16SharpResultantEnvelope` | `|Res| ≤ coeffMass^{n/2}` | — | — | not wired into the ledger |

   (The coordinator's note calls FS10 a depth-two result; its statements are depth three.)
   All of these were recorded as vacuous at prize scale. That is true of the thresholds they
   used: FS10's cap at `n = 2^30`, `s = 158` is `≈ 2^207.8` primes, against `≈ 2^122.2`
   primes `≡ 1 (mod 2^30)` in `[2^158, 2^159)`.
3. **What this lane adds beyond FS10/FS14:**
   - the root multiplicity `p^j | Res` and the sharp envelope inside the ledger [L]; together
     they improve FS14's count by the factor `n·(k+1+b)/log₂(2r)`, about `2^33` at `n = 2^30`,
     `r = 5`;
   - the composition with the September canonical-slot decoder budget (G98/G96/FB), which is
     what makes the count non-vacuous at production size: depths five and six [L];
   - the depth ledger with the first depth at which averaging fails, and why [C]+[P];
   - a randomized per-prime test for depth five, run at the two designated primes [S], and the
     reasons deterministic certificates fail [P].
4. Even the in-tree FS14 cap, read at the decoder's depth-five threshold `A₅ = 2^235.8`
   instead of `T = 1`, gives at most `2^92.0` exceptional primes `≥ 2^158` (proportion about
   `2^-30`). The "unconditional production-scale depth-five statement of a kind the repo does
   not have" was one composition away from existing theorems. The sharp form gives `2^58.6`
   (proportion about `2^-63.6`); the brief's `2^-62` is right.

## 1. Task 0 — how the field is quantified

| Target | Source text | Quantifier on the field |
|---|---|---|
| (A) grand MCA | ABF26 (ePrint 2026/680 rev. 3; `docs/papers/abf26-grand-challenges-digest.md` lines 61–64): "Determine the largest `δ*_C`" for `C = RS[F, L, k]`; "Stated interest: every `(F, L, k)`, but 'mostly' smooth `L`, `k ≤ 2^40`, `|F| < 2^256`" | the code, hence the field, is an **input**; the answer is a number per code |
| (A), (B) in Lean | `ArkLib/Research/ProximityGap/GrandChallenges.lean`: `grandMCAChallengeRS (domain : ι ↪ F) …`, `continuousMcaPrize (domain)`, `GrandMCAResolution C ε*` | a predicate of a **given** field and domain |
| (A), (B) in the review | `full-prize-review.md` line 7: "The sponsor gives the field and smooth evaluation domain as inputs. The two designated length-`2^30` primes below are repository benchmarks." | input; two fixed benchmark primes `P₁ = 2^158 + 192·2^30 + 1`, `P₂ ≈ 2^159` |
| (C) BGK core | swarm README: "the adversarial smooth multiplicative subgroup `μ_n ⊂ F_p^×`" | **every** prime (worst case) |

Consequences.

- An almost-all-primes statement settles none of the three. For (A), (B) the field is given;
  for (C) the quantifier is universal. It is not even a statement about the two benchmark
  primes.
- A per-prime **proved** bound at a benchmark prime would be a statement about that prime's
  subgroup energies, i.e. an instance of the (C)-side ladder at that prime. By
  `docs/research/proximity-gap/AGENTS.md` (2026-11-29 status) no proved implication runs from a
  Gauss-period or BGK bound to any open benchmark integer of (A) or (B), so even that would
  not move a bracket.
- The fields used in deployed systems that are not prime fields (extensions of BabyBear,
  KoalaBear, Goldilocks, Mersenne-31) are outside the mechanism entirely: it needs the
  degree-one primes of `Z[ζ_n]`, and lane 10 showed the wall statement is false in the
  extension-field analogue.
- What an almost-all statement is good for: calibration (the exceptional set at depths 5–6 is
  provably thin, so a failure there at a named prime would be an arithmetic accident, not the
  generic behaviour), and it tells a certificate what it has to exclude.

## 2. Task 1 — the mechanism on exact data [C]

`scripts/probes/s16_l20_mechanism_exact.py` → `_out_s16_l20_mechanism_exact.txt`.
Primes swept: `n = 16`: 134,590 primes in `[2^5, 2^24)`; `n = 32`: 67,336 in `[2^6, 2^24)`;
`n = 64`: 9,235 in `[2^7, 2^22)`. `E_k(p) = T_k(p) − W_k` computed exactly, `W₂ = 3n²−3n`,
`W₃ = 15n³−45n²+40n`.

| Check | Result |
|---|---|
| (M) `(n/2)·E_k(p) ≤ Σ_c mult(c)·v_p(N(c))` at every prime | holds at every prime; equality at every prime for `(n,k) = (16,2), (16,3), (32,2)`; at `(32,3)` equality at 67,332 of 67,336 primes, strict at 4 (a prime ideal divides a norm to a power `≥ 2`; largest gap at `p = 97`) |
| (L) `Σ_p (n/2)·E_k(p)·ln p ≤ Σ_c mult(c)·ln|N(c)|` | holds; ratios 0.205, 0.372, 0.691, 0.802 for `(16,2), (16,3), (32,2), (32,3)` (the rest of the log-norm mass sits at primes above the sweep, at 2, and at non-split primes) |
| `E_k(p)` divisible by `n` | every prime (rotation symmetry) |
| mean of `E_k` over a dyadic range vs `n^{2k}·⟨1/p⟩` | ratio 0.87–1.11 at `n = 64`, `k = 3` once `p` is below the typical norm size |
| loss of the averaged bound against the mean | 19–40 at `n = 64`; predicted `(n/2)μ_k/ln 2 ≈ 29` |
| tails | heavy: up to 99.9% of primes in a range have `E = 0` while `max/mean` reaches about 1,600 (`n = 32`, `k = 3`, `j = 23`) |

Sharp constants. Write `μ_k(n)` for the mean over ordered tuples of `(2/n)·ln|N|`.

| | `k = 2` | `k = 3` |
|---|---|---|
| crude `ln(2k)` (brief) | 1.3863 | 1.7918 |
| Jensen `ln(2k)/2` (mean of `‖c‖₂²` is exactly `2k`) | 0.6931 | 0.8959 |
| exact `μ_k(16)` | 0.4527 | 0.6348 |
| exact `μ_k(32)` | 0.4350 | 0.6286 |
| `μ_k(64)` (Monte Carlo, s.e. about `10^-4`) | 0.4290 | 0.6276 |
| limit: Mahler measure `m(x₁+…+x_{2k}) = ∫₀^∞ (J₀(t) − J₀(t)^{2k}) dt/t` | 0.4263 | 0.6273 |

So the true constant is the Mahler measure (0.875 at `k = 5`, 0.964 at `k = 6`), against
`ln 2k` = 2.30, 2.48: a gain of a factor 2.6 only. It changes no depth in the ledger below.
The multiplicity is what matters (a factor `n/2`); symmetries give only the factor `n`
already used (the excess is the same at every primitive root).

## 3. Task 2 — depth ledger [C]

`scripts/probes/s16_l20_depth_ledger.py` → `_out_s16_l20_depth_ledger.txt`. Production shape
`n = 2^30`, `r = 110`, Wick budget `219‼·n^110`. `A_s = c_s·n^s` is the largest depth-`s`
energy the canonical-slot decoder (G98) can absorb if depth `s` is given the **whole** budget;
`log₂ A₅ = 235.82` (lane 07's number), `A₆ = 2^264.28`, `A₇ = 2^293.19`, `A₈ = 2^322.51`,
`A₉ = 2^352.17`. Number of primes `≡ 1 (mod 2^30)` in `[P, 2P)` is taken from the prime number
theorem in progressions [H]; it is not available in proved explicit form at this modulus.

`P = 2^158` (about `2^122.2` primes in the range):

| depth `s` | `log₂` proved count of primes with `T_s > A_s` | `log₂` proportion | in-tree FS14 at the same threshold | verdict |
|---|---|---|---|---|
| 4 | 26.4 | −95.8 | −62.4 | works |
| 5 | 58.6 | −63.6 | −30.3 | works |
| 6 | 90.3 | −32.0 | +1.3 (vacuous) | works |
| 7 | 121.4 | −0.8 | vacuous | marginal: proved for at least 42% of primes, and only if depth 7 gets the whole budget |
| 8 | 152.2 | +30.0 | vacuous | **fails** |
| 9 | 182.6 | +60.4 | vacuous | fails; `n^{18}/P` already exceeds the whole raw budget |

First depth where the proved averaged bound is vacuous: **8, 9, 10, 11** at
`P = 2^158, 2^192, 2^224, 2^256`. First depth where the heuristic value `n^{2s}/p` itself
exceeds the raw budget: 9, 10, 11, 12. So averaging loses exactly one depth against the
truth.

Why it stops. The averaged bound is `mean E_s ≲ n^{2s+1}·L/P`; it fits `A_s = c_s n^s` iff
`n^{s+1} ≲ c_s·P`, i.e. `s ≤ log_n P + (log₂ c_s)/30 − 1 ≈ 6.97` at `P = 2^158`. One depth
later the raw count `T_s ≥ n^{2s}/p` exceeds the budget for **every** prime, so no upper bound
on `T_s`, averaged or not, can help: the ledger there needs the centered quantity
`p·T_s − n^{2s} = Σ_{b≠0} |η_b|^{2s}` (the G96 form `q·fiber ≤ q·cap + population`), with
relative precision `c_s·p/n^s` (`2^-30` at `s = 9`, `2^-360` at `s = 20`). That is
square-root cancellation for the Gauss periods, i.e. the (C) core itself. An upper bound with
any constant larger than 1 in front of `n^{2s}/p` is useless from depth 9 on.

## 4. Task 5 — Lean [L]

Three new leaf files, checked with `lake env lean` (the `pg-iterate` command line) against
privately compiled `.olean`s of FS2, FS4, FS11, FS12, FS13, FS16 and
`SubgroupGaussSumSixthMoment`, which are not in the shared warm cache. No Lake build was run.
`#print axioms` for every theorem listed: `[propext, Classical.choice, Quot.sound]`
(`production_depths_le_six_le_tenth_wick`: `[propext]`).

`Frontier/_S16L20ResultantRootMultiplicity.lean` (commit `12431e9412`)

| Theorem | Statement | Status |
|---|---|---|
| `exists_padicInt_root` | a root of `X^(2^k)+1` in `ZMod p`, `p` odd, lifts to `ℤ_p` (Hensel) | unconditional |
| `prime_pow_card_dvd_patternResultant` | if `g ∈ ℤ[X]` vanishes at `x₀^(2i+1)` for `i ∈ T ⊆ [0, 2^k)`, `x₀^(2^k) = −1` in `ZMod p`, then `p^|T| ∣ Res(X^(2^k)+1, g)` | unconditional |

`Frontier/_S16L20SharpAveragedLedger.lean` (commit `ff5bc8a769`)

| Theorem | Statement | Status |
|---|---|---|
| `coeffMass_patternPolyG_le` | the depth-`r` pattern polynomial has coefficient mass `≤ 2r` | unconditional |
| `excAt_pow_odd` | the excess is the same at every root of `X^(2^k)+1` in `ZMod p` | unconditional |
| `rEnergy_eq_trivial_add_excAt` | `E_r(μ_n) = trivialCountG + excAt` (FS11 restated) | unconditional |
| `sum_excAt_le` | for every finite set `P` of odd primes `≥ 2^s` with chosen roots, and `(2r)^c ≤ 2^d`: `c·s·Σ_{p∈P} excAt k r (ζ p) ≤ d·n^r·n^r` | unconditional, general `k`, `r` |
| `badPrime_card_le` | `c·s·T·#{p ∈ P : T ≤ excAt k r (ζ p)} ≤ d·n^r·n^r` | unconditional |

`Frontier/_S16L20DepthFiveSixAlmostAllPrimes.lean` (commit `8ed5c5be3a`), `n = 2^30`, `r = 110`

| Theorem | Statement | Status |
|---|---|---|
| `depthFiber_muSet_le` | depth-`s` fiber `≤ (trivialCountG + excAt)·C(r,s)²·(r−s)!·n^{r−s}` | unconditional, every odd `p` |
| `production_depths_le_six_le_tenth_wick` | with caps `(9‼n⁵ + 2^229)·…` and `(11‼n⁶ + 2^258)·…`, depths 0–6 use less than 1/10 of the Wick budget | unconditional (closed arithmetic) |
| `production_dcEnergyBound_of_centered_bounds_from_seven` | at a prime `p ≥ 2^41` with `excAt 29 5 ζ ≤ 2^229` and `excAt 29 6 ζ ≤ 2^258`, `DCEnergyBound (μ_n) 110` follows from centered bounds at depths 7–110 | **conditional** on `h5`, `h6` and on the depth `≥ 7` hypotheses |
| `production_badPrimes_card_le` | for every finite set `P` of primes `≥ 2^158` with chosen roots, at most `2^97` of them have `excAt 29 5 ≥ 2^229` or `excAt 29 6 ≥ 2^258` | unconditional |
| `production_ladder_from_seven_outside_small_set` | there is `B ⊆ P`, `|B| ≤ 2^97`, such that for `p ∈ P \ B` the ladder starts at depth seven | unconditional count; the ladder conclusion is **conditional** on depths 7–110 |
| `production_badPrimes_proportion` | if `2^122 ≤ |P|` then at most a `2^-25` proportion of `P` is exceptional | **conditional** on the prime count `2^122 ≤ |P|`, which is not proved |

What these do not say: they identify no exceptional prime and give no test for membership;
they prove `DCEnergyBound` for no prime; they say nothing about `P₁`, `P₂` or any named field.

Integration notes.
- The three files import FS-arc modules that are not in the shared warm cache; an integrator
  build has to compile FS2, FS4, FS11, FS12, FS13, FS16 first.
- `_FBDepthFourSectorDischarge.lean` as on this branch's base fails under `lake env lean` at
  `production_shallow_and_four_le_tenth_wick` ("maximum recursion depth", also at
  `maxRecDepth 1000000`). Lane 00 (`origin/claude/pp1216-l00-fb-port-fix`, commit `5fd5a23588`)
  has the repair. The new arithmetic lemma here uses `decide +kernel` and is not affected.

## 5. Task 3 — past the first failing depth [P]

All of this section is analysis only.

- **Second moment over `p`.** `Σ_p E_s(p)² = Σ_𝔭 |𝔭 ∩ S_s|²` counts pairs of depth-`s`
  patterns in a common degree-one prime ideal. A pair `(A, B)` gives the depth-`≤ 2s` pattern
  `A − B` in the same ideal, with boundedly many preimages unless terms cancel, so the second
  moment at depth `s` is the first moment at depths `≤ 2s`. Chebyshev then beats Markov only
  for thresholds above `n^{2s}`, which is trivial. Higher moments in `p` are higher depths; the
  method is self-similar and gains nothing. The exact data agree: the tail is far heavier than
  Poisson because one low-depth accident at a prime is padded into every higher depth.
- **Large sieve for the forms `v ↦ Σ v_j ω^j`.** The points `(ω^j/p)_j ∈ (ℝ/ℤ)^{n/2}` are
  only `1/(4P²)`-spaced, so a large sieve in dimension `n/2 = 2^29` has constant about
  `(4P²)^{n/2}`. The pattern set is sparse (`ℓ¹`-norm `≤ 2s`) and a box large sieve cannot see
  that. In dual form with multiplicity weights the kernel is a power of a Gauss period of
  `μ_n` modulo `pp'`; the Schur test then returns `Σ_{p'} p'·T_s(p')`, the first moment again,
  and loses `n^s` against what is needed because the zero pattern contributes to every
  off-diagonal term. Without the weights the kernel is not a Gauss-period power and I see no
  way to evaluate it. Dead for both reasons.
- **An equidistribution route** (count of `A ∈ S_s` in `𝔭` equals `|S_s|/p` up to a small
  error, on average over `𝔭`) is circular: for a single `𝔭` that count is
  `(1/p)·Σ_b |η_b|^{2s}`.
- **Literature.** Verified from the abstract only: Murphy–Rudnev–Shkredov–Shteinikov,
  arXiv:1712.00410, `E₂(H) ≲ |H|^{49/20}` for subgroups of order `O(√p)`, every prime. This is
  depth two, which at production is already discharged in tree with a better constant
  (Stepanov, `2^24`). Not verified in this lane (recalled, papers not read): Heath-Brown–
  Konyagin and Konyagin-type bounds `T_k(H) ≪ |H|^{2k−2+2^{1−k}}` give a non-trivial sup norm
  only for `|H| > p^{1/4+ε}`; for `n = p^{0.12…0.19}` the only all-primes sup-norm bound is
  Bourgain–Glibichuk–Konyagin with a non-explicit exponent; the almost-all results of
  Konyagin–Shparlinski and Bourgain–Konyagin–Shparlinski concern subgroups generated by a
  fixed integer and use the same "a nonzero integer has few large prime factors" averaging as
  here. None of these is a square-root bound.
- **Explicit reach of the averaging method** at `n = p^{1/β}` (the only exponents I can
  certify): exact energies `T_k = W_k` at almost all primes for `k < (β−1)/2` (depth 2 at
  `β = 5.27`, depth 3 at `β = 8.53`); budget-level energies up to depth `⌊β + 1.7⌋`
  (7 marginal, 8, 9, 10 at `β = 5.27, 6.4, 7.47, 8.53`). The full requirement is depth 110
  in centered form. Nothing reaches it, and raw energies at depths `≤ 8` give no sup-norm
  information at all (`p·T_s ≥ n^{2s}` always).

## 6. Task 4 — certificates

### 6.1 A randomized test for depth five [S] + [P]

`scripts/probes/s16_l20_birthday_certificate.py` → `_out_s16_l20_birthday_certificate.txt`.

Test: draw `N` independent uniform 5-tuples from `μ_n`, form `S = x₁+…+x₅` and `I = S^n`;
pass iff the `N` values of `I` are pairwise distinct.

- (F1) [P], checked exactly [C] on 28 small cases: the collision probability of two
  invariants is `q = (n·T_k − (n−1)·r_k(0)²)/n^{2k}`.
- (F2) [P]: for any distribution with collision probability `q`,
  `P(N samples distinct) ≤ 2·exp(−N²q / (2(1 + N√q)))` (Poissonisation,
  `ln(1+x) − x ≤ −x²/(2(1+x))`, `max π_i ≤ √q`, and `P(Poisson(N) ≤ N) ≥ 1/2`). The Monte
  Carlo comparison in Part A never exceeds it.
- (F3) [T]+[P]: for `p ≥ 2^41` the in-tree Stepanov bound `r₂(c) ≤ 2^24` gives
  `r₅(0)² < 2^228.001`.

Hence: **if `E₅(p) ≥ 2^229` then `q ≥ 2^-42.0` and the test with `N = 2^27` independent
samples passes with probability at most `4.2·10^-14`**; if `E₅(p) ≥ 2^235` (about the whole
depth-five budget), at most `8·10^-157`. `2^229` is exactly hypothesis `h5` of
`production_dcEnergyBound_of_centered_bounds_from_seven`.

Runs (`N = 2^27` samples each, numpy PCG64, seeds in the output file):

| Prime | zero sums | invariant collisions | result |
|---|---|---|---|
| first designated prime `P₁ = 2^158 + 192·2^30 + 1` (`PrizeShapePrimeP30.P`, generator `g`) | 0 | 0 | PASS |
| second designated prime `P₂` (`PrizeShapePrimeP30Second.P`, generator `g`) | 0 | 0 | PASS |
| BLS12-381 scalar field (`ζ = 5^((p−1)/2^30)`) | 0 | 0 | PASS |

Zero collisions is what the heuristic predicts (`q ≈ 2^-110` at a typical prime), so the runs
carry no surprise; their content is the one-sided error bound above.

This is statistical evidence, not a proof: the samples come from a pseudo-random generator,
and the statement proved is about independent uniform samples. It certifies nothing in the
kernel and must not be cited as discharging `h5`.

Cost at other depths (same test, threshold at the whole depth budget):
`N ≈ √(n^{s−1}/c_s)`, i.e. `2^17` at depth 5, `2^33` at depth 6 (`2^36` at the Lean threshold
`2^258`; needs a sort of about a terabyte, feasible on a cluster, not done here), `2^48` at
depth 7, `2^64` at depth 8. Beyond depth 8 the raw energy is not the right quantity (section 3).

### 6.2 Deterministic certificates [P]

- **Exact counting is polynomial in `n` but out of reach.** `T₅ ≤ n⁴·T₃` (Young), and
  `A₅/n⁴ = 2^115.8` against the characteristic-zero value `15n³ = 2^93.9`, so an exact value
  of `T₃(p)` certifies depth five with a margin of `2^21.9`. Computing `T₃` exactly means
  sorting `n²` rotation classes of 3-sums: `2^60` field elements. Likewise depth six needs
  `T₄` (`n³ = 2^90`) and depth seven needs `T₅` (`n⁴`). So a deterministic certificate of
  cost `poly(n, log p)` exists in the literal sense and is useless at `n = 2^30`.
- **Size alone cannot certify.** The norm bound says an accident at depth `s` forces
  `p ≤ (2s)^{n/2}`; lane 17's census finds the last accident prime at 70–92% of the norm
  ceiling in `log p`, so the ceiling is essentially attained and every production prime is far
  below it. A certificate has to look at the specific prime.
- **"No short vector of prescribed shape" is false at every production prime.** The relation
  lattice `Λ_𝔭 = {v ∈ ℤ^{n/2} : Σ v_j ω^j ≡ 0 (mod p)}` has covolume `p`. There are
  `C(2^29, 6) ≈ 2^164.5` six-element subsets of `{0,…,2^29−1}`, so for every prime
  `p < 2^164` two of them have the same sum modulo `𝔭`, and their difference is a nonzero
  pattern of depth `≤ 6`. Hence `E₆(p) ≥ 1` at both designated primes and at every prime of
  about that size, and FS10-style "excess is zero" statements cannot hold there from depth six
  on. The budget question is therefore never whether short vectors exist but how many there
  are (`E₅ ≤ 2^229`, `E₆ ≤ 2^258` against a heuristic `n^{2s}/p ≈ 2^142, 2^202`).
- **Lattice reduction.** LLL/BKZ in dimension `2^29` approximate `λ₁` up to `2^{Ω(n)}`, and a
  transference bound from the dual gives `λ₁ ≥ 1/λ_d^*`, which is below 1. Neither can
  separate vectors of `ℓ¹`-norm 10 from vectors of norm 12, and neither counts. No
  information.
- **Pair-level and incidence inputs** are excluded by lane 07 (G102): depth five is out of
  reach of the (cardinality, pair-sum concentration) class.
- **Tower sieve.** A depth-`s` relation on `μ_n` restricted to cosets of `μ_{n/2}` gives
  relations of depth `≤ s` on `μ_{n/2}` only after fixing the coset pattern; absence of
  accidents does not descend from a quotient (in-tree K2, K6, quoted by lane 17). No sieve.

Verdict: no deterministic per-prime certificate at production size. A randomized one exists at
depth five and is cheap; depth six is a cluster computation; depth seven is not feasible.

## 7. Per-idea table

| Idea | Outcome | Label |
|---|---|---|
| Integrator's averaged resultant bound | correct; already in tree in weaker form (FS1/FS10/FS14) | [C], [T] |
| Root multiplicity `p^j ∣ Res` | proved; gains `n/2` | [L] |
| Sharp envelope `(2r)^{n/2}` in the ledger | proved; gains `(k+1+b)/log₂(2r)` | [L] |
| Mahler-measure constant | true constant, gains 2.6; not formalised (no depth changes) | [C] |
| Composition with the G98 decoder budget | depths 5 and 6 at all but `≤ 2^97` primes `≥ 2^158` | [L] |
| Depth 7 by averaging | marginal (positive proportion only with the whole budget) | [C] |
| Depth `≥ 8` by averaging | impossible: needs the centered form | [C], [P] |
| Second moment over `p` | equals first moment at double depth; no gain | [P] |
| Large sieve over prime ideals | dimension and sparsity obstruction; Schur test circular | [P] |
| Randomized per-prime test, depth 5 | works; run at `P₁`, `P₂`, BLS12-381 scalar field | [S] |
| Randomized test, depth 6 | `2^33`–`2^36` samples; not run | [P] |
| Deterministic certificate | none at production size (exact `T₃` costs `2^60`) | [P] |
| "No short vector" property | false at every prime `< 2^164` from depth 6 (pigeonhole) | [P] |
| LLL / transference / tower sieve | no information | [P] |

## 8. Refuted or closed routes

1. "The repo has no almost-all-primes energy statement": false, FS10/FS14 (section 0).
2. "Averaging can be pushed up the ladder": no; it stops at depth 7–8 at `2^158` and one depth
   later the raw energy exceeds the budget at every prime (section 3).
3. "A second moment or large sieve improves the exceptional set": no (section 5).
4. "A lattice certificate": no (section 6.2).

## 9. Ranked open leads

1. **Depth-six randomized test** at `P₁` and `P₂` (`2^36` samples, external sort). With the
   depth-five run it would give [S]-level evidence that both benchmark primes are outside the
   exceptional set of `production_badPrimes_card_le`. It proves nothing and moves no target;
   its value is only to rule out an arithmetic accident at the benchmark primes.
2. **Wire the Mahler constant and the exact FS12 count into the ledger** to replace
   `log₂(2r)` by `m(x₁+…+x_{2r})/ln 2`. Gains a factor 2.6 in the count; no depth changes.
3. **Centered almost-all statement.** The only form that could go past depth 8 is an average
   over `p` of `p·T_s(p) − n^{2s}`. Section 5 explains why the three obvious tools fail. A
   Turán–Kubilius-type variance bound for the number of degree-one prime ideal divisors in
   `[P, 2P]` of norms of sparse cyclotomic integers would do it; I know no unconditional
   method, and for a single prime it is the (C) core.

## 10. Reproduction

```
python3 scripts/probes/s16_l20_mechanism_exact.py        # about 3 min, 4 processes
python3 scripts/probes/s16_l20_depth_ledger.py           # seconds
python3 scripts/probes/s16_l20_birthday_certificate.py 27 4   # about 30 min on a loaded box, 2 GB
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/_S16L20ResultantRootMultiplicity.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/_S16L20SharpAveragedLedger.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/_S16L20DepthFiveSixAlmostAllPrimes.lean
```

The three `pg-iterate` lines need the `.olean`s of FS2, FS4, FS11, FS12, FS13, FS16 and of the
two earlier lane-20 files on `LEAN_PATH`.
