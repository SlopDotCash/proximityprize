# Survey: the formal contract, the sponsor's definitions, and the external literature

Survey date: 2026-11-27. Checkout surveyed (read-only): an isolated worktree of `origin/main`, HEAD `dd4a97a28` (2026-11-27). All repository paths below are relative to that root. Lean was not run; every statement about a Lean theorem comes from reading its source (no `sorry` or `axiom` occurs in the six files of Section 2-3; whether they compile was not checked here).

Evidence labels used throughout:

- **[L]** kernel-checked Lean theorem (statement read in source; compile status not re-verified by me).
- **[P]** written proof in a paper or note (I say where I checked it and where I found a gap).
- **[C]** computational evidence (mine, unless attributed; scripts listed in Appendix A).
- **[H]** conjecture or heuristic.

---

## 0. Findings in brief

1. **The Lean definitions match the sponsor's definitions.** Lists are closed relative Hamming balls; the MCA event uses a witness set `S` with `|S| >= (1-delta) n`; "smooth" is a coset of a 2-power-order subgroup; interleaving distance counts columns. The one substantive divergence is the answer shape: the sponsor asks for "the largest delta*" with `eps_mca(C, delta*) <= eps*` and `eps_mca > eps*` for all `delta > delta*`. Because both quantities are right-continuous step functions on the grid `{e/n}`, the safe set is `[0, e*/n)` and has no largest element unless radius 1 is safe. The Lean contract replaces "largest delta" by the first failing integer `e*` (equivalently the non-attained supremum `e*/n`). The published literature (Jo, ePrint 2026/1432, Theorem 5.2) reads the challenge the same way.

2. **`RankReview.correctForEveryDomain` is a restatement, not a determination.** It proves that the threshold equals the least `e` for which a finite existential "support-rank" certificate exists. The answer functions are defined by classical choice over that existential. The proof does not use smoothness (it holds for every injective evaluation domain), so it cannot contain any information specific to the prize codes. At `n = 2^30` the search space has about `2^(9.4*10^17)` support families (MCA) or `2^(1.0*10^18)` (list), each requiring rank computations on systems of size about `2^58 x 2^31`; this is larger than definition-level brute force over received words (`2^(1.7*10^11)`).

3. **The sponsor's paper states no conjectured value of delta*.** It records: MCA error `O(n)/|F|` below unique decoding; `n * poly(1/eta)/|F|` at Johnson minus `eta`; a lower bound `n^Omega(1)/|F|` at distance `Theta(1/log n)` from capacity on smooth prime-field domains; total breakdown just beyond the entropy (Elias) radius. Its stated question is "when is delta* greater than the Johnson radius ... is delta* close to the capacity radius".

4. **The literature moved decisively in September 2026.** Via the "hidden derivative" method (Naskrecki's submission to the companion challenge; Brakensiek-Chen-Putterman-Zhang-Zheng; Jeronimo; Dao-Kominers-Thaler), plain Reed-Solomon codes on *arbitrary* evaluation sets over fields of characteristic `> k-1` are list-decodable and have line-MCA up to radius `1 - rho - gamma` for every fixed `gamma > 0`, with list size and bad-scalar count `n^{O_gamma(1)}`. The quantitative versions useful at cryptographic sizes are first-order: above agreement `a_1(rho)` (0.6899, 0.4688, 0.3191, 0.2181 at the four prize rates; Johnson is 0.7071, 0.5, 0.3536, 0.25) the list is `O_rho(n/eta^2)` and the bad-scalar count `O_rho(n^2/eta^4)`. Both authors of the capacity results state explicitly that this does *not* determine the largest safe radius.

5. **Best published upper bounds on delta* for smooth domains** are structured constructions on power-map fibers: list size at least `C(s-1, m+1)/s` at agreement `kappa + 2h - 1` for `n = hs`, `kappa = mh` (Al Kindi, ePrint 2026/2245), i.e. `2^{(2-o(1)) H(rho)/eta}` at gap `eta` from capacity, over every field. I reconstructed the proof from the abstract and checked it numerically. The campaign's eight upper list brackets coincide with this construction up to small corrections.

6. **The campaign's two benchmark primes sit in a corner regime.** They are repository choices (`eps*|F| ~ n` and `2n`), not sponsor-designated. At that field size the known Johnson-range bounds are vacuous and delta*_mca is provably below Johnson (kernel-checked in the repo for six of the eight cases). The sponsor's own question, and all of the 2026 literature, concerns `eps*|F| >> n`.

7. **Current expert belief [H]:** for prime (large-characteristic) fields and smooth domains with `B = eps*|F| >> n`, both thresholds are believed to be `1 - rho - Theta(H(rho)/log2 B)`, i.e. the worst list and bad-scalar count grow like `poly(n) * 2^{Theta(H(rho)/eta)}`. The only published form is Conjectures 1-2 of the S-two whitepaper (ePrint 2026/532), whose constant must satisfy `c_2 >= 2` by Al Kindi and whose "constant list size on every prime-field domain" form is refuted for full-length codes by Alrabiah-Goyal-Guruswami (arXiv 2611.07607). Proven bounds leave a wide window: at `n = 2^30`, `|F| ~ 2^256`, rate 1/2, delta* lies in `[~0.310, 0.4922]`.

---

## 1. Notation

`F` is a finite field with `q = |F|`. `L` is a subset of `F` with `|L| = n`. `RS[F, L, k]` is the set of functions `L -> F` that are restrictions of polynomials of degree `< k`; rate `rho = k/n`; minimum distance `n-k+1`.

- `Delta(u,v)` is relative Hamming distance. For a code over alphabet `F^m` (words are `m x n` arrays) distance counts *columns* that differ.
- `Lambda(C, delta, f) = {c in C : Delta(f,c) <= delta}` and `|Lambda(C, delta)| = max_f |Lambda(C, delta, f)|`.
- `C^{==m}` is the `m`-fold interleaving: arrays all of whose `m` rows are codewords of `C`.
- Unique-decoding radius `(1-rho)/2` (integer form `floor((n-k)/2)` errors). Johnson radius `J = 1 - sqrt(1 - delta_min)`; the exact finite form used below is agreement `sqrt(n(k-1))`. Capacity radius (sponsor's term) is `delta_min = 1 - rho + 1/n`.
- `H(x)` is binary entropy, `H_q(x) = x log_q(q-1) + H(x)/log2 q`.
- `eps*` is the tolerance (example `2^-128`), `B = floor(eps* q)` the integer budget. With `B`, MCA safety at radius `delta` says: for every pair `(u0,u1)` at most `B` scalars are bad; list safety says every closed ball of radius `delta` holds at most `B` codewords.
- "First failing count" `e*`: least integer `e` such that safety fails at radius `e/n`.

---

## 2. The formal definitions (part a)

### 2.1 Files

| File | Role |
|---|---|
| `ArkLib/Data/CodingTheory/ReedSolomon.lean` | `ReedSolomon.code`, `ReedSolomon.Smooth` |
| `ArkLib/Data/CodingTheory/ListDecodability.lean` | `Code.closeCodewordsRel`, `Code.Lambda` |
| `ArkLib/Data/CodingTheory/InterleavedCode.lean` | `interleavedCodeSet`, notation `C ^⋈ κ` |
| `ArkLib/Data/CodingTheory/ProximityGenerator/Basic.lean` | `Generator`, `IsMCA`, `mcaError`, `AffineLineGenerator` |
| `ArkLib/Data/CodingTheory/ProximityGap/Errors.lean` | `epsMca`, `caError`, `epsCa`, `epsPg`, comparisons |
| `ArkLib/Data/CodingTheory/ProximityGap/GrandChallenges.lean` | upstream challenge predicates and answer carriers |
| `ArkLib/Extensions/Data/CodingTheory/ProximityGap/Errors.lean` | downstream pair-form `mcaEvent`, `epsMCA`, bridge `epsMCA_eq_mcaError` |
| `ArkLib/Research/ProximityGap/FullPrizeContract.lean` | downstream contract `correctForDomain` |
| `ArkLib/Research/ProximityGap/RankBoundary.lean` | `firstFailure` and its correctness lemma |
| `ArkLib/Research/ProximityGap/RankReview.lean` | the "universal rank theorem" |

The first six are canonical (upstream ArkLib, author A. Hicks and others); the last four are campaign files.

### 2.2 Code, domain, smoothness [L, definitions]

- Index type `ι` finite, `n = |ι|`; the domain is an injection `D : ι ↪ F`.
- `ReedSolomon.code D k` is the image of `{p in F[X] : deg p < k}` under `p -> (i -> p(D i))`; an `F`-subspace of `ι -> F`. For `k >= n` it is the whole space.
- `ReedSolomon.Smooth D` is the data of a subgroup `H <= F^×` and a unit `a` with `image(D) = {a*h : h in H}`, together with `exists j, n = 2^j`. So "smooth" is a multiplicative coset of a subgroup of 2-power order. `n = 1` is allowed. Smoothness forces `n | q - 1`, hence odd characteristic when `n >= 2`; the characteristic may still be small (extension fields are allowed).

### 2.3 Lists and interleaving [L, definitions]

- `relHammingDist u v = #{i : u i != v i}/n`.
- `closeCodewordsRel C y r = {c in C : relHammingDist(y, c) <= r}` for any real `r` (closed ball).
- `Code.Lambda C delta = sup_f encard(closeCodewordsRel C f delta)`, valued in `ℕ∞`. For a finite alphabet the supremum is attained.
- `interleavedCodeSet (κ := Fin m) C = {V : ι -> (Fin m -> F) | for all j, (i -> V i j) in C}`. The alphabet of the interleaved code is `Fin m -> F`, so the Hamming distance inside `Lambda` counts coordinates `i` at which the whole `m`-tuple differs. `C ^⋈ (Fin m)` unfolds to this set by `rfl`.

Kernel-checked facts used later: `Lambda` is monotone in the radius and constant on each cell `floor(delta n) = const` (`lambda_mono_nnreal`, `lambda_eq_of_floor_eq`).

### 2.4 MCA [L, definitions and bridges]

- A generator is a map `G : S -> (ℓ -> F)`; `AffineLineGenerator F : F -> (Fin 2 -> F)` is `x -> (1, x)`.
- For a linear code `MC` (submodule of `ι -> A`), seed `x`, family `U : ℓ -> (ι -> A)` and real `delta`:

  `IsMCA G MC x U delta  :=  exists T subset ι, |T| >= n(1-delta), (sum_j G(x)_j U_j)|_T in MC|_T, and exists j, U_j|_T not in MC|_T`.

  Here `MC|_T` is the projection of the code to the coordinates `T`.
- `mcaError G MC delta = sup_U Pr_{x uniform in S}[IsMCA G MC x U delta]`, valued in `[0,1]`.
- For the affine line this reads: `mcaError (AffineLineGenerator F) C delta` is the maximum over pairs `(u0,u1)` of `#{gamma in F : gamma bad}/q`, where `gamma` is bad iff some `T` with `|T| >= (1-delta)n` has `(u0 + gamma u1)|_T in C|_T` while not both `u0|_T, u1|_T` lie in `C|_T`.
- Downstream pair form: `mcaEvent C delta u0 u1 gamma := exists S, |S| >= (1-delta)n, (exists w in C agreeing with u0 + gamma u1 on S), and no pair (v0,v1) in C x C agrees with (u0,u1) on S`; `epsMCA C delta = sup_{(u0,u1)} Pr_gamma[mcaEvent]`. **[L]** `mcaEvent_iff_isMCA` and `epsMCA_eq_mcaError` prove these equal to the canonical object for every submodule code.

Kernel-checked structural facts [L] (all upstream unless noted):

1. `mcaError_mono`: monotone in `delta`.
2. `mcaError_eq_of_floor_eq`: depends on `delta >= 0` only through `floor(delta n)`. So `eps_mca(C, .)` is a right-continuous step function, constant on `[e/n, (e+1)/n)`.
3. `epsPg_le_epsCa_le_epsMca`: proximity-gap error <= CA error <= MCA error.
4. `mcaError_eq_epsCa_of_two_mul_lt_dist`: MCA = CA when `2 delta n < d(C)`.
5. `mcaError_interleaved_eq`: `eps_mca(C^{==t}, delta) = eps_mca(C, delta)` for `t > 0` (this is Jo, ePrint 2026/891).
6. `linear_mcaError_ge_information_set`: `eps_mca(C, delta) >= min(floor(delta n)/q, 1)` when `delta n < d(C)` (ABF26 Lemma 4.16, July revision).
7. Downstream `epsMCA_le_iff_floor_budget` and `epsMCA_le_iff_worstCaseIncidenceBounded`: `eps_mca <= eps` iff every pair has at most `floor(eps q)` bad scalars.

Small exact values [C, mine; Appendix A] confirm the event semantics: for `RS` on the order-4 subgroup of `F_5` with `k = 2` the worst bad-scalar counts at `e = 0..4` errors are `1,4,4,4,4` (the campaign reports the same); for `F_13`, `n = 4`, `k = 1`: `1,2,6,6,6`; for `F_7`, `n = 6`, `k = 3`: `1,2,7,7,7,7,7`. In particular `eps_mca(C, 0) = 1/q`, the count at `e` errors is `e+1` for small `e`, and it saturates at `min(q, C(n,k+1))` from `e = n-k-1` on.

### 2.5 Upstream challenge predicates (`GrandChallenges.lean`) [L, definitions]

`gridPt j = j/n`. For a linear code `C` and tolerance `eps`:

`grandMcaChallenge C eps := (exists j < n, mca(j/n) <= eps and mca((j+1)/n) > eps) or (for all j <= n, mca(j/n) <= eps)`

and the same with `Lambda(C^{==m}, .)` and `eps * q` for `grandListDecodingChallenge C m eps`. The prize constants are `prizeRate j = 1/2^{j+1}` (`j = 0..3`), `prizeThreshold = 2^-128`, `prizeDimension j = n / 2^{j+1}`, and `PrizeDomainAdmissible`: `16 <= n` and each `2^{j+1}` divides `n`. `mcaPrize D` and `listDecodingPrize D m` (with `0 < m`) conjoin the four rates.

The data-carrying forms are `GrandMcaResolution` (fields `kStar < n`, `below : mca(kStar/n) <= eps`, `above : mca((kStar+1)/n) > eps`) and `GrandMcaAnswer` (a resolution, or `allGood`), similarly for lists. Proved for a resolution `R` [L]: `R.sublevel_iff : mca(delta) <= eps  <->  delta < (R.kStar+1)/n`, and `kStar_unique`.

**Logical strength.** As propositions, `grandMcaChallenge C eps` and `grandListDecodingChallenge` are classically equivalent to safety at radius 0: if radius 0 is safe, either every grid point is safe or the least unsafe index `j >= 1` gives the crossing `(j-1, j)`. So `mcaPrize D` is equivalent to "`PrizeDomainAdmissible` and `eps_mca(C_j, 0) <= 2^-128` for the four codes", which for a proper Reed-Solomon code means `q >= 2^128`. The proposition carries no information about the threshold; only the datum `kStar` does. (This is my observation; it is elementary and not stated in the repo.)

### 2.6 Downstream contract (`FullPrizeContract.lean`) [L, definitions]

- `Boundary n := Option (Fin (n+1))`. `some e` means "first failing count is `e`"; `none` means "every radius in `[0,1]` is safe".
- `correctBoundary n ans safe := for all delta in [0,1]:  safe delta  <->  (ans = none, or ans = some e and delta < e/n)`.
- `hasPrizeRate n k := 2k = n or 4k = n or 8k = n or 16k = n`.
- `correctForDomain D eps mcaAnswer listAnswer`, for a field `F`, an injection `D` with a `Smooth` instance, `eps >= 0`, and functions `mcaAnswer : ℕ -> Boundary n`, `listAnswer : ℕ -> ℕ -> Boundary n`, is the statement: for every `k` with `hasPrizeRate n k`,
  - `correctBoundary n (mcaAnswer k) (delta -> mcaError (AffineLineGenerator F) (RS[D,k]) delta <= eps)`, and
  - for every `m > 0`, `correctBoundary n (listAnswer k m) (delta -> Lambda(RS[D,k]^{==m}, delta) <= eps * q)`.
- `correctBoundary_unique` [L]: for `n > 0` the boundary is unique.

Relation to upstream: `some e` with `e >= 1` is exactly a `GrandMcaResolution` with `kStar = e-1`; `none` is `allGood`; `some 0` (failure already at radius 0) has no upstream counterpart. The contract drops the upstream requirement `n >= 16` and takes an arbitrary real tolerance.

The file's own header is accurate about its status: "This module defines a specification. It supplies no answer functions or universal proof." For every instance, an answer satisfying `correctBoundary` exists by classical logic (monotone step predicate), so `exists mcaAnswer listAnswer, correctForDomain ...` is trivially true; content can only come from an explicit, evaluable answer.

---

## 3. The "universal rank theorem" (part b)

### 3.1 Statement [L]

`ProximityPrize.RankReview.correctForEveryDomain`: for every finite field `F`, every injection `D : I ↪ F` carrying a `Smooth` instance, and every `eps >= 0`,

`correctForDomain D eps (mcaAnswer D eps) (listAnswer D eps)`,

where, with `B = budget F eps = floor(eps q)`:

- `mcaAnswer D eps k = firstFailure (mcaFails D k B)`, `listAnswer D eps k m = firstFailure (listFails D k m B)`;
- `firstFailure n fails` (in `RankBoundary.lean`) is `some (least e with fails e)` if one exists, else `none`. It is `noncomputable`: it filters `Fin (n+1)` by a `Prop` using classical decidability.

The two component theorems, `mcaAnswer_correct` and `listAnswer_correct`, do not mention `Smooth`; they hold for every injective domain (the list one needs `k <= n`). `correctForEveryDomain` only repackages them under the contract's hypotheses.

### 3.2 The MCA test and why it is equivalent [L; proof idea]

For supports `S` and scalars `c` define subspaces of `F^n x F^n`:

- `foldSpace C S c = {(u0,u1) : (u0 + c u1)|_S in C|_S}`,
- `jointSpace C S = {(u0,u1) : u0|_S in C|_S and u1|_S in C|_S}`,
- `space C G S = intersection over g in G of foldSpace C (S_g) g` for a set `G` of scalars with one support `S_g` each.

`mcaFails D k B e` is: there exist `G subset F` with `|G| = B+1` and supports `S_g` with `|S_g| >= n-e` such that for every `g`, `dim(space ∩ jointSpace(S_g)) < dim(space)`.

Proof idea of `SimultaneousSupportRank.budget_failure_iff` (the file is 188 lines):

1. More than `B` bad scalars for one pair means: there is a set `G` of `B+1` scalars and a single `(u0,u1)` bad at every `g in G`.
2. If `(u0,u1)` is bad at each `g` with witness `S_g`, then `(u0,u1)` lies in `space` and outside each `jointSpace(S_g)`; so no `jointSpace(S_g)` contains `space`, which is the strict dimension inequality.
3. Conversely, if no `jointSpace(S_g)` contains `space`, the `B+1 <= q` proper subspaces `space ∩ jointSpace(S_g)` do not cover `space`, because a vector space over `F_q` is not a union of at most `q` proper subspaces (`Submodule.exists_forall_notMem_of_card_le`, a campaign `ToMathlib` lemma; the sharp classical fact). Any vector outside all of them is a pair bad at all of `G`.

So the test exchanges "exists a received pair" for "exists a family of supports", at the cost of the avoidance lemma. Nothing about Reed-Solomon codes is used.

### 3.3 The list test and why it is equivalent [L; proof idea]

For supports `S_a` (`a = 1..L`, `L = B+1`), each of size exactly `t = n-e`:

- `compatible C S = {(z_a) in C^L : z_a(i) = z_b(i) whenever i in S_a ∩ S_b}`,
- `collisions C S T`, for a set `T` of index pairs, is the subspace where additionally `z_a = z_b` for `(a,b) in T`,
- `rankCount C S m = sum over T subset {a<b} of (-1)^{|T|} q^{m * dim collisions(C,S,T)}`.

`listFails D k m B e` is: some `S` has `rankCount > 0`, with the dimension written as the nullity of an explicit block Vandermonde map (`ListSupportRank.vandermonde`).

Proof idea (`ListSupportRank.lambda_exceeds_iff`, `rankCount_pos_iff`):

1. By inclusion-exclusion, `rankCount` counts the `m`-tuples of compatible families whose `L` interleaved codewords are pairwise distinct.
2. If a ball of agreement `t` around `y` holds `L` codewords, choose `t`-subsets of their agreement sets; overlap compatibility holds because all agree with `y`.
3. Conversely a compatible, pairwise distinct family defines `y` on the union of supports by the common value (well defined by compatibility) and `0` elsewhere.

Again nothing specific to the prize codes enters beyond linearity; the Vandermonde form is bookkeeping.

### 3.4 From grid tests to all real radii [L]

`RankBoundary.firstFailure_correct_of_grid`: if `safe` is decreasing in `delta`, constant on cells `floor(delta n) = const`, and `safe(i/n) <-> not fails(i)`, then `correctBoundary n (firstFailure n fails) safe`. Upward closure of `fails` is derived, not assumed. This is the step-function bookkeeping of Section 2.4, items 1-2.

### 3.5 Assessment

- **What is established.** A correct, kernel-checked, center-free reformulation: the MCA and list thresholds of any linear code presented with coordinates (in particular any Reed-Solomon code on any injective domain) equal the least error count admitting a support-rank certificate. The budget arithmetic `eps -> floor(eps q)` and the endpoint cases (`e = 0`, all-safe) are handled exactly. There are also executable variants (`RankExecutable.correctForEveryDomain`, `mcaBoundaryWith`, `smoothListBoundary`) that enumerate field elements and supports.
- **What is not established.** No threshold is determined for any parameter set by this theorem. Its answer functions are "the least `e` such that there exists ...". The statement is true for the same reason for a random linear code. In particular it carries no information about smooth domains, rates, or field size.
- **Verdict.** A restatement of the definition as a finite search over supports, plus one standard linear-algebra lemma. The first paragraph of `docs/research/proximity-gap/full-prize-review.md` ("Lean proves an exact finite algebraic formula for both operational thresholds on every supplied smooth Reed-Solomon code") is literally true and, read without the following sentence about cost, misleading. The source file itself says: "These formulas give no practical running-time guarantee."

### 3.6 Evaluation cost at `n = 2^30` [C, mine]

Benchmark first prime `q ~ 2^158`, `B = n = 2^30`. Using the campaign's sharpened form of the test (two scalars normalised to 0 and 1, supports of exact size `s = max(n-e, k+1)`; `Frontier/ExactSizeMcaSupport.lean`):

| Quantity | Value |
|---|---|
| MCA, rate 1/2, `e = 268,435,457`: `log2 C(n,s)` | `8.7 * 10^8` |
| number of support assignments `C(n,s)^(B+1)` | `2^(9.4 * 10^17)` |
| number of scalar sets `C(q-2, B-1)` | `2^(1.4 * 10^11)` |
| one certificate: linear system | about `(B+1)(s-k) ~ 2^58` equations in `2n = 2^31` unknowns over a 158-bit field |
| List, rate 1/2, `e = 314,491,700`: support families `C(n,t)^(B+1)` | `2^(1.0 * 10^18)` |
| general inclusion-exclusion sum per family | `2^C(B+1,2) = 2^(5.8 * 10^17)` terms (the campaign reduces this to one comparison per pair when `C(B+1,2) <= q`) |

For comparison, definition-level brute force enumerates received pairs modulo `C x C`, `q^{2(n-k)} = 2^(1.7 * 10^11)` of them, or centers `q^n = 2^(1.7 * 10^11)`. The rank reformulation therefore *enlarges* the search space by an exponent factor of about `5 * 10^6`. Doubling `B` (second prime) doubles the exponents. A single certificate check is itself infeasible. The binary search over `e` (at most 32 probes) is irrelevant next to these numbers.

---

## 4. The sponsor's paper (part c)

### 4.1 Bibliographic facts and versions

G. Arnon, D. Boneh, G. Fenzi, "Open Problems in List Decoding and Correlated Agreement", Cryptology ePrint 2026/680. Received 2026-04-07; three revisions, last 2026-07-06, with note "July 2026 Update: Updated KKH comparison and concrete estimate of attacks. Added MCA lowerbound." (ePrint abstract page, fetched 2026-11-27.)

**Access limitation.** The ePrint PDF endpoint returns HTTP 403 to non-browser clients. I read the full text of the build dated April 8, 2026 (47 pages) from the Internet Archive snapshot of 2026-04-30. For the July 6 revision I rely on (i) the abstract-page note, (ii) the upstream ArkLib audit ledger `docs/kb/audits/open-problems-list-decoding-and-correlated-agreement.md` and `docs/kb/papers/ABF26.md`, which follow the July source statement by statement, and (iii) citations of the July revision in later papers (for example Dao-Kominers-Thaler cite "[ABF26, Lemma 4.16]"). Statement numbers below are those of the April build; where the July numbering differs I give both. Minor stale item in the repo: `docs/kb/papers/ABF26.md` says the manuscript has "no ePrint number"; it is 2026/680.

### 4.2 Definitions in the paper

- **Def. 2.3.** Restricted distance `Delta_T(f,g) = Pr_{i in T}[f(i) != g(i)]`; `Delta(f, C) = min_{g in C} Delta(f,g)`.
- **Def. 2.8.** For `delta in (0,1)`: `Lambda(C, delta, f) := {g in C | Delta(f,g) <= delta}`, `|Lambda(C, delta)| := max_f |Lambda(C, delta, f)|`. Closed balls.
- **Def. 2.9.** `C^{==m} := {(u_1..u_m) | all u_i in C}` as a code of block length `n` over `Sigma^m`. The paper notes `|Lambda(C,delta)| <= |Lambda(C^{==m},delta)| <= |Lambda(C,delta)|^m`, and Lemma 2.10 [GGR11]: for `delta < delta_min`, `eta = delta_min - delta`, `b = ceil(delta/eta)`, `r = ceil(log(delta_min/eta))`: `|Lambda(C^{==m}, delta)| <= C(b+r, r) |Lambda(C,delta)|^r`.
- **Def. 2.11.** `RS[F, L, k] := {f : L -> F | exists poly of degree < k agreeing with f on L}`, `rho = k/n`, `delta_min = 1 - rho + 1/n`.
- **Def. 2.12.** "A set `L subset F` is smooth if it is a multiplicative coset of a subgroup `H subset F^*` whose order is a power of two." (The introduction says "multiplicative subgroup"; the two give equivalent codes under `x -> a x`.)
- **Def. 4.1 (CA).** `eps_ca(C, delta_fld, delta_int) := max_{f1,f2} Pr_gamma[ Delta(f1 + gamma f2, C) <= delta_fld  and  Delta((f1,f2), C^{==2}) > delta_int ]`.
- **Def. 4.3 (MCA).** For an `F`-additive code `C subset (F^s)^n` and `delta in (0,1)`:

  `eps_mca(C, delta) := max_{f1,f2} Pr_{gamma <- F}[ exists S subset [n], |S| >= (1-delta) n :  Delta_S(f1 + gamma f2, C) = 0  and  Delta_S((f1,f2), C^{==2}) > 0 ]`.

  Remark 4.4: no proximity-loss variant of MCA is defined.
- **Fact 4.5.** `eps_pg <= eps_ca <= eps_mca`. **Lemma 4.6** [ACFY25]: equality of `eps_mca` and `eps_ca` for `delta < delta_min/2`. **Lemma 4.7** (April): `eps_mca(C^{==t}, delta) <= t eps_mca(C, delta)`; in the July revision this is Theorem 4.7 [Jo26], an equality.

### 4.3 The two grand challenges (April build, page 5; wording checked against the rendered page)

> **The grand MCA challenge.** We are given a Reed-Solomon code `C := RS[F, L, k]` defined over some smooth evaluation domain `L subset F`. The code has constant rate, and in particular the rate `rho(C) := k/|L|` is one of `{1/2, 1/4, 1/8, 1/16}`. For a given `eps*`, say `eps* = 2^-128`, determine the largest `delta*_C in [0,1]` such that `eps_mca(C, delta*_C) <= eps*`, assuming `|F|` is sufficiently large so that such a `delta*_C` exists.

> **The grand list decoding challenge.** We are given a Reed-Solomon code `C` as in the grand MCA challenge. For a given `eps*`, say `eps* = 2^-128`, and a constant `m`, determine the largest `delta*_C in [0,1]` such that `|Lambda(C^{==m}, delta*_C)| <= eps* |F|`, assuming `|F|` is sufficiently large so that such a `delta*_C` exists.

Accompanying text (close paraphrase):

- Resolving the challenge "requires specifying a `delta*_C` along with a proof that for all `delta > delta*_C` we have `eps_mca(C, delta) > eps*`" (same for lists).
- "Ideally we could determine this `delta*_C` for every Reed-Solomon code ... However, we are mostly interested in determining `delta*_C` when `L` is a smooth domain, `k <= 2^40`, and `|F| < 2^256`."
- "Roughly speaking, the results in Table 1 show that when `|L|/|F| < eps*` then `delta*_C` is at least the Johnson radius minus some small constant. The challenge is to determine when is `delta*_C` greater than the Johnson radius. In particular, for which Reed-Solomon codes of interest is `delta*_C` close to the capacity radius of the code?"
- For lists: "we do not need an efficient list decoding algorithm; we are only interested in the value of `delta*_C`." The bound `eps* |F|` is chosen because protocol soundness contains a term `|Lambda(C^{==m}, delta)|/|F|`.
- MCA is considered only for lines `{f1 + gamma f2}`.

The prize page (proximityprize.org, fetched 2026-11-27; repo transcription `docs/prize-rules-2026-08-20.md`) repeats both statements without the `k <= 2^40`, `|F| < 2^256` range, is still labelled "Preliminary version", sets the deadline 2027-12-31 23:59 UTC, total `$1,000,000`, requires acceptance at a peer-reviewed venue and a public preprint, encourages but does not require Lean, allows AI-aided work if human-verified, encourages partial results, and allows awards to be split. It does not define "resolve". It lists no awards and does not mention the September 2026 results.

### 4.4 Table 1 and the bounds listed

Table 1 (April build), for `C = RS[F, L, k]`, `n = |L|`:

| Distance | MCA error | Reference |
|---|---|---|
| `delta = 0` | `= 2/|F|` | "trivial" |
| `delta < delta_min/2` | `<= O(n)/|F|` | ACFY25, BCIKS20 |
| `delta = J(delta_min) - eta` | `<= n poly(1/eta)/|F|` | BCHKS25, Hab25, BCGM25, BCIKS20 |
| `delta ~ delta_min - 1/Omega(log n)` | `>= n^Omega(1)/|F|`, for large enough `F` | BCHKS25, KK25, CGHLL26 |

**Discrepancy.** By Definition 4.3 extended to `delta = 0`, `eps_mca(C, 0) = 1/|F|` for every proper linear code: with `S = [n]`, if `f2` is not a codeword at most one `gamma` puts `f1 + gamma f2` in `C`, and if `f2` is a codeword the event is empty. `2/|F|` is the value on `[1/n, 2/n)`. Confirmed by exhaustive computation on six small codes [C] and by the repo's kernel-checked `TwoParityMca` [L]. I could not check whether the July revision changed this row.

Positive results quoted, with exact statements:

- **Thm 3.2 (Johnson).** `|Lambda(C, J_{q,l}(delta_min))| <= l`, with `J_{q,l}(d) = (1 - 1/q)(1 - sqrt(1 - (q/(q-1)) ((l-1)/l) d))`. (The April PDF prints the factor inverted as `l/(l-1)`; corrected upstream 2026-06-13 per the ArkLib ledger.) **Cor. 3.3:** every MDS code of rate `rho` has `|Lambda(C, 1 - sqrt(rho) - eta)| <= 1/(2 eta sqrt(rho))`.
- **Thm 4.8** [AHIV17]: every linear code, `delta <= delta_min/3`: `eps_mca = eps_ca <= (n delta + 1)/|F|`.
- **Thm 4.9** (RS, `delta <= (1-rho)/2`): (1) [BCIKS20 Thm 1.4] `eps_mca = eps_ca <= n/|F|`; (2) [BCHKS25 Thm 1.3] for `delta_min/3 <= delta_fld < delta_int`: `eps_ca(C, delta_fld, delta_int) <= max{ (1 - rho - delta_fld)/(delta_fld (1 - rho - 2 delta_fld)|F|), delta_int/((delta_int - delta_fld)|F|) }`.
- **Thm 4.11** (all linear codes, "1.5 Johnson", `delta <= 1 - (1 - delta_min + eta)^{1/3}`): `eps_mca = O(n/(eta |F|))` [GKL24]; `eps_ca(delta, delta + eta) <= 2/(eta^2 |F|)` [BGKS20].
- **Thm 4.12** [BCHKS25 Thm 4.6] (RS, `rho_+ = rho + 1/n`, `delta < 1 - sqrt(rho_+) - eta`, `m = max{ceil(sqrt(rho_+)/(2 eta)), 3}`):

  `eps_mca(C, delta) <= (1/|F|) * [ (2(m+1/2)^5 + 3(m+1/2) delta rho_+)/(3 rho_+^{3/2}) * n + (m+1/2)/rho_+^{1/2} ] = O_rho(n/(eta^5 |F|))`.

- **Thm 4.13-4.14** [GG25]: `tau`-subspace-design codes have `eps_mca(C, 1 - tau(t+1) - 3/(2t)) <= (t n + 4 t^2)/|F|`; folded RS with folding `s > 16/eta^2`: `eps_mca(C, 1 - rho - eta) <= 2n/(eta|F|) + 24/(eta^3 |F|)`. (Internal inconsistency: Section 6.3.2 of the same build uses `(r n + 4 r^3)/|F|` for Theorem 4.13.)
- **Thm 4.15** [GG25 Thm 5.15]: for `eta > c_1 n^{-1/9}` and prime `p > c_2 n`, a uniformly random size-`n` domain gives `eps_mca(C, 1 - rho - eta) <= (2n(1-rho) + O(1/eta^4))/(eta |F|)` with probability `>= 2/3`.
- **Thm 3.4-3.6:** subspace-design and folded RS codes list-decodable to capacity [CZ25]; random-domain RS: for `|F| >= n + k 2^{10 l/eta}`, `Pr[|Lambda(C, (l/(l+1))(1 - rho - eta))| <= l] >= 1 - 2^{-l n}` [AGL24].

Limitations quoted:

- **Lemma 3.7 (Elias).** `|Lambda(C, delta)| >= Vol_q(delta, n)/q^{n-k}`; Cor. 3.8: `>= q^{n(rho - 1 + H_q(delta))}/sqrt(8 n delta (1-delta))`.
- **Thm 3.9** [ST20] generalized Singleton: `|Lambda(C,delta)| <= l` forces `delta <= (l/(l+1))(1-rho)`.
- **Thm 3.12** [BKR06]: for `0 < alpha < beta < 1`, infinitely many `q`: `RS[F_q, F_q, floor(q^alpha)]` has a word with `>= q^{(alpha - beta^2) log q}` codewords at radius `1 - q^{beta - 1}` (extension-field structure). **Thm 3.13** [GHSZ02], **3.14** [JH01]: prime-field and high-rate analogues. **Thm 3.15** (July: 3.16) [CW07]: with `t` least such that `C(n,t)/q^{t-k} <= 1`, an efficient list decoder at radius `1 - t/n` yields discrete logarithms in `F_{q^{t-k}}`.
- **Thm 4.16** (July: 4.17, attributed to KKH26): for every `c > 0`, `rho in (0,1/2)` there are a power of two `n`, a prime field with `|F| = poly(n)`, a smooth `L`, and `RS[F,L,k]` of rate `rho` with `eps_ca(C, 1 - rho - Theta(1/log n)) >= n^c/|F|`. The paper's gloss: "for parameters where CA is used in practice we must have the distance from capacity be `Omega(1/log n)`".
- **Thm 4.17** [CS25 Cor. 1]: if `1 - H_q(delta) + 2/n + sqrt((H_q(delta) - delta)/n) <= rho <= 1 - delta - 2/n` (and `q >= 10`) then `eps_ca(C, delta) = 1`. (July: replaced by CS25 Theorem 3 as Theorem 4.18.)
- **Thm 4.18** (July: 4.19) [BCHKS25 Cor. 1.7]: characteristic 2, `delta_min = 15/16`, `n = |F|^{(1+eps)/2}`: `eps_ca(C, J, J + 1/8 + 1/n) >= n^{2(1-eps)}/|F|`. The paper adds: "it may still be the case that MCA holds with small error beyond the Johnson bound for our main point of interest, which is prime fields over smooth domains."
- **Lemma 4.19** (July: 4.20) [DG25 Thm 2.5]: `eps_ca(C, delta) >= ((q-1)/q) Pr_u[Delta(u,C) <= delta]` below the covering radius.
- **July only, Lemma 4.16:** `eps_mca(C, delta) >= min(floor(delta n)/|F|, 1)` for linear `C` and `delta n < d(C)` (formal statement read from `InformationSetLowerBound.lean` [L]). Not sharp by one: the true small-`e` value is `(e+1)/q`.
- **July only, Thm 3.15 and Appendix C** (restating KKH26; formal transcription in `ListDecodability/Bounds/KKH26.lean` [L]): for a smooth domain with `n = d h` and a family of `khat`-subsets of the order-`h` quotient group:
  - "vanilla": if `(khat-1) d < k <= khat d` then `|Lambda(C, delta_min - (khat d - k + 1)/n)| >= C(h, khat)` (agreement `khat d`);
  - "antipodal": if `(khat-2) d < k <= khat d` then the same ball holds `>= C(h/2, khat/2)` (`khat` even) or `C(h/2 - 1, (khat-1)/2)` (`khat` odd) codewords;
  - CA template: if `(khat-2) d < k <= (khat-1) d` then `eps_ca(C, 1 - khat/h) >= |{sum of S : S a khat-subset}|/|F|`;
  - over a prime field with `q > h^{h/2}` the number of distinct `khat`-subset sums of the order-`h` subgroup is `>= 2^khat C(h/2, khat)` [KKH26 Lemma 1].

Connections (Section 5):

- **Thm 5.1** [GCXK25]: `|Lambda(C,delta)| <= L` implies `eps_mca(C, 1 - sqrt(1 - delta + eta)) <= (L^2 delta n + 1/eta)/|F|` (square-root loss in radius).
- **Thm 5.2** [BCHKS25 Thm 1.9]: if `eps_ca(C, delta + 2/n, 1 - rho - 1/n) < 1/(2n)` then `|Lambda(C, delta)| < |F|`.
- **Thm 5.3** [CS25 Thm 2]: with `C^+ = RS[F,L,k+1]`, if `eps_ca(C, delta) <= eta (1/k - n/(k|F|))` then `|Lambda(C^+, delta)| <= ceil(|F| eps_ca(C,delta)/(1-eta))`.
- **Thm 5.4** [BGKS20]: characteristic 2, `RS[F,F,|F|/8]`: `eps_ca(C, 1 - rho^{1/3}) >= 1 - 1/|F|` although the Johnson list bound at radius 0.55 is about 40.
- Line-decodability (Def. 4.20, Thm 4.21 [GG25]): `(delta, a, n+1)`-line-decodable implies `eps_mca <= a/|F|`. The ArkLib ledger records that the printed definition omits the requirement that the counted challenges be close to the selected codeword, and gives a 3-element counterexample to the printed pair; Lean follows GG25's definition.

### 4.5 Concrete parameter tables (Section 6.3)

Setting: `F` = sextic extension of the KoalaBear field (`p = 2^31 - 2^24 + 1`), `k = 2^20`, `s n = 2^21` (rate 1/2), `t = 128` queries. The toy protocol (Construction 6.2) has round-by-round knowledge error `(eps_mca(C,delta) + |Lambda(C^{==2}, delta)|/|F|, (1-delta)^t)` for every `delta < delta_min` (Lemmas 6.6, 6.8).

- **Table 2** (interleaved RS, `t = 128`): provable error about `2^-64` for every interleaving `s in {2^0..2^12}` (limited by `(1/sqrt 2)^128`), sizes 79.8 KiB to 3.91 MiB.
- **Table 3** (interleaved RS, 128 bits enforced): `t = 259-260`, `eta ~ 2^-8.5`, sizes 161.4 KiB to 7.91 MiB.
- **Tables 4-5** (folded RS): `2^-29` to `2^-118` at `t = 128` for `s = 2^5..2^12`; 128 bits needs `t = 139..563`, minimum size 281.2 KiB.
- Attack side: **Lemma 6.12**: if `|F| > C(|Lambda(C^{==2},delta)|, 2)` the soundness error of Construction 6.9 is at least `|Lambda(C^{==2},delta)|/(|F| + |Lambda(C^{==2},delta)| - 1)`; **Lemma 6.13**: it is at least `eps_ca(C, delta)`.

So the protocol's reduction error at radius `delta` is sandwiched between `max(eps_ca, ~|Lambda^{==2}|/|F|)` and `eps_mca + |Lambda^{==2}|/|F|`; this is the paper's justification for both challenges.

### 4.6 Conjectures, expected values, what counts as progress

- The paper states **no conjecture and no expected numerical value** for `delta*`. The ArkLib ledger mentions a "draft-only MCA conjecture" in the authors' source that is not in the published text; I could not see it.
- The expectations it does state are the three quoted sentences of 4.3 and 4.4: `delta* >= J - small` when `|L|/|F| < eps*`; the question whether `delta* > J` and whether it is close to capacity; distance `Omega(1/log n)` from capacity is forced in general asymptotic statements.
- Section 7 lists directions it regards as valuable: MCA and list bounds for non-polynomial codes; characterising "degenerate" codes for which generic bounds are tight; the effect of interleaving (settled for MCA by Jo, 2026/891); better alphabet/gap trade-offs for subspace-design codes; MCA for univariate-power combinations; derandomising the random-domain results by taking structured `L`. It suggests line-decodability as a route to the MCA challenge.
- "Progress" is defined only by the challenge statements plus the prize FAQ sentence that significant partial contributions are encouraged.

### 4.7 Lean versus paper: discrepancies

| Item | Paper | Lean | Verdict |
|---|---|---|---|
| Balls | `Delta(f,g) <= delta`, `delta in (0,1)` | `<= r`, any real `r` | match; Lean extends to endpoints |
| List size | `max_f` | `sup_f` in `ℕ∞` | match for finite alphabets |
| Interleaved distance | columns over `Sigma^m` | coordinates over `Fin m -> F` | match |
| MCA witness set | `|S| >= (1-delta) n` | `|T| >= n(1-delta)` (real inequality) | match |
| MCA event | `Delta_S(f1+gamma f2, C) = 0` and `Delta_S((f1,f2), C^{==2}) > 0` | fold in `C|_T` and some row not in `C|_T` | equivalent for linear codes [L] |
| `delta` range of the definition | `(0,1)` | all reals; contract quantifies `[0,1]` | Lean supplies the endpoints the challenge needs |
| Sampling | uniform `gamma in F` | uniform via `SampleableType`, proved equal to the PMF form [L] | match |
| Smooth | coset of 2-power subgroup (Def. 2.12); "subgroup" in the introduction | coset, `n = 2^j`, `j >= 0` | match with Def. 2.12 |
| Rates | "constant rate ... one of 1/2, 1/4, 1/8, 1/16" | exact equality `2^j k = n` | match |
| Length | none stated | upstream requires `n >= 16`; downstream does not | immaterial |
| Tolerance | "say `2^-128`" | upstream fixes `2^-128`; downstream any real | match |
| Field range | "mostly interested in" `k <= 2^40`, `|F| < 2^256` | no restriction | Lean more general |
| **"largest `delta*`"** | largest `delta` with `eps <= eps*`, and `eps > eps*` for all larger `delta` | first failing integer `e` (safe iff `delta < e/n`), or all-safe | **differs; see below** |
| `m` | "a constant `m`" | every `m > 0` | Lean more general |

On the last substantive row: both `eps_mca(C, .)` and `|Lambda(C^{==m}, .)|` are constant on `[e/n, (e+1)/n)`. The safe set in `[0,1]` is therefore empty, `[0, e*/n)` with `1 <= e* <= n`, or `[0,1]`. A largest safe radius exists only in the third case. For MCA the third case requires `C(n,k+1) <= B` when `C(B+1,2) <= q` (repo [L], `ToleranceCircuitCriterion`; the same circuit count is Jo's Theorem 4.3); for lists it never occurs when `eps* < 1` and `k, m >= 1`, since the radius-1 list is the whole code. So the sponsor's clause "assuming `|F|` is sufficiently large so that such a `delta*` exists" is, read literally, either vacuous for lists or forces the all-safe case for MCA, which is outside the range of interest (it needs `q > 2^128 C(n,k+1)`). Any workable reading takes `delta*` to be the non-attained supremum `e*/n`, or the last safe grid point `(e*-1)/n`; the two differ by `1/n`. The Lean contract's `some e` encodes exactly this, and Jo's published Theorem 5.2 uses the same reading ("`E_bad/64` is the nonattained supremal real threshold"). A submission should state the reading explicitly.

---

## 5. The literature, 2020-2026 (part d)

Access notes: full texts read for BCIKS20, WHIR, BCHKS25, CS25, DG25, GG25 (statements via ABF26), Hab25/BCGM25 (via ABF26), S-two whitepaper Appendix A, KKH26, Kambire, Jo (2026/891 and 2026/1432), BCPZZ (ECCC TR26-164, original), Jeronimo (TR26-169), Dao-Kominers-Thaler (2026/2056), Harsha-Kumar-Saptharishi, Kopparty-Sha, Alrabiah-Goyal-Guruswami, Chiesa-Weissenberg-Yogev-Zheng, Li-Wan, Zhu-Wan, Di Benedetto et al. Only abstracts were accessible for Al Kindi (2026/2245), Manzur (2026/2617), Dao-Kominers-Thaler-Zheng (2026/2424), Chojecki (2026/1463, 2026/1479). The site better.codes could not be fetched; its content is reported via DKT26 Section 10.5 and the public GitHub README.

### 5.1 Up to the Johnson radius

- **BCIKS20** (Ben-Sasson, Carmon, Ishai, Kopparty, Saraf; FOCS 2020, J. ACM 2023; ePrint 2020/654). Thm 1.2/1.4: for `V = RS[F_q, D, k]`, `rho = (k+1)/n`, if `Pr_z[Delta(u0 + z u1, V) <= delta] > eps` then `u0, u1` agree with codewords on a common set of density `>= 1 - delta`, where `eps = n/q` for `delta <= (1-rho)/2` and `eps = (k+1)^2/((2 min(eta, sqrt(rho)/20))^7 q)` for `delta = 1 - sqrt(rho) - eta`. Proof: run Guruswami-Sudan over the function field `F_q(Z)`, show the interpolant has a factor linear in `Z`. **Conjecture 8.4** (up to capacity): the same holds for all `delta <= 1 - rho - eta` with `eps <= n^{c_2}/((eta rho)^{c_1} q)`.
- **DEEP-FRI** (BGKS20) **Conjecture 2.3**: list size `<= (n/eta)^{C_rho}` at `delta <= 1 - rho - eta`. **WHIR** (ACFY, ePrint 2024/1586) **Conjecture 4.12**: MCA for smooth RS codes, (1) up to Johnson with error `(l-1) 2^{2m}/(|F| (2 min{1 - sqrt(rho) - delta, sqrt(rho)/20})^7)`, (2) up to capacity with error `(l-1)^{c_2} d^{c_2}/(eta^{c_1} rho^{c_1+c_2} |F|)`.
- **BCHKS25** (ePrint 2025/2055; STOC 2026): Thm 1.3 (near unique decoding, with proximity loss, `O(1)` exceptions); Cor. 1.4: for `gamma in [delta/3, delta/2 - 3/(delta n)]`, more than `gamma n + 1` close scalars force correlated agreement (tight); Thm 1.5/4.6: Johnson range with `O_rho(n/eta^5)` exceptions (the bound of ABF Thm 4.12).
- **Hab25** (2025/2110), **BCGM25** (2025/2051): the mutual form up to Johnson; all polynomial generators.
- **DKT26 Thm 5.12** (Dao, Kominers, Thaler; ePrint 2026/2056): every field, every evaluation set, `1 <= D = k-1 <= n-2`, `rho_- = D/n`, agreement `a = sqrt(rho_-) + eta_0`, `m = max{ceil(sqrt(rho_-)/(2 eta_0)), 3}`, `t = m + 1/2`: the bad set has size `< (8/3) n t^3/rho_-`, i.e. `O_rho(n/eta_0^3)`. At the minimum multiplicity this is `229 n, 457 n, 915 n, 1829 n` at the four rates [C, mine]. Lean-verified in ArkLib [L, upstream; present in this repo under `ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/`].
- **Lower bound at fixed radius:** ABF Lemma 4.16 (`>= floor(delta n)/q`), and Chiesa-Weissenberg-Yogev-Zheng (arXiv 2611.15128; ePrint 2026/2863): scalar combiners have worst-case MCA error `Omega_{rho,eta}(n/q)` at agreement `(sqrt(rho)+eta) n`, while their affine combiner `f + (alpha + beta x) g` achieves `O_{rho,eta}(1/q + n^2/q^2)` with one coordinate of agreement loss.

Implication for the prize: for `B >= C_rho n/eta^3`, `delta*_mca >= J - eta`. For `B` of order `n` these bounds are vacuous, and the linear dependence on `n` is optimal.

### 5.2 The refuted up-to-capacity conjectures

- **Diamond-Gruen** (ePrint 2025/2010): for every `c*` there are RS families (rate and relative shortfall both tending to 0) with `Pr_u[d(u,C) <= z] > n^{c*}/q`; with their Thm 2.5 this refutes BCIKS20 Conj. 8.4 as written. They propose Conj. 5.1 with constants depending on `rho, eta` and only for large `n`.
- **Crites-Stewart** (ePrint 2025/2046): the conjectures of BCIKS20, WHIR and DEEP-FRI fail beyond the entropy radius: lists are exponential once `H_q(delta) > 1 - rho`. Thm 2: if RS[k] has CA over lines at `f < n-k-1` errors with error `eps < (q-n)/(kq)`, then RS[k+1] is `(f/n, L)`-list-decodable with `L = ceil(eps q (q-n)/(q - n - k eps q))` (`<= 2 eps q` for `eps < (q-n)/(2kq)`). They propose replacing `delta <= 1 - rho - eta` by `H_q(delta) <= 1 - rho - eta` over prime fields.
- **BCHKS25 negative results:** Thm 1.6/Cor. 1.7 (characteristic 2, random `F_2`-subspace domains): `n^{tau(1-eps)}` exceptions at radius `1 - 4 lambda_tau`, and `n^{2(1-eps)}` at exactly Johnson for `delta = 15/16`. Thm 1.13 (prime fields, conditional on the sumset "admissibility" Conjecture 1.12): `>= a` close scalars at radius `delta - 2/b`.
- **KKH26** (Krachun, Kazanin, Haboeck; ePrint 2026/782) and **Kambire** (arXiv 2604.09724). KKH Thm 1: for `tau >= 1`, `delta in (0,1)`, `beta > max{tau+1, 12/5}` there are infinitely many `n = 2^b` and primes `p = Theta(n^beta)`, `p = 1 mod n`, and a code on the order-`n` subgroup with distance `delta* = delta + o(1/log n)` such that for `eta = (c/(tau log n))(1+o(1))`, `c = c(delta*) in (0,1)`: (1) some word has `>= 2^{c/eta} = n^{tau - o(1)}` codewords at radius `delta* - eta`; (2) some line has `>= 2^{c/eta}` points at distance `<= delta* - 2 eta` while `Delta(u1, C) >= delta* - eta`. Prop. 1 gives `c = rho + H(2 rho)/2` for `rho <= 1/2`. Proof: with `G` the order-`s` subgroup (`s = Theta(log n)`), `n = s m`, the vanishing polynomial of a union of `r` cosets is `X^{rm} - e_1(S) X^{(r-1)m} + (degree <= (r-2)m)`; so `X^{rm} - lambda X^{(r-1)m}` agrees with a codeword of degree `<= (r-2)m` on `rm` points for every `lambda` in the `r`-fold distinct sumset of `G`. The number-theoretic input is that these sums stay distinct modulo suitable primes (resultant bound plus a quantitative Linnik theorem). This refutes the "polynomial in `1/eta`" form of all three conjectures on smooth prime-field domains.
- **DKTZ26** (Dao, Kominers, Thaler, Zheng; ePrint 2026/2424; abstract only): over binary fields with additive domains, beyond-Johnson gaps fail outright: at rate 1/4 two words each agreeing with codewords on at most 25% of positions have combinations approaching 50% agreement for superpolynomially many challenges, and one word has superpolynomially many codewords at agreement approaching 50%; at rate 1/16, `(N-1)(N-2)/6` exceptional challenges at Johnson itself when the domain lies in a proper subfield. Lean-verified.
- **AGG26** (Alrabiah, Goyal, Guruswami; arXiv 2611.07607, 5 Nov 2026): Thm 1.1: for a prime power `q0` and `R in {q0^-2, (1 - 1/q0)^2}`, the full-length RS code over `F_{q0^{4t}}` has `n^{Omega(log n)}` codewords at radius `1 - sqrt(R) + O(n^{-1/4})`: in small characteristic Johnson is the true threshold for polynomial lists. Thm 1.2: for `m = 2 mod 3` and infinitely many primes `p`, the full-length code over `F_p` of dimension `2(p+m-1)/(3m)` has a word at distance exactly `p - (p-1)/m` from at least `n` codewords (rate 1/3, radius 1/2 for `m = 2`). Thm 1.4: for every `l`, rate `Omega(1/l)`, not `(1 - R - Omega(1/l^2), n^l/2)`-list-decodable. Proof idea of 1.2: the agreement sets are images `f_a(H)` of a subgroup `H` under the permutation polynomials `f_a(X) = (X+a)^3 - a^3`; the product `prod_{u in H}(X - f(u))` keeps the top part `X^t` with a gap of about `t/deg f`. The moved sets are not contained in any small subgroup, so the construction needs (nearly) full length; it does **not** apply as stated to smooth domains with `n << p`.

### 5.3 Beyond Johnson: the hidden-derivative results (September 2026)

Chronology (as recorded in DKT26 Section 10.2): 2026-08-27, Naskrecki's submission 122 to the companion challenge certifies, for the fixed instance `n = 2^18`, `k = 2^17` over the KoalaBear sextic extension, a list bound at radius `76790/2^18 ~ 0.29293 > 1 - 1/sqrt 2`; 2026-09-04, BCPZZ (low rate) and an MCA manuscript in K. Z. Zheng's repository; 2026-09-05, BCPZZ all-rate revision and Jeronimo; 2026-09 (mid), DKT26; 2026-10-06, Harsha-Kumar-Saptharishi exposition. All disclose substantial AI assistance.

**Method (first order).** If `P(alpha) = b` then `P(alpha + T) - b - T P'(alpha + T) = 0 mod T^2`. Seek `Q(X, Y0, Y1) != 0` such that for every received pair `(alpha_i, y_i)`, `Q(alpha_i + T, y_i + T Y1 + T^2 V, Y1) = 0 mod T^m` identically in the formal variables `V, Y1`. Then every `P` with `P(alpha_i) = y_i` has `(X - alpha_i)^m | Q(X, P, P')`. Restrict the monomials so that `deg_X Q(X, P, P') < m A` for `deg P < k`; `A` agreements then force the differential equation `Q(X, P, P') = 0`. No derivative values are received. The local conditions are far from independent (a "divisibility kernel"), and counting coefficients against the rank of the conditions gives a nonzero `Q` exactly when the agreement exceeds a threshold below Johnson. Solutions of degree `< k` are recovered from an initial jet by Taylor reconstruction (Kopparty's multiplicity-code decoder), which divides by `1, ..., k-1`; hence the hypothesis characteristic `0` or `> k-1`. Counting close solutions uses the degrees of the solution families and Bezout-type intersection with agreement constraints; MCA runs the interpolation over `F(Z)` and follows solution families along the line.

**Exact statements.**

- **BCPZZ** (Brakensiek, Chen, Putterman, Zhang, Zheng; ECCC TR26-164). Thm 4.1 (original): for `theta, eps in (0,1)` with `eps < (theta^3 (1-theta)/768)^{(5+theta)/(1-theta)}`, `k > ceil(eps^{-3/theta})`, `k/n <= (1-theta) eps`, prime `q >= max(n, 4 eps^{1 - 9/theta} n/k)`: for any `n` distinct points, all polynomials of degree `< k` with agreement `>= eps n` are found in time `q^{O(eps^{-12/theta})}`; list size `<= q^{O(eps^{-3/theta})}`. Revision 1 extends to all constant rates by padding (credited to Alrabiah, Goyal, Guruswami).
- **Jeronimo** (ECCC TR26-169; arXiv 2609.05870). Thm 1.1: fix `gamma in (0,1)`; for `n >= n_0(gamma)`, prime `q >= n`, any `n` points, `1 <= k <= (1-gamma) n`: the list at radius `1 - k/n - gamma` has size `<= n^{C_list(gamma)}`, independent of `q`, found in `q^{C_alg}` operations. Thm 1.2: the number of bad parameters on any line (indeed any fixed-degree curve) at radius `<= 1 - k/n - gamma` is `<= n^{C(gamma)}`, with exact agreement supports and no proximity loss; `err_MCA <= n^{C(gamma,1)}/q`. Section 8.4: the counting extends to characteristic `p > max{k-1, B_gamma}`. Cor. 8.3 applies this to the prize: for `q > 2^lambda n^{C*}` both targets hold at `rho = 1 - R - gamma`; "These are lower-bound certificates for the safe radius, not a determination of the largest safe radius", and "the fixed-slack statements here do not address ... the exact integer-error boundary".
- **DKT26** (ePrint 2026/2056).
  - **Thm 1.1/5.7/5.8 (first order).** Let `a_1(rho)` be: for `rho >= rho_c = 11 - 3 sqrt 13 ~ 0.18335`, `a_1 = (3 rho + 2 sqrt(rho (5-rho)(2-rho)))/(8 - rho)`; for `rho < rho_c`, `a_1 = sqrt(rho/2)(1 + u)` with `u > 0` the root of `u^2 (u+3) = sqrt(rho/2)`. For `a = a_1(rho) + eta_1 < 1`, `2 <= k <= rho n`, `A >= a n`, characteristic `0` or `> max{k-1, B_d}` with `B_d = O_rho((eta_1 + 1/n)^{-1})`, and any `n` distinct points: list size `O_rho(n/eta_1^2)` and bad set `O_rho(n^2/eta_1^4)`. The Lean form in this repo [L, upstream] is `firstOrderBranch_finiteLength_mcaError_le`: `mcaError (AffineLineGenerator F) (RS[D,k]) (1 - (a_1(rho) + eta)) <= min(1, 140 C_rho^6 n^2/(eta^4 q))` with list bound `7 C_rho^3 n/(eta + 1/n)^2`, for an explicit `C_rho >= 1` that I did not evaluate.
  - **Thm 5.13 (uniform, gap 6/25).** For `delta >= 0.24`, characteristic `0` or `> k-1`, `A >= k + delta n`: list `<= 307 n`; bad set `<= 1,325,775 n^2`.
  - **Thm 1.2/6.8 (capacity).** For `0 < delta < 0.24`, `d_delta = ceil(exp(1.5/delta))`, `n >= N_delta`, characteristic `> k-1`: list `<= C_delta n^{d_delta}`, bad set `<= C_delta n^{d_delta + 1}`. The fixed-order theorem (6.7) is stated only for derivative order `d >= 500`.
  - Section 10.4 notes that no bound uniform in a shrinking gap is possible (KKH26), and that a large field of small characteristic does not help.
- **Harsha, Kumar, Saptharishi** (arXiv 2610.08610): exposition; restates BCPZZ for `q >= n`, `p > k` and Jeronimo's proximity-gap theorem with `L = n^{C(eps, rho)}`. Their introduction says both the list-decodability and the proximity-gaps questions "were resolved in the last few weeks with AI assistance". That is the qualitative, fixed-gap question, not the sponsor's "largest `delta*`".

Values of the first-order curve [C, mine]:

| Rate | `a_1(rho)` | safe radius `1 - a_1` | Johnson radius | capacity | `(1-a_1) n` at `n = 2^30` |
|---|---|---|---|---|---|
| 1/2 | 0.689898 | 0.310102 | 0.292893 | 0.5 | 332,969,542 |
| 1/4 | 0.468792 | 0.531208 | 0.5 | 0.75 | 570,379,879 |
| 1/8 | 0.319059 | 0.680941 | 0.646447 | 0.875 | 731,154,480 |
| 1/16 | 0.218108 | 0.781892 | 0.75 | 0.9375 | 839,549,996 |

**Other beyond-Johnson results.**

- **Jo** (ePrint 2026/1432, July-August 2026). Thm 3.4: at fixed rate `1/r` and `h` integer steps beyond the exact Johnson count, at most `O_{r,h}(K^6)` bad parameters on any evaluation set (shortening on agreement sets plus BCHKS). Thm 4.2 (circuit-incidence bound for MDS codes): `B_C(E) <= min_{K+1 <= a <= T_eff} floor(C(n,a)/C(T_eff - 1, a-1))` with `T_eff = max{n-E, K+1}`. Thm 4.3: for `T = n-E <= K+1` and `M = C(n,K+1)`: `M q/(q+M-1) <= B_C(E) <= min{M,q}`, with equality `B_C(E) = M` when `q > C(M,2)`. Thm 5.1: over `Q = 2^256 - 255 * 2^128 + 1` with `K = 2^18`, the first integer budget beyond Johnson is safe at `2^-128` at all four rates. **Thm 5.2: exact thresholds at length 64** over four explicit primes of 150-186 bits: `E_bad = 31, 47, 55, 59` at rates 1/2, 1/4, 1/8, 1/16 (11, 13, 12, 8 steps beyond Johnson). Prop. 5.3: at `n = 128` over `Q` every radius is safe. This is published prior art for the campaign's circuit-count endpoint results and its small-length exact tables.
- **Chojecki** (ePrint 2026/1463, 2026/1479; abstracts): shortening bounds at fixed relative excess with exponential budgets; four length-512 certificates at `2^-128`; a statement of the open "subexponential-budget smooth frontier".
- **Kopparty-Sha** (ECCC TR26-282; arXiv 2610.38022): Johnson bound with hints. For any code of distance `delta`, if the received word `r` has even one codeword within `J(delta) - eps`, then the list around `r` at radius `J(delta) + eps'` has constant size; the optimal radius for one or several hints is the value of a convex program; weighted Guruswami-Sudan decodes RS to that radius. Applies to all codes and all characteristics, but only around centers that have a hint.
- **Manzur** (ePrint 2026/2617; abstract): `(p,L)`-list-decodability implies MCA slightly *above* `1 - sqrt(1-p)`; two separating families of linear codes show that `eps_MCA(1 - (1-p)^alpha) <= poly(n,L)/|F|` with `alpha > 1/2` cannot follow from list-decodability alone, and that polynomial MCA at `gamma` can coexist with `n^{omega(1)}` lists at `p < gamma`. So the hoped-for "collapse" of the two challenges cannot be a general fact about linear codes.

### 5.4 Structured lower bounds near capacity on smooth domains

- **Al Kindi** (ePrint 2026/2245, 28 Sept 2026; abstract only). Let `n = h s`, `h >= 2`, `1 <= m <= s-2`. A code of dimension `kappa = m h` on the order-`n` subgroup has a word with at least `C(s-1, m+1)/s` codewords at agreement `kappa + 2h - 1`, over every field containing the roots of unity. Asymptotically `2^{(2 - o(1)) H(rho)/eta}` at agreement `rho + eta`, doubling ABF's antipodal exponent; hence `c_2 >= 2` in the S-two conjecture.

  **Reconstruction of the proof [P, mine; C].** Let `Q` be the order-`s` quotient group (image of `x -> x^h`) and reserve `y_0 in Q`. For an `(m+1)`-subset `S` of `Q minus {y_0}` with product `P`, write `V_S(y) = prod_{a in S}(y - a) = y W_S(y) + (-1)^{m+1} P` with `deg W_S = m`, `W_S` monic. Put `g_S(x) = x^{mh} - W_S(x^h)`, of degree `<= (m-1)h`. On the `(m+1)h` points with `x^h in S`, `W_S(x^h) = (-1)^m P x^{-h}`, so `g_S(x) = f(x) := x^{mh} - (-1)^m P x^{-h}` there. Let `Z_R` vanish on `h-1` points of the fiber over `y_0`. Then `g_S Z_R` has degree `<= mh - 1 < kappa` and agrees with `f Z_R` on `(m+1)h + (h-1) = kappa + 2h - 1` points. Distinct `S` with the same product give distinct `g_S` (the coefficients are `e_1(S), ..., e_m(S)` and `e_{m+1}(S) = P`). Pigeonhole over the `s` possible products gives the count. Numerical check on six instances (e.g. `p = 193, n = 64, s = 16, m = 8`: 315 codewords at agreement exactly 39; bound 312.8) confirms it.

- Consequence at the prize rates [C, mine], taking the least power of two `s` with `C(s-1, m+1)/s > B`, `m = rho s`; the list first failure is at most `n - (m+2) n/s + 1`:

| Budget | 1/2 | 1/4 | 1/8 | 1/16 |
|---|---|---|---|---|
| `B = 2^30` or `2^31`, `n = 2^30` | 503,316,481 (`s=64`) | 771,751,937 (`s=64`) | 922,746,881 (`s=128`) | 989,855,745 (`s=128`) |
| campaign upper list brackets (first prime) | 500,520,279 | 771,728,668 | 921,069,147 | 989,855,734 |
| `B = 2^128`, `n = 2^30` | 528,482,305 (0.49219) | 796,917,761 (0.74219) | 931,135,489 (0.86719) | 1,002,438,657 (0.93359) |

  The campaign's upper list brackets are this construction with small refinements. The `B = 2^128` row agrees with the campaign's formula "`(h - j - 2) m + 1` errors" (`SmoothReservedListBoundary.lean` [L]).

- For MCA the same template (ABF Appendix C) gives `eps_ca(RS[k], 1 - khat/h) >= #{distinct khat-subset sums of the order-h group}/q`. Unconditionally the count is known only when `q > h^{h/2}` (resultant bound); at `q ~ 2^256` that covers `h <= 64`, where the count (at most `3^{32}/2 ~ 2^50` at rate 1/2) is below `2^128`. Unconditional MCA failure near capacity therefore goes through lists: by CS25 Thm 2, once RS[k+1] has a list larger than about `2B` at some radius, RS[k] fails CA (hence MCA) at budget `B` at that radius.

- **Generic (structure-free) bound.** By Elias/CS25/DG25 lists exceed any budget `< q` once `H_q(delta) > 1 - rho` up to `O(1/n)`, i.e. beyond `delta ~ 1 - rho - H(rho)/log2 q`. At `q = 2^256` the gaps are `1/256, 0.00317, 0.00212, 1/759`; this is the source of the campaign's uniform failure radii `127/256, 191/256, 223/256, 479/512`.

### 5.5 Random and folded codes, and the S-two conjectures

- Random-domain RS: capacity list decoding (BGM23, GZ23, AGL24, AGGLZ25) and MCA with error `O(n)/(eta q) + O(1/(eta^5 q))` (GG25; improved to match subspace-design parameters by Goyal-Guruswami-Sun-Wootters, arXiv 2607.08516 and 2610.38862). Folded RS and multiplicity codes: capacity MCA with linear-in-`n` error (GG25; Jeronimo-Liu-Rajpal).
- **S-two whitepaper** (Carmon, Goldberg, Haboeck, Lerer, Lesokhin; ePrint 2026/532, Appendix A.5) [H]:
  - **Conjecture 1.** For every `rho in (0,1)` there are "relatively small" constants `c_1, c_2 >= 1` such that every RS code of rate `rho` over a prime field `F_p` is list-decodable up to the Elias radius `r_E(rho)` (`rho = 1 - H_p(r_E)`), with list size `l(theta) <= c_1 2^{c_2 H(rho)/eta}` at `theta = 1 - rho - eta`.
  - **Conjecture 2.** Every RS code over a prime field (or with alphabet in an extension of one) is line-decodable up to the Elias radius with threshold `a = l(theta) n + o(n)`; hence soundness error `<= l(theta) n/|F| + o(n/|F|)`.
  - They use `c_1 = c_2 = 1` for deployed parameters. Status: `c_2 >= 2` (Al Kindi); Conjecture 1 as stated for every prime-field domain is false (AGG26 Thm 1.2 gives lists of size `n` at a constant gap for full-length codes); for smooth domains with `n << p` nothing contradicts `c_2 = 2`.

### 5.6 Classical list-size counting and exponential sums

- **Cheng-Wan** (SIAM J. Comput. 37 (2007)). For `RS[F_q, S, k]` and a monic `h` of degree `t-k`, the codewords at agreement `t` with a suitable word correspond to `t`-subsets `A` of `S` with `prod_{a in A}(x - a)` in a prescribed residue class mod `h`; pigeonhole gives a word with at least `C(n,t)/q^{t-k}` codewords at agreement `t`. With `h = x^{t-k}` this is: prescribe `e_1(A), ..., e_{t-k}(A)`. Their hardness theorem is ABF Thm 3.15. Implication: lists exceed `B` once `C(n, k+j) > B q^j`; for `n = 2^30`, `q = 2^256` this is the entropy bound of 5.4 again.
- **Li-Wan** (Finite Fields Appl. 14 (2008); arXiv 0708.2456). With `N(k,b,D)` the number of `k`-subsets of `D` summing to `b`: Thm 1.2: `N(k,b,F_q^*) = (1/q) C(q-1,k) + (-1)^{k + floor(k/p)} (v(b)/q) C(q/p - 1, floor(k/p))`, `v(b) = -1` for `b != 0`, `q-1` for `b = 0`; `N(k,b,F_q) = (1/q) C(q,k)` if `p` does not divide `k`. Thm 1.1 (prime `q`, `|D| = n <= q-2`): `|N(k,b,D) - (1/q) C(n,k) + ((-1)^k/q) C(k+q-n-1, q-n-1)| <= C(k+q-n-2, q-n-2)`. Useful only when `q - n` is tiny.
- **Zhu-Wan** (Finite Fields Appl. 18 (2012); arXiv 1101.0289), subgroup `H` of index `m` in `F_q^*`, `1 <= k <= |H|`, `b != 0`: `|M_H(k,b) - (1/q) C(|H|, k)| <= (2/sqrt q) C(sqrt q + k + q/(mp), k)`. Non-trivial only for `|H| >> sqrt q`.
- **Bourgain-Glibichuk-Konyagin** (J. London Math. Soc. 73 (2006)): for every `gamma > 0` there is `nu(gamma) > 0` with `max_{a != 0} |sum_{x in H} e_p(a x)| <= |H| p^{-nu}` for all subgroups `|H| >= p^gamma`. `nu` is not explicit in a usable form. Explicit results need larger subgroups: Heath-Brown-Konyagin (`|H| > p^{1/3}`), Di Benedetto, Garaev, Garcia, Gonzalez-Sanchez, Shparlinski, Trujillo (arXiv 2003.06165): `<= |H|^{1 - 31/2880 + o(1)}` for `|H| > p^{1/4}`.

Implication for the prize: with `n <= 2^40` and `q` between `2^158` and `2^256`, `|H| = q^{0.12 .. 0.25}`. The subset-sum asymptotics are vacuous, explicit exponential-sum bounds do not apply, and BGK gives an unquantified saving. Even square-root cancellation would only control lists around special (monomial-type) centers, not all centers. These tools give no bound on `delta*`; the hidden-derivative method needs none of them.

### 5.7 Papers claiming resolution

No paper claims to determine `delta*` for the prize parameter range. The closest claims:

- Qualitative resolution at fixed gap in large characteristic: BCPZZ, Jeronimo, DKT26 (5.3).
- Exact thresholds for specific small codes: Jo (length 64, four rates; all-radius at length 128); Chojecki (length 512 certificates).
- Negative resolution in characteristic 2 and small characteristic: DKTZ26, AGG26.
- The companion challenge (GitHub `proximity-prize/proximity-prize`; site better.codes, built by Yukon and zkSecurity) fixes `n = 2^18`, `k = 2^17`, interleaving 8, `q = p^6` with `p = 2130706433` (`B = floor(q/2^128) ~ 2^57.9`), 128 queries; a lower-track entry is a Lean-checked safe radius. Reported by DKT26: Johnson certificate `A = 185,372` agreements (63.99 bits); DKT's own finite certificate `A = 183,210` (66.15 bits); best promoted certificate as of 2026-09-15 `A = 181,284` (radius 0.30846, 68.11 bits), still above the limiting first-order agreement `0.689898 n = 180,852`. The upper track has an attack using the fibers of `x -> x^512`. A binary-field profile was added later. I could not read the live leaderboard.

### 5.8 What the literature implies at concrete parameters

All rows are for large characteristic (`p > k`). "Safe" means both list and MCA budgets hold; numbers are relative radii.

**(A) `n = 2^30`, `q ~ 2^256`, `B = 2^128`** (the sponsor's stated range).

| Rate | proven safe [P/L] | proven unsafe [P; C mine] | conjectural threshold [H] (`c_2 = 2`): list / MCA |
|---|---|---|---|
| 1/2 | `0.3101 - eta_1` (DKT Thm 5.8) | list 0.49219; generic 0.49609 | 0.4844 / 0.4796 |
| 1/4 | `0.5312 - eta_1`; 0.51 with constants `307n`, `1.33*10^6 n^2` (Thm 5.13, needs `q >= 2^208.4`) | 0.74219 | 0.7373 / 0.7334 |
| 1/8 | `0.6809 - eta_1` | 0.86719 | 0.8665 / 0.8639 |
| 1/16 | `0.7819 - eta_1` | 0.93359 | 0.9322 / 0.9306 |

Here `eta_1` is forced by `140 C_rho^6 n^2/eta_1^4 <= 2^128`, i.e. `eta_1 >= 3.4 C_rho^{1.5} 2^-17`. The capacity theorem contributes nothing at this size: it needs `n^{d+1} <= 2^128`, so `d <= 3`, while gaps below 0.24 need `d >= 519`. The conjectural columns solve `2^{2 H(rho)/eta} = B` (list) and `n 2^{2H(rho)/eta} = B` (MCA).

**(B) The campaign's benchmark primes, `n = 2^30`, `B = n` or `2n`.**

- MCA: the Johnson-range theorems need `B >= 229 n` (rate 1/2) to `1829 n` (rate 1/16) even at their weakest setting, so they give nothing. The first-order theorem needs `B ~ n^2`. Published general facts that do apply: `>= e` bad scalars at `e` errors (ABF Lemma 4.16) and `<= e+1` up to roughly the unique-decoding radius (AHIV17 for `e <= (n-k+1)/3`, BCHKS Cor. 1.4 up to `delta/2 - 3/(delta n)`). The campaign's exact values and brackets, which lie between the unique-decoding and Johnson radii, are therefore outside what the literature covers; they are statements about the constant `c(rho, delta)` in `eps_mca = c n/q`.
- Lists: the only general bound with constant 1 is the Johnson bound, which gives `|list| <= n` up to about one error past the exact Johnson count. First-order hidden-derivative bounds have leading constant at least `4 rho` times parameters `>= 1` and need budgets of tens of `n` (the campaign reports `81n, 53n, 32n, 20n` for its own variant; DKT Thm 5.13 gives `307 n` at gap 0.24). The upper side is the Al Kindi construction. The windows are therefore `[0.2929, 0.466]`, `[0.5000, 0.719]`, `[0.6464, 0.858]`, `[0.7500, 0.922]`.

**(C) Companion-challenge instance** (`n = 2^18`, rate 1/2, `B ~ 2^58`): certified safe 0.30846; first-order limit 0.31010; the Al Kindi construction with `s = 128` gives failure by 126,977 errors, radius 0.48438 [C, mine]; conjectural (`c_2 = 2`) list threshold about 0.4655.

---

## 6. What experts currently believe (part e)

Write `B = floor(eps* q)`. The picture below is for characteristic `> k` and smooth (or arbitrary) domains with `n << q`. In small characteristic the answer is different and worse (DKTZ26, AGG26, BKR), so `delta*` is a function of the characteristic and the domain, not only of `(rho, n, q, eps*)`.

1. **`B < q`, `B` up to about the unique-decoding count** [P, tight]. `eps_mca(C, e/n) = (e+1)/q`, so `e*_mca = B` and `delta*_mca = B/n`. (Upper bound AHIV17/BCHKS; lower bound one better than ABF Lemma 4.16; the repo has a kernel-checked form with explicit side conditions `k + B + 1 <= n`, `k + 3 max(B-1,0) <= n`.) The list threshold in this regime is governed by `B` versus small lists (`B = 1`: half the minimum distance).

2. **`B = Theta(n)`.** No published prediction. S-two Conjecture 2 would give "bad count about `l(theta) n`" with `l` the list size, which is constant below Johnson; the campaign's exact results (`2(e+1)` and `3(e+1)` bad scalars on explicit windows) are finer than anything in the literature. The belief one can extract is only that `delta*_mca` lies between the unique-decoding and Johnson radii and is determined by a piecewise-linear law `h(delta) (delta n + 1)` with a small integer multiplicity `h`. [H]

3. **`B >= C_rho n/eta^3`** [P, L]: `delta*_mca >= J - eta`; `delta*_list >= J - eta` already for `B >= 1/(2 eta sqrt rho)`.

4. **`B >= C_rho n^2/eta^4`** [P, L]: `delta* >= 1 - a_1(rho) - eta`, strictly beyond Johnson at every rate. So the sponsor's question "is `delta*` greater than the Johnson radius" has the proven answer **yes** for large-characteristic fields with `eps* q` larger than a constant times `n^2` (for example `q ~ 2^256`, `n <= 2^30`), and the kernel-checked answer **no** for the campaign's first benchmark prime.

5. **`B = n^{c}` with large `c`** [P]: `delta* >= 1 - rho - gamma` whenever `c >= C(gamma)`; the best explicit `C(gamma)` is `exp(1.5/gamma) + 2`. Conversely `delta* <= 1 - rho - (2 - o(1)) H(rho)/log2 B` on the dyadic grid of gaps `2/s`. So `1 - rho - delta*` is between about `2 H(rho)/(c log2 n)` and `1.5/ln c`.

6. **Conjectured law** [H]: the worst list and bad-scalar counts are `poly(n) 2^{Theta(H(rho)/eta)}` at gap `eta`, giving

   `delta*_list ~ 1 - rho - c_2 H(rho)/log2 B`,  `delta*_mca ~ 1 - rho - c_2 H(rho)/log2(B/n)`,

   with `c_2 >= 2` and no proven upper bound on `c_2`. Equivalently, the true threshold is believed to be within `O(1/log B)` of capacity ("capacity minus `Theta(1/log n)`" when `q = poly(n)`), not near Johnson. Nobody has proposed the exact constant, and the dyadic structure of smooth domains makes the lower-bound constructions available only at gaps `2/2^j`.

7. **Relation between the two challenges** [P]: MCA failure follows from large lists of the next dimension (CS25); list bounds imply MCA only with a square-root radius loss in general (GCXK25, slightly improved by Manzur) and no general converse or same-radius implication exists for linear codes (Manzur). For RS codes the hidden-derivative proofs give both at the same radius, with MCA costing one extra factor of `n`.

---

## 7. Consequences for the campaign

### 7.1 Red flags

1. The "universal rank theorem" should not be presented as determining the thresholds. A judge will read it as a finite-search restatement (Section 3.5). The upstream challenge propositions are trivially true (Section 2.5).
2. The two benchmark primes are campaign choices in the regime `eps* q ~ n`, where `delta*_mca` is below Johnson. The sponsor's motivating question and the entire 2026 literature are about `eps* q >> n`. Results pinned at these primes will be seen as exact constants in the `O(n)/q` regime, not as progress on "Johnson versus capacity".
3. Substantial overlap with published work must be acknowledged: Jo 2026/1432 (circuit count `C(n,k+1)`, endpoint exactness for `q > C(M,2)`, exact length-64 thresholds, all-radius examples, first post-Johnson budgets); Al Kindi 2026/2245 (the list upper brackets); DKT26 and the companion-challenge submissions (first-order hidden-derivative list and MCA bounds, already in upstream ArkLib); Kopparty-Sha (hint bounds); Jo 2026/891 (interleaving invariance).
4. The sponsor's literal "largest `delta*`" does not exist in the regime of interest; state the operational reading.
5. Characteristic matters. Statements quantified over "every finite field" with a smooth domain include small odd characteristic, where none of the beyond-Johnson theory applies and counterexamples of AGG26 type may exist.
6. Prize rules require peer-reviewed publication and human verification; the page is still "preliminary".

### 7.2 Minor errata found

- ABF26 Table 1, row `delta = 0`: value should be `1/|F|` (April build).
- ABF26 Thm 4.13 versus Section 6.3.2: `4t^2` versus `4r^3`.
- `docs/kb/papers/ABF26.md`: "no ePrint number" is stale.

---

## Appendix A. Computations performed for this survey

Scripts in `scripts/probes/` (`probe_survey_mca_bruteforce.py`, `probe_survey_alkindi_check.py`, `probe_survey_numbers.py`):

- `probe_survey_mca_bruteforce.py`: exhaustive worst-case bad-scalar counts for RS codes on subgroups, received pairs taken modulo the code. Output (counts at `e = 0, 1, ...`): `(q,n,k) = (5,4,1): 1,2,5,5,5`; `(5,4,2): 1,4,4,4,4`; `(13,4,1): 1,2,6,6,6`; `(13,4,2): 1,4,4,4,4`; `(17,4,1): 1,2,6,6,6`; `(17,4,2): 1,4,4,4,4`; `(7,6,3): 1,2,7,7,7,7,7`; `(7,6,4): 1,6,...`; `(17,8,6): 1,8,...`; `(13,6,4): 1,6,...`.
- `probe_survey_alkindi_check.py`: builds the Al Kindi family and verifies degrees, exact agreement `kappa + 2h - 1`, and distinctness for `(p,n,s,m) = (17,16,8,2), (17,16,8,4), (97,32,16,4), (97,32,8,2), (193,64,16,8), (257,256,16,4)`; codeword counts `5, 3, 189, 5, 315, 189` against bounds `4.38, 2.62, 187.7, 4.38, 312.8, 187.7`.
- `probe_survey_numbers.py`: the tables of Sections 3.6, 5.3, 5.4 and 5.8.

The two benchmark primes (from `Frontier/_PrizeShapePrimeP30.lean`, `_PrizeShapePrimeP30Second.lean`): `P1 = 2^30 (2^128 + 192) + 1` (159 bits, `floor(P1/2^128) = 2^30`) and `P2 = 2^30 (2^129 + 13) + 1` (160 bits, `floor(P2/2^128) = 2^31`).

## Appendix B. Primary external sources

- Arnon, Boneh, Fenzi: https://eprint.iacr.org/2026/680 (April 8 build via web.archive.org snapshot 20260430082519)
- Prize page: https://proximityprize.org/ ; companion repository: https://github.com/proximity-prize/proximity-prize
- BCIKS20: https://eprint.iacr.org/2020/654 ; WHIR: https://eprint.iacr.org/2024/1586
- BCHKS25: https://eprint.iacr.org/2025/2055 ; Crites-Stewart: https://eprint.iacr.org/2025/2046 ; Diamond-Gruen: https://eprint.iacr.org/2025/2010
- Goyal-Guruswami: https://eprint.iacr.org/2025/2054 ; S-two whitepaper: https://eprint.iacr.org/2026/532
- KKH26: https://eprint.iacr.org/2026/782 ; Kambire: https://arxiv.org/abs/2604.09724
- Jo: https://eprint.iacr.org/2026/891 , https://eprint.iacr.org/2026/1432 ; Chojecki: https://eprint.iacr.org/2026/1463 , https://eprint.iacr.org/2026/1479
- BCPZZ: https://eccc.weizmann.ac.il/report/2026/164/ ; Jeronimo: https://eccc.weizmann.ac.il/report/2026/169/ (arXiv 2609.05870)
- Dao-Kominers-Thaler: https://eprint.iacr.org/2026/2056 ; Dao-Kominers-Thaler-Zheng: https://eprint.iacr.org/2026/2424
- Harsha-Kumar-Saptharishi: https://arxiv.org/abs/2610.08610
- Al Kindi: https://eprint.iacr.org/2026/2245 ; Manzur: https://eprint.iacr.org/2026/2617
- Kopparty-Sha: https://arxiv.org/abs/2610.38022 ; Alrabiah-Goyal-Guruswami: https://arxiv.org/abs/2611.07607
- Chiesa-Weissenberg-Yogev-Zheng: https://arxiv.org/abs/2611.15128
- Goyal-Guruswami-Sun-Wootters: https://arxiv.org/abs/2607.08516 , https://arxiv.org/abs/2610.38862
- Li-Wan: https://arxiv.org/abs/0708.2456 ; Zhu-Wan: https://arxiv.org/abs/1101.0289 ; Di Benedetto et al.: https://arxiv.org/abs/2003.06165 ; Kowalski (BGK exposition): https://arxiv.org/abs/2401.04756
