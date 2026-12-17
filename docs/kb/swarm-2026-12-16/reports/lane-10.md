STATUS: EXHAUSTED

# Lane 10: monodromy, homological vanishing, maximal estimates (swarm 2026-12-16)

Target (C): square-root-scale cancellation for `μ_n ⊂ 𝔽_p^×`, `n = 2^30`, `p ≈ 2^158…2^256`.
Verdict: none of the six lane papers avoids the conductor loss, and none gives a pointwise bound
at the needed scale. The lane adds a **proved function-field result**: the function-field
analogue of the wall is false. That result is about the analogue, not the production statement.
It also adds exact bookkeeping and probes. Production (C) stays **OPEN**.

Artifacts (branch `claude/pp1216-l10-monodromy-sqrt-cancellation`):
- `ArkLib/Research/ProximityGap/Frontier/_S16L10FunctionFieldSubfieldWall.lean`. Axiom-clean,
  no `sorry`. Every theorem depends only on `[propext, Classical.choice, Quot.sound]`.
- `scripts/probes/s16_l10_family_vs_pointwise.py` and `_out_s16_l10_family_vs_pointwise.txt`.

## 0. Prize numbers (log2)

| quantity | p = 2^158 | p = 2^256 |
|---|---|---|
| trivial `n` | 30 | 30 |
| target `√(n ln p)` | 18.4 | 18.7 |
| Weil/Deligne size `√p` | 79 | 128 |
| Kummer degree `m = (p−1)/n` | 128 | 226 |
| loss of any complete-sum bound against the target | 60.6 | 109.3 |

## 1. Conductor bookkeeping (exact)

- **Kummer realization.** `η_b = (1/m) ∑_{y∈𝔽_p^×} ψ(b y^m)`. Weil gives
  `|∑_y ψ(b y^m)| ≤ (m−1)√p`, so `|η_b| ≤ ((m−1)√p+1)/m < √p`. The rank and conductor are
  about `m`. The `1/m` normalisation cancels the rank, but the result is still `√p ≫ n`:
  vacuous because `β > 2`.
- **b-line realization.** `⊕_{x∈μ_n} L_{ψ(xb)}` has rank `n`, `Swan_∞ = n` and conductor
  `2n+1`. Deligne at one `b` gives `≤ n`, the trivial bound. By Parseval every realization has
  rank at least `n` (in-repo: `_P3ParamFamilyConductorRankFloor`, `_C2WeilDeligneParamFamilyNoGo`).
- **Dichotomy.** A pointwise complete-sum realization costs `√p`. A family realization over `b`
  (or over `(a,b)`, moduli, or base points) needs moments at depth `r ≳ ln(#family)` with Wick
  constants. That is the DC-energy wall.

## 2. Per-paper table

| paper | idea | in-repo object | what I did | outcome |
|---|---|---|---|---|
| 2612.16798 (Ebadi) | dipole energy | `|η_b|² = n + ∑_{ζ≠1} η_{b(ζ−1)}` (`EtaPointwiseAutocorr`, `_PhaseCorrelationOrbitCollapse`) | Computed the dipole of the phase in both coordinates | **No gain.** On a multiplicative group the dipole of a linear phase is linear, so it returns the same family. In Kummer coordinates `y^m − (y−ν)^m` has degree `m−1`, so the conductor goes from `m` to `m−1`, a gain of `1+O(n/p)`. |
| same | SL_4 / Goursat–Kolchin–Ribet independence | `_A5TwistedMonodromyAbelianVerdict` | Checked the hypothesis | **Inapplicable.** It needs a base trace function with non-abelian monodromy. The η family is a torus: every `b`-correlation is `p` times a lattice count. |
| same | direct fixed-depth moments, joint `(a,b)` | DC energy | Lean `fixedDepth_moment_compatible_trivial`; probe [2] | **No-go.** If the family size `F ≥ n^r`, a diagonal-size depth-`r` moment is compatible with `max = n`. At prize shape `F = p−1 ≥ n^5`. Even assuming Wick, the first nontrivial depth is `r = 6` (p = 2^158) or `r = 10` (p = 2^256). The best certificate is at `r ~ ln p` (probe: `cert_r/M0 → 1.02–1.03` only at `r ≈ 60`), which is the wall. The known `E_2 ≤ n^{32/13}` gives a certificate of `2^{58}`, above the trivial `2^{30}`. |
| same | fixed-`b` L^4 over an additive twist (Claim E(v)) | new: `S_{a,b} = ∑_k e_n(ak) ψ(b g^k)` | Exact identity `(1/n)∑_a|S_{a,b}|^4 = ∑_{c∈μ_n} |T_c(b)|²`, where `T_c(b) = ∑_{x∈μ_n} ψ(b(x + c/x))` (proof: expand and set `c = g^{k1+k2}`); probe [5] confirms it to 1e-13 | **Reduces to the wall.** The twist average turns the problem into a sum of restricted Kloosterman sums over `μ_n`. In Kummer form these are Laurent polynomials of degree `2m`, so Weil gives `2√p`. Probe: `max|T_c|/√(n ln p) ≈ 1.0–1.3`. |
| same | Kowalski–Michel–Sawin bilinear breaks | `μ_n = μ_{n1}·T` | Exponent check | Needs `MN ≥ p^{3/4+δ}`. Here `MN = n = p^{0.117…0.19}`, a gap of at least 0.56 in the exponent. Ebadi's pointwise results are themselves conditional on (PV-p). |
| 2606.26440 (Ma) | braid homology vanishing ⇒ cancellation over `𝔽_q[t]` | `_D0HomologicalVanishingTransferGate` (2026-06) | Regime analysis plus a **new Lean function-field theorem** (§3) | **Mismatch on three counts.** (i) Character order `o` divides `q−1`, so the subgroups have index `o`: dense, not thin. (ii) The sums average over prime moduli `π` (horizontal), not a worst case over `b`. (iii) With `q` fixed, `μ_{2^k}` lives in a field with `β = log Q/log N ≥ N log q/((q²−1) log N) → ∞`. At `N = 2^30`, `q = 3` gives `β ≈ 1.4·10^7`, and every prime `q < 2·10^4` with `e ≥ 2` gives `β ≥ 5.7·10^4`. In that regime the analogue is **false** (§3). |
| 2609.33829, 2611.26738 (Chatzakos–Dimakis, Voskou) | L²(base point) maximal estimate (Sobolev in R plus Weyl law) ⇒ almost-every base point | `_AvERG_ErgodicMaximalReducesToWall`, G90 | Finite analogue with base point = `b` and radius = prefix `k`; probe [3] | **A.e. only.** `E_b R(b)²/n ≈ 1.35–1.44` (Rademacher–Menshov scale). To go from almost every `b` to every `b` in a family of size `p−1`, Chebyshev at `L^{2r}` with `r ~ ln p` is needed, which is the moment certificate and the wall. Borel–Cantelli has no finite analogue. The signed maximal operator is not covered by G90, but its `L^{2r}_b` bound contains `η_b` (at `k = n`). Probe: `max_b R/M0 ∈ [1.00, 1.05]`, and the worst `b` is where the excess mass sits (`l=3` exceedances for R: 22 vs 0 for η at n=32, β=3). |
| 2504.00363 (Kingsbury-Neuschotz / HIKR) | Salem operator over rotating hyperplanes | the target itself | Translation | "C-Salem" for `μ_n ⊂ 𝔽_p` means exactly `max|η_b| ≤ C√n`. HIKR uses the full dilation group `𝔽_q^×` (complete sums). Restricting the dilations to `μ_n` gives back `η`. The ring obstruction (zero divisors) has a finite-field shadow: subfields. That shadow is proved in Lean (§3). |
| 2612.24799 (Basak–Chandee) | GRH correlation surfaces of low-lying zeros | — | Read the abstract and intro | No transferable mechanism: it is a family average over Dirichlet characters and conditional on GRH. |

## 3. Proved: the function-field analogue of the wall is false (unconditional, Lean)

All in `_S16L10FunctionFieldSubfieldWall.lean`:

- `sum_trace_eq_sum_base`: for `G ⊆ K ⊆ L`, the period of `G` with `ψ∘Tr_{L/K}` at `b` equals
  the `K`-period at `Tr b`. So the wall for `μ_N ⊂ 𝔽_q[t]/P` lives in `𝔽_q(μ_N)`.
- `exists_subfield_period_eq_card` and `salem_constant_ge_of_subfield`: if `[L:K] ≥ 2`, some
  `b ≠ 0` gives `η_b(K^×) = |K|−1`, so any Salem constant satisfies `C ≥ √|K^×|`.
- `kerTr_sum_eta_re_ge` and `exists_ne_zero_period_re_ge`: for any finite `G ⊆ L`,
  `Re ∑_{b∈ker Tr} η_b(G) ≥ |ker Tr|·|G∩K|`. Hence some `b ≠ 0` has
  `Re η_b ≥ (|S||G∩K| − |G|)/(|S|−1)`. For `μ_{2^k}` with `q` odd and `e = ord ≥ 4`, the
  subgroup `μ_{N/2}` sits in `𝔽_{q^{e/2}}`, so `max|η| ≳ N/2`.
  Probe [7]:
  - `q=3, N=64, Q=3^16 (β=4.23)`: `max|η| = 55 ≥ 32`, ratio 1.64.
  - `q=31, N=128`: `77 ≥ 64`.
  - Instances with `e = 2` (no `μ_{N/2}` in a subfield) look normal: ratio 0.72–0.75.
  - Prime field at the same shape (`n=64, β=4`): ratio 1.18.
- `two_pow_le_of_dvd_pow_sub_one`: if `q` is odd, `1<q` and `2^k ∣ q^e − 1`, then
  `2^k ≤ (q²−1)e`. So fixed-`q` function fields are super-thin.
- `fixedDepth_moment_compatible_trivial`: the fixed-depth moment no-go from §2.

Scope: this refutes the **analogue**. `𝔽_p` has no proper subfields, so the production
statement is untouched. Any proof of (C) must use primality. Function-field or homological
transfer that does not see subfields is ruled out as a uniform route.

## 4. Creative alternatives tried (arithmetic geometry)

- **Gauss-angle moments over the thin dual.** For characters `χ` trivial on `μ_n` (there are
  `m` of them), let `g(χ) = G(χ)/√p`. Then
  `(1/m)∑_χ g(χ)^k χ̄(b) = p^{−k/2} ∑_{c∈μ_n} Kl_k(bc)` (exact: expand `G(χ)^k` and apply
  orthogonality). The trace function improves (`Kl_k` has conductor `k+2` and SL/Sp monodromy),
  but the sum is still over the thin subgroup. It is the same wall at a fixed point; `k = 1`
  gives back `η`.
- **Large-`q` function field with `e = 2`.** Take `μ_N ⊂ U_{q+1}`. Then `η_b` is a restricted
  Kloosterman sum over a thin subgroup of the torus: the same wall.
- **Subgroup-indicator sheaves.** Any non-punctual sheaf whose trace is `1_{μ_n}` gives a
  complete-sum bound of order at least `√p`. This is a remark (§1); I did not prove a conductor
  lower bound.

## 5. Ranked open leads (honest estimates)

1. (~3%) Use primality explicitly: a statement that separates `𝔽_p` from `𝔽_{q^e}`. §3 shows
   it is necessary. Look for sum-product inputs that fail exactly on subfields (BGK-type) at
   depth `ln p`. This is the known wall.
2. (~2%) Signed prefix-maximal `L^{2r}_b` at `r ~ ln p` via the `(a,b)`-joint energy. The joint
   count has two equations, but the random-model check shows the off-diagonal term dominates
   for `r ≥ 6`. Unlikely.
3. (<1%) Ma-style vanishing lines for large `q` with bounded `e`. There is no homological
   stability statement in that regime.

## Publishing note

`git push` from the box returns 403. Publishing goes through `bxpush 10`.
