STATUS: EXHAUSTED

# Lane 07: Stepanov's method and sum-product incidence bounds at depth five

Branch `claude/pp1216-l07-stepanov-sum-product`. Commits: `d2e9f4a3ae` (no-go and ledger),
`2a85fd3d31` (conditional consumer). Nothing here closes depth five, the CORE, or any prize
bracket.

## 1. What depth five needs

Under the canonical-slot decoder (G98), `depthFiber_5 ≤ T5 · C(110,5)² · 105! · n^105`, where
`T5` is the additive 5-energy of `μ_n` (equal to G103's `equalSumQuintMass`). The target
**is** a cardinality, the full ordered energy `T5`. The depth-five DC allowance `n^10/q` is
negligible. With the whole Wick budget given to depth five, which is generous:

    T5 ≤ ALLOWED = 2^235.822 = n^7.8607 = 2^25.82 · n^7      (n = 2^30, r = 110)

The deficits below are all measured against this generous allowance. The real residual is at
most 0.933 of Wick, so each deficit is a lower bound.

In characteristic zero, the cancellation-free depth-5 relations among 2-power roots of unity
are empty: there is an odd number of terms and the only minimal vanishing sums are antipodal
pairs. So every cancellation-free depth-five relation mod p is exceptional. The heuristic count
is about `n^10/p ≤ 2^142`, far below `ALLOWED`. The difficulty lies entirely in the proof.

G91's "unordered core / free orbit" route claims a large margin, but it rests on G93's
retracted orbit encoding and is not a valid accounting.

## 2. Per-paper table

| Paper | Transferable mechanism | Maps to | What was tried | Outcome |
|---|---|---|---|---|
| 2611.28533 (Cochrane–Cochrane–Spencer) | Stepanov run in reverse: Φ(X,X^t,(1−X)^t) ≡ 0, then Frobenius invariance | Over a prime field `F_p` with degrees below `p` this reduces to HBK/Cochrane–Pinner. Output is the sumset lower bound \|Γ+Γ\| ≥ t^{3/2}/8, i.e. pair information only | Ran the exponent through the pair chain `T5 ≤ (M+1)n^8`, `T5 ≤ n^6 E2`, and the full pair profile | Fails. Deficits 2^26.2 (M = 4n^{2/3}), 2^21.6 (HBK transport, G91 form). Every pair statistic is insufficient, see §3a. The "no exponent above 5/3" claim concerns `F_q` and is irrelevant here |
| 2611.24034 (Zhi, AA+A) | Lewko's arbitrary-field Szemerédi–Trotter theorem plus higher energies | For subgroups `AA+A = A+A`, so it only gives a sumset lower bound (129/85, weaker than known subgroup bounds). The incidence theorem is the transferable part | Built the bilinear ST chain, §3b | Conditional reduction (Lean). Fails at production with any proved E2 |
| 2611.26661 (Zhi, Möbius pointwise transfer) | Pointwise H(x) ≥ n·R_Y(x), so E2(Y) ≪ L² m^{4/3}/n^{2/3} with L = \|X∘f(Y)\| | For subgroups, `Γ + λΓ^{-1} = Γ + λΓ` and \|Γ+λΓ\| ≥ n^{3/2}/8 | Specialised to μ_n | Vacuous. The bound is ≥ n^{11/3}/64 = 2^104 against the trivial E2 ≤ n^3 = 2^90 (probe Part E). The mechanism turns *small* sumsets into small energy, and subgroups have large sumsets |
| 2609.05652 (Hu, value sets) | Arithmetic projections / Katz–Tao, and weighted point–line incidences (via Lewko) | No object maps to μ_n energies; the only transferable piece is the same weighted ST device | Absorbed into §3b | Nothing further |

## 3. Results

### (a) Unconditional no-go: no pair statistic suffices, even at square-root level

`ArkLib/Research/ProximityGap/Frontier/_S16L07NearSidonDepthFiveNoGo.lean`, theorem
`depth5_nearSidon_pair_profile_no_go` (commit `d2e9f4a3ae`; axioms
`[propext, Classical.choice, Quot.sound]`).

The witness is the G102 Erdős–Turán ⊕ interval hybrid at `(b, M) = (33554393, 32)`, with
`|S| ≤ 2^30`. It has:
- pair concentration at most 64;
- pair energy at most `64|S|²` over every window;
- every rich-shift tail satisfying `τ³·#{r ≥ τ} ≤ 64³|T|`.

Yet `J5(S) · C(110,5)² · 105! > 219‼ · (2^30)^5`. The probe puts the excess at `2^3.53`.

This strengthens G102, whose witness had E2 ≈ 2^82 and therefore violated the HBK energy
bound. The conclusion: even proving the *true* square-root-scale pair statistics of `μ_n` would
not close depth five through any pair-only envelope. A certificate must use multiplicative
structure above the pair level.

### (b) Conditional reduction: depth five ⇐ bilinear ST + pair energy below n^2.481

`ArkLib/Research/ProximityGap/Frontier/_S16L07BilinearSzTDepthFiveConsumer.lean` (commit
`2a85fd3d31`; all five audited declarations report `[propext, Classical.choice, Quot.sound]`,
with no `sorryAx`).

The named hypothesis is `BilinearSzT Γ C`. It says that for Γ-invariant weights α, β:
- either `|Γ|·‖α∗β‖₂⁴ ≤ C‖α‖₁²‖α‖₂²‖β‖₁²‖β‖₂²`,
- or the lower-order alternative holds.

This is the log-free weighted Szemerédi–Trotter consequence for lines of slope in Γ. It is
**not proved**. It would follow from Lewko's theorem (arXiv 2609.27023, unverified external
claim; I did not check its proof) only with dyadic log losses.

Proved:
- `T5_eq_equalSumQuintMass`: the identification with G103's depth-5 mass.
- `T3_sq_le_or`, `T5_sq_le_or`: on the main branch these give `T5⁴ ≤ C³ n²⁴ T2³`. The pair
  energy alone controls depth five, given the incidence hypothesis.
- `production_depth5_of_bilinearSzT` (conditional): from `BilinearSzT Γ C`, `C·T2 ≤ 2^74` and
  `sup r3 ≤ 2^53`, it concludes `equalSumQuintMass Γ · C(110,5)²·105! ≤ 219‼·(2^30)^5`.
  - `sup r3 ≤ 2^53` follows from the literature pair bound `4n^{2/3}`.
  - The in-tree G103F level `2^24` is just too weak to give it.
- `bilinear_chain_fails_at_hbk_scale`: for every `C ≥ 1` and every `T2 ≥ n^{5/2}`, the chain
  output exceeds the budget. This is a kernel-checked deficit.

Exact thresholds (probe Part D):
- **Exponent threshold.** `T2 ≤ n^2.481/C`. This lies between HBK's 5/2 (miss of `2^0.43` even
  with C = 1, and `2^2.24` with the explicit 16/3 constant) and Shkredov's 32/13 ≈ 2.4615. The
  32/13 window at n = 2^30 is only `2^0.44`, which is smaller than any realistic constant.
- **Lewko's constant.** With K = 3 and no logs, the requirement is `T2 ≤ 2^66.7 ≈ n^2.22`
  (Lean C = 8K³ = 216); the probe's convention K = 3^{3/2} gives `2^69.7 ≈ n^2.32`. Either way
  this is far below any proved bound. The truth is `≈ 3n² = 2^61.6`.

### (c) Exact route ledger

`scripts/probes/s16_l07_depth5_ledger.py` → `_out_s16_l07_depth5_ledger.txt`. All verdicts are
exact integer assertions. Deficits against `ALLOWED`:

| Route | Deficit |
|---|---|
| Pair-max chain, M = 2^24 (in-tree G103F) | 2^28.18 |
| Pair-max chain, M = 2^22 | 2^26.18 |
| HBK transport `n^6 E2` | 2^19.2 to 2^21.6 |
| Shkredov–Vyugin-type SzT iteration `n^{8.0625}`, constant 1 | 2^6.05 |
| Bilinear ST chain at HBK scale | 2^0.43 to 2^2.24 |
| Bilinear ST chain at 32/13 | margin 2^0.44 (before constants) |

## 4. Creative alternatives tried (no artifact)

- **Stepanov adapted to the 2-power tower μ_2 ⊂ … ⊂ μ_n.**
  - `X^{n/2^j}` is constant only on μ_{n/2^j}-cosets, so the auxiliary-polynomial savings are
    subadditive. Splitting into 2^j cosets worsens `(mn)^{2/3}`-type bounds by 2^{j/3}.
  - In `F_p` there is no Frobenius additivity for the tower to exploit, unlike the CCS
    mechanism in `F_q`.
  - Norm-down along the tower squares the ℓ1 length at each step, which reproduces the
    `10^{φ(n)}` norm wall.
  - No gain found.
- **Lattice / short vectors of 𝔭 ⊂ Z[ζ_n].** Every cancellation-free depth-5 relation is a
  nonzero element of 𝔭 with ℓ1 ≤ 10. Pigeonhole shows such elements exist for p < 2^278, so
  emptiness is impossible. Counting them is the Fourier moment again.
- **Sparse-polynomial root bounds** (10-nomials on μ_n): these give sup bounds, but `T5` needs
  averages. Dead.
- **Rudnev point–plane (unconditional).** It cannot be balanced to give the `|Γ|^{-1/2}`
  bilinear gain here: `|P| = n|R|² > |Π|`.

## 5. Follow-up on lead 1 (bilinear ST + pair energy), 2026-12-17

**Lewko (2609.27023), what I verified.**
- I read and checked the core of the proof:
  - Lemma 2: the multiplicity bound Σ(μ−1)_+ ≤ d(d−1) on parallel lines, for squarefree F with
    d < p. I checked coprimality of G and G_X, the Lagrange independence argument, and the
    dimension identity, which gives d0·d1.
  - The slope-variable construction, including the bound deg c_{q,j} ≤ e + j.
  - The passage to k(z).
  - The count of identically-zero restrictions.
- This gives, for every 1 ≤ d < p, `I ≤ m(e+1) + d(d−1) + n` with `e ≤ 2n/(d+2)`. Hence
  `I ≤ 3(mn)^{2/3} + m + n` when mn ≤ p³. At prize shape every configuration we use has
  mn ≤ n^11 ≤ p³, so the characteristic term vanishes.
- I did not check Appendix A (degree optimisation, constant 3) line by line.

**What it gives for Γ-invariant weights.**
- The theorem is unweighted. A dyadic decomposition of point weights α(c)β(y) and line weights
  (α∗β)(x) gives the main term `12·(a·b)^{1/3}·‖w_P‖_{3/2}‖w_L‖_{3/2}`, where a and b are the
  numbers of weight levels.
- So `BilinearSzT Γ C` holds only in a **logged** form, with C ≈ 1728·a·b. At production,
  for (r2, r3), a ≈ 84 and b ≈ 114, giving C ≈ 2^24.
- The log-free form (C = K³ = 27) does **not** follow from anything proved.

**Restating the consumer for the version that is available.** The ceiling file below records
the outcome.

`_S16L07BilinearConstantCeiling.lean` (commit `319378cc9d`; axioms
`[propext, Classical.choice, Quot.sound]`):
- `T2_ge_card_sq`: T2 ≥ |Γ|² for every finite Γ.
- `bilinear_chain_constant_ceiling`: for every Γ with |Γ| = 2^30 and every C ≥ 2^15, the
  chain's main-branch output exceeds the depth-5 budget. The exact ceiling is C < 2^14.43;
  with the true T2 ≈ 3n², it is C < 2^12.84.
- `lewko_constant_energy_threshold`: with C ≥ 27 (Lewko's constant, log-free), every
  T2 ≥ 2^70 fails. The requirement is T2 < 2^69.67 = n^2.32.
- The logged Lewko transfer (C ≈ 2^24) is therefore above the absolute ceiling by 2^9.55,
  whatever the energy input. **The route is dead at n = 2^30 with every available incidence
  input.**

**Pair-energy side.**
- Probe `s16_l07_e2_sweep.py`, n = 2^6..2^12, sweeping p up to 2^62:
  - E2(μ_n) = 3n² − 3n exactly (the characteristic-0 value) once p ≳ n³–n⁴.
  - Max r(c≠0) = 2 there. At p ≈ n², E2/n² ≈ 4.
  - The constant to aim for is 3. The 2-power tower adds no exceptional structure: the excess
    vanishes exactly as for a random p.
- Shkredov 1212.6414:
  - The 32/13 bound is for convex sets / small multiplicative doubling and carries
    log^{71/65}.
  - For subgroups the paper only remarks that the analogous choice gives exponent 22/9.
  - At n = 2^30 the windows are C < 2^0.58 (32/13) and C < 2^1.10 (22/9), with no log
    factors at all. log^{71/65} n alone costs 2^4.8.
  - No explicit-constant version can fit.

**Direct attack on BilinearSzT for (r2, r3) without Lewko: nothing found.**
- Stepanov / Shkredov–Vyugin for unions of cosets handles |Γ ∩ (C+x)|, where one factor is Γ
  itself. It does not handle |B ∩ (C+x)| for two level sets, which is what the T5 step needs.
- The special weights do not collapse the level count. r2 takes few values only if
  max r(c≠0) = 2 is proved, which is itself the statement "no exceptional 4-term relations",
  a T2 statement. r3 and r5 have many levels regardless.
- −1 ∈ Γ and the tower only symmetrise the problem; neither reduces a or b.

**Single improvement that would flip the route.** A **log-free weighted** incidence inequality
for Γ-slope lines with constant C ≤ 2^12.8 (K ≤ 19), together with E2(μ_{2^30}) ≤ 2^74.43/C
(for example E2 ≤ 2^69.7 at K = 3). Equivalently, at K = 3 the energy exponent must drop from
the known 22/9 to 2.32. Either half alone is insufficient.

## 6. Open leads, ranked

1. **Bilinear ST route.** It needs a log-free weighted incidence theorem with C ≤ 2^12.8 and
   E2 ≤ 2^74.43/C. Both are beyond the state of the art (§5). This is now a low-probability
   lead, kept only because its exponent clears depth five.
2. **G103's centered triple concentration `≤ 2^24`.** Unchanged; pair-Stepanov reaches only
   n^{5/3}.
3. Everything pair-level is closed by §3a.
