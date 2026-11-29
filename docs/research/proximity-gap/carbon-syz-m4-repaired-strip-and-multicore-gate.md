# Repaired Proper-Union Strip Interface, Multi-Core / Peeled G87 Gates, and `q`-Fiber Dual Barrier

## Status and Honesty Classification

- **Classification (`DOSSIER.md` §6):** **Unconditional component + route gate / structural barrier**
- **Lean module:** [`CarbonSYZM4RepairedStripAndMultiCoreGate.lean`](../../../ArkLib/Research/ProximityGap/Frontier/CarbonSYZM4RepairedStripAndMultiCoreGate.lean)
- **Verification probe:** [`probe_carbon_syz_m4_multicore.py`](../../../scripts/probes/probe_carbon_syz_m4_multicore.py)
- **Scope and honesty boundary:**
  1. Eliminates the `Ucard = n` vacuity of [`_SYZ40FinalAssembly.lean`](../../../ArkLib/Research/ProximityGap/Frontier/_SYZ40FinalAssembly.lean), [`_SYZ41SyzdimBridge.lean`](../../../ArkLib/Research/ProximityGap/Frontier/_SYZ41SyzdimBridge.lean), and [`_SYZ42Realizability.lean`](../../../ArkLib/Research/ProximityGap/Frontier/_SYZ42Realizability.lean) by proving unconditional non-vacuity of `RepairedRealizabilityHypothesis` on `Ucard ∈ [k, n - 1]` and proving stack-anchored `|U| ≤ n - 1` (`U ≠ univ`) directly from `hrank` (`stack_proper_union_of_hrank`).
  2. Extends cocycle dimension control from 3-core partitions to arbitrary `(D + 1)`-core partial/full tree covers (`D ≥ 0`, including `≥ 4` cores) AND proves a universal non-pair-degenerate G87 peeled `mcaEvent` bad-scalar cap (`r ≤ 4` on `(20, 10, 14)` and `r ≤ 5` at the `n = 2^30` strip predecessor).
  3. Proves the universal `q`-fiber (`N = 2 r s`, `k = r s`) 4-head dual-price theorem (`Θ = 3 · core + 2 · label - 4 · root`) over **every** finite field, establishing integer-exact optimality of `313,174,699` ([`FirstPrimeSepticCores.lean`](../../../ArkLib/Research/ProximityGap/Frontier/FirstPrimeSepticCores.lean)) on `4 C_4 + 3 T ≤ 36`, unconditional impossibility of beating `313,174,699` for all `q ∈ {2, 4, 8}`, and a strictly growing homogeneous linear overdetermination (`3 C_4 + 2 T ≥ 3(d + 1) + 4` at `q = 32`) for `q ≥ 32`. The exact `P₁` rate-`1/2` MCA threshold inside `[268,435,457, 313,174,699]` remains open for general `4 ≤ j ≤ 76` collinear heads ([`FirstPrimeHalfBlowupClimb.lean`](../../../ArkLib/Research/ProximityGap/Frontier/FirstPrimeHalfBlowupClimb.lean)).

- **Merge review scope (2026-11-28):**
  - Section 1 concerns the hypothesis interface of the SYZ strip route, which the campaign record treats as closed: the literal F1 hypothesis is refuted ([`_SW1_F1_UniformSylvesterRefuted.lean`](../../../ArkLib/Research/ProximityGap/Frontier/_SW1_F1_UniformSylvesterRefuted.lean)), the master hypotheses are vacuous ([`_SW1_F3_MasterHypothesisVacuous.lean`](../../../ArkLib/Research/ProximityGap/Frontier/_SW1_F3_MasterHypothesisVacuous.lean)), and the septic-core witness of [`FirstPrimeSepticCores.lean`](../../../ArkLib/Research/ProximityGap/Frontier/FirstPrimeSepticCores.lean) exceeds the budget on the first prime. `repairedRealizabilityHypothesis_of_dim_eq` inhabits the repaired interface with coordinate functionals of an arbitrary basis; it says nothing about MCA. `stack_proper_union_of_hrank` assumes `hrank` for an arbitrary annihilating family `φ` and is then a dimension count; for the bridge family attached to an MCA witness configuration inside `U`, [`_SW1_F3_UnionRankExact.lean`](../../../ArkLib/Research/ProximityGap/Frontier/_SW1_F3_UnionRankExact.lean) proves `hrank` false (`hrank_false_of_mcaEvent_witness`), so in the intended application its hypothesis is never met. `bad_card_le_pred_of_coord_pinning` is an elementary counting bound.
  - Section 2 contains genuine statements about `mcaBadCount` and `mcaEvent` on Reed–Solomon codes, under explicit structural hypotheses (pair degeneracy over a tree of cores; a peeled support family). The concrete caps `r ≤ 4` and `r ≤ 5` (`strip_and_middleSlot_peeled_caps`) are natural-number arithmetic applied to the general cap.
  - Section 3 bounds one construction family: four-head quotient `CoreAllocation`s pulled back through a uniform `q`-fiber map. The "optimality of 313,174,699" holds only inside that family and only under the hypothesis `4 C_4 + 3 T ≤ 36`, which `septic_sixteen_fiber_sharp` assumes; the Plücker-minor census over $\mu_{16}$ that supports it is Python only. `qFiber_beat_septic_barrier` (including the `q = 32` count, its third conjunct; there is no separate theorem `q32_beat_septic_overdetermined`) is natural-number arithmetic. No interval in the benchmark table changes; the first-prime half-rate MCA upper end 313,174,699 was already in [`full-prize-review.md`](full-prize-review.md).

---

## 1. Non-Vacuous Proper-Union `RepairedRealizabilityHypothesis` (`Ucard ∈ [k, n - 1]`)

In [`_SYZ42Realizability.lean`](../../../ArkLib/Research/ProximityGap/Frontier/_SYZ42Realizability.lean), `StripMasterHypothesis''` quantifies `RealizabilityCore n k Ucard` over `k ≤ Ucard ≤ n`. At `Ucard = n`, `union_card_lt_length` forces `2(n - k) + 1 ≤ 2(n - k)`, making `StripMasterHypothesis`, `'`, and `''` vacuously `False`.

1. **Unconditional proper-interval non-vacuity (`repairedRealizabilityHypothesis_of_dim_eq`):**
   Defining `RepairedRealizabilityHypothesis K V n k` on `k ≤ Ucard ≤ n - 1`, whenever `k < n` and $\dim_K V = 2(n - k)$ we have $2(\mathrm{Ucard} - k) \le 2(n - k) - 2$, so the first $2(\mathrm{Ucard} - k)$ dual basis coordinates annihilate the last basis vector of $V$ and span a ceiling of exact dimension $2(\mathrm{Ucard} - k)$.
2. **Concrete stack-anchored proper union (`stack_proper_union_of_hrank`) & coordinate-pinning budget (`bad_card_le_pred_of_coord_pinning`):**
   For any non-codeword stack $(u_0, u_1)$ on $C \le F^\iota$ ($|\iota| = n$, $\dim_F C = k \le n$) and support union $U \subseteq \iota$ whose annihilating functionals satisfy `hrank` ($\dim_F \mathrm{span}(\mathrm{range}\;\varphi) = 2(|U| - k)$), `realizabilityCore_of_overBudget_stack` constructs a concrete `RealizabilityCore` on `SyndromePair C` and proves $|U| \le n - 1$ ($U \ne \mathrm{univ}$ for $n \ge 1$) *without* assuming $|U| < n$ beforehand. Whenever a bad-scalar set $B$ is coordinate-pinned outside a nonempty core $U_{\mathrm{core}}$ ($d_0(x) + \gamma d_1(x) = 0$, $d_1(x) \ne 0$), $|B| \le n - |U_{\mathrm{core}}| \le n - 1$.

---

## 2. General `(D + 1)`-Core Tree Cocycle Gate and Non-Pair-Degenerate Peeled Cap

### 2.1 `(D + 1)`-Core Partial/Full Tree Covers (`D ≥ 0`, including `≥ 4` Cores)

Let $\Omega \subseteq F$ be equipped with $D + 1$ cores $C_0, \dots, C_D \subseteq \Omega$ ($|C_i| \ge k$) and any tree parent map $\mathrm{par} : \mathrm{Fin}\;D \to \mathrm{Fin}\;(D + 1)$ with $\mathrm{par}(j) \le j$. On `MultiCoreGluedSubmodule Ω cores k`, each local degree-$< k$ fit $p_i(w)$ is uniquely and $F$-linearly determined, and each edge difference $p_{j+1}(w) - p_{\mathrm{par}(j)}(w)$ is divisible by $V_{C_{j+1} \cap C_{\mathrm{par}(j)}}$ with quotient $q_j(w)$ of degree $< k - |C_{j+1} \cap C_{\mathrm{par}(j)}|$. Mapping $w$ to the edge-quotient coefficients together with its residual discrepancies on $\Omega \setminus \bigcup_i C_i$ yields (`finrank_multiCoreGlued_quotient_le`):

$$\dim_F \big(\mathrm{MultiCoreGluedSubmodule}(\Omega, C, k) / \mathrm{RS}[\Omega, k]\big) \le \sum_{j=0}^{D-1} \big(k - |C_{j+1} \cap C_{\mathrm{par}(j)}|\big) + \Big|\Omega \setminus \bigcup_{i=0}^D C_i\Big|.$$

Consequently (`multiCore_multiScalar_requires_slack_two`), any $(D + 1)$-core pair-degenerate stack achieving $\mathrm{mcaBadCount} \ge 2$ must have total tree-overlap deficit plus uncovered off-core sites at least $2$. This explains structurally why [`FirstPrimeSepticCores.lean`](../../../ArkLib/Research/ProximityGap/Frontier/FirstPrimeSepticCores.lean) requires both sub-$k$ core overlaps ($k - |C_i \cap C_j| = 2$) and its $22{,}369{,}621$ uncovered `special` sites outside $\bigcup_{i=0}^3 C_i$.

### 2.2 Universal Non-Pair-Degenerate G87 Peeled `mcaEvent` Cap

Without *any* pair-degeneracy or core-count assumption on $(u_0, u_1)$, if $r \ge 1$ distinct scalars $\gamma_0, \dots, \gamma_{r-1} \in F$ admit folded RS witnesses on $S_0, \dots, S_{r-1}$ (`|S_i| ≥ k`) with at least one firing `mcaEvent` (forcing $u_1 \notin \mathrm{RS}[\alpha, k]$ and hence $\mathrm{syndromePair} \ne 0$) and `PeeledSupportFamily k S`, then (`nonPairDegenerate_peeled_mcaEvent_cap`):

$$\sum_{i=0}^{r-1} (|S_i| - k) + 1 \le 2(n - k).$$

- At $(n, k, t_w) = (20, 10, 14)$ (`SYZ70–SYZ72` parameters): $4 r + 1 \le 20 \implies r \le 4 < 19$.
- At $(n, k, t_w) = (2^{30}, 2^{29}, 715{,}827{,}884)$ (strip predecessor): $178{,}956{,}972 \cdot r + 1 \le 2^{30} \implies r \le 5$, so **every** 6-subset of bad scalars on an $r \ge 6$ stack must satisfy $|\mathrm{multThreeLocus}(S)| \ge 2^{29} + 1$.

---

## 3. Universal `q`-Fiber (`N = 2 r s`, `k = r s`) 4-Head Dual-Price Theorem & `313,174,699` Barrier

Consider any [`FourHeadWitness.CoreAllocation`](../../../ArkLib/Research/ProximityGap/Frontier/FourHeadWitness.lean) on $I$ ($|I| = 2 r s$, $k = r s$) partitioned into $q = 2 r$ uniform fibers of size $s$, with common locator root set `roots` ($|\mathrm{roots}| = R$, disjoint from `ordinary` and `special`) and head evaluations $W_h(x) = H(x) f_h(\pi(x))$ ($H(x) \ne 0$ off `roots`).

At each coordinate $x \in I$, evaluate the dual-price potential
$$\Theta(x) := 3 c(x) + 2 \ell(x) - 4 \rho(x).$$

| Fiber partition type on $\mathrm{Fin}\;4$ | Root ($c \le 4, \ell = 0, \rho = 1$) | Ordinary / idle ($c \le m_{\max}, \ell \le 1$) | Special ($c = 0, \ell = v$) | Fiber ceiling |
|---|---:|---:|---:|---:|
| $C_4$ ($4$, $v = 1$; $c = 4 \Rightarrow \ell = 0$) | $8$ | $12$ | $2$ | **$12 = 8 + 4$** |
| $T$ ($3 + 1$, $v = 2$) | $8$ | $11$ | $4$ | **$11 = 8 + 3$** |
| $B$ ($2 + 2$, $v = 2$) | $8$ | $8$ | $4$ | **$8$** |
| $P$ ($2 + 1 + 1$, $v = 3$) | $8$ | $8$ | $6$ | **$8$** |
| $D$ ($1 + 1 + 1 + 1$, $v = 4$) | $8$ | $5$ | $8$ | **$8$** |

Because $B$, $P$, and $D$ all share the exact uniform ceiling $8$, summing $\Theta(x)$ over all $2 r s$ sites yields (`qFiber_dual_price_bound`):

$$3 \sum_{h=0}^3 |\mathrm{core}_h| + 2 \cdot \mathrm{count} \le 4 R + s \big(16 r + 4 C_4 + 3 T\big).$$

For pairwise-distinct quotient polynomials $f_0, f_1, f_2, f_3$ of degree $\le d$ (`quotient_coincidence_degree_bounds`):
- Pairwise root counting gives $6 C_4 + 3 T \le 6 d$.
- Partitioning $T = T_0 \sqcup T_1 \sqcup T_2 \sqcup T_3$ by outlier head gives $C_4 + |T_i| + |T_j| \le d$ for all $6$ pairs; whenever $d$ is **odd**, parity forces $4 C_4 + 3 T \le 6 d - 2$ unconditionally (and $T \le 2 d - 1$ if $C_4 = 0$).

### Consequences (`septic_sixteen_fiber_sharp`, `qFiber_beat_septic_barrier`)

1. **Integer-exact optimality of `313,174,699` at `q = 16, d = 7, 4 C_4 + 3 T ≤ 36`:**
   With $r = 8, s = 2^{26}, R \le 2^{26} - 2, \mathrm{count} \ge 2^{30} + 1$, the dual bound gives $3 E \le 136 \cdot 2^{26} - 10 = 9{,}126{,}805{,}494$, so $\sum_{h=0}^3 |\mathrm{core}_h| \le 3{,}042{,}268{,}498$ — matching [`FirstPrimeSepticCores.lean`](../../../ArkLib/Research/ProximityGap/Frontier/FirstPrimeSepticCores.lean) (`760567124 + 760567125 + 760567124 + 760567125 = 3,042,268,498`) to the exact integer and forcing $\min_h |\mathrm{core}_h| \le 760{,}567{,}124$ and $\delta \ge 313{,}174{,}699 / 2^{30}$. Moreover, exhaustive Plücker-minor verification over $\mu_{16} \subset (\mathbb{Z}/P_1\mathbb{Z})^\times$ confirms zero solutions with $C_4 \ge 1$ ($T = 12$) or $C_4 = 0, T = 13$.
2. **Unconditional exclusion of `q ∈ {2, 4, 8}` over ALL finite fields:**
   Lowering the error count to $\le 313{,}174{,}698$ ($\min_h |\mathrm{core}_h| \ge 760{,}567{,}125$) at $2 r s = 2^{30}$, $d \le r - 1$, $R \le (r - d) s - 2$ requires $4 C_4 + 3 T \ge r + 4 d + 1$, hence $2 d \ge r + 1$ (and $2 d \ge r + 3$ when $d$ is odd), ruling out $q \in \{2, 4, 8\}$ over *every* field.
3. **Strict linear overdetermination at `q = 32` (`r = 16, s = 2^{25}`) and higher:**
   Because halving $s$ halves the locator root supply $R \le (r - d) s - 2$, beating `313,174,699` at $q = 32$ requires $9 \le d \le 15$ and forces the homogeneous linear coincidence count $3 C_4 + 2 T$ on $(F[Y]_{\le d})^3$ (modulo $f_0 = 0$, ambient dimension $3(d + 1)$) to satisfy $3 C_4 + 2 T \ge 3(d + 1) + 4$ across every $0 \le d \le 15$ ($52$ equations on $48$ unknowns at $d = 15$, $48$ on $45$ at $d = 14$, growing linearly in $r$).

---

## Verification

```bash
LEAN_ABORT_ON_PANIC=1 ./scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CarbonSYZM4RepairedStripAndMultiCoreGate.lean
python3 -O scripts/probes/probe_carbon_syz_m4_multicore.py
```
