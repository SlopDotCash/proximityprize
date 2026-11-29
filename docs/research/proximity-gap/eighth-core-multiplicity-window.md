# Core-Conditioned Multiplicity, Fixed-Jet Veronese, and Shared-Factor Windows at Eighth Rate

This note documents the eighth-rate (`n = 2^{30}`, `k = 2^{27}`, `d = k - 1 = 134,217,727`, `B_2 = 2^{31}`, `p_2 = 2^{30}(2^{129} + 13) + 1`) synthesis of four techniques:

1. **Core-conditioned variable-order mixed-Hasse surfaces** (`h = \min(j, 4)` rich heads chosen first, local jet order `r_x = r - u o_x` at each site `x` of core multiplicity `o_x`).
2. **Global received-line multiplicity excess and greedy off-`T` blow-up height** (`\Delta(G) = b_G(n - d) + W_G - \sum_x i_x(G) \ge 0`, greedy largest-capacity-first filling on the `e` sites outside `T`).
3. **Unconditional simultaneous 2D Hermite-Hasse jet interpolation** (`P = p \binom{q + 1}{2}` independent fixed jet rows for *any* `p` distinct points in `F^2` with `p q \le s + 1`, arbitrary characteristic, no general-position assumption).
4. **Shared-factor-degree residual resultant maximization** with per-`c` dual-`(\alpha, \beta)` pricing at the `j = 4` bottleneck.

Formalization: [`EighthCoreMultiplicityWindow.lean`](../../../ArkLib/Research/ProximityGap/Frontier/EighthCoreMultiplicityWindow.lean) · Independent verifier: [`probe_eighth_core_multiplicity_window.py`](../../../scripts/probes/probe_eighth_core_multiplicity_window.py)

## Verification status

No theorem in `EighthCoreMultiplicityWindow.lean` mentions `epsMCA`, `mcaDeltaStar`, `mcaEvent` or `ReedSolomon.code`. The module proves three kinds of statement, all with `#print axioms` inside `{propext, Classical.choice, Quot.sound}`:

- two general interpolation theorems over an arbitrary field (`veronese_hermite_jet_separation`, `veronese_hermite_jet_linearIndependent`);
- existence of the 40 conditioned interpolation surfaces on an arbitrary injective length-`2^{30}` domain (`surfaces`), with their prescribed local jets and their vanishing on every degree-`\le d` polynomial that agrees with the received line on `t` sites of small enough owner weight;
- integer certificates (`rank_room`, `characteristic_guards`, `dual_rows_checked`, `dual_prices`, `allocation`, `core_sharpened_floors`) and the elementary inequalities they use.

The residual and total columns in the table below are the bounds proved by `allocation` for **abstract natural-number inputs**. The rich-head mass `ordHeadMass`, the per-factor prices `factorUnitPrice`, and the decomposition of the remaining labels into scalar, nonlinear, linear, small-head and resultant parts are hypotheses of that theorem. Identifying those inputs with the bad scalars of an actual received pair is the written argument listed under "Written geometric bridges" below. It is not formalized.

Consequently this note changes no kernel-checked MCA bound. The Lean-verified second-prime rate-`1/8` floor is still `671,088,640 / 2^{30} \le` `mcaDeltaStar` (`SecondPrimeEighthAssembly.eighth_safety`, which is conditional on `NonlinearComponentCap logDerivPrice`, the statement proved by `LogarithmicComponentCap.logarithmic_component_cap`), and the first failing error count on the named subgroup is still only known to lie in `[671,088,640, 679,477,248]`. Even granting every written bridge, windows `W1–W3` bound only the non-exceptional allocations: the profiles named in the last paragraph of this note stay open, so no error count above `671,088,639` is shown safe.

## Production windows (`W0–W3`)

Each row is an arithmetic certificate in the sense above, not an MCA theorem.

| Window | Errors `e` | `K` | Primary `(r_1, u_1)` & `s_1(h)` (`h = 0..4`) | Companion `(r_2, u_2)` & `s_2(h)` (`h = 0..4`) | `j = 4` Residual | Max Non-Exceptional Total | Slack below `2^{31}` |
|---|---:|---:|---|---|---:|---:|---:|
| **W0** (`5k - 1`) | `671,088,639` | `1000` | `(6, 1)`: `[229, 195, 166, 142, 123]` (`v_1(4) = 14`) | `(11, 2)`: `[127, 113, 100, 90, 82]` (`v_2(4) = 25`) | **`110,297`** | **`2,125,224,324`** | `+22,259,324` |
| **W1** (`5k`) | `671,088,640` | `1000` | `(6, 1)`: `[229, 195, 166, 142, 123]` (`v_1(4) = 14`) | `(11, 2)`: `[127, 113, 100, 90, 82]` (`v_2(4) = 25`) | **`110,297`** | **`2,125,224,327`** | `+22,259,321` |
| **W2** (`(1,1,1,6)` climb) | `678,017,000` | `4000` | `(8, 1)`: `[724, 639, 564, 499, 444]` (`v_1(4) = 19`) | `(15, 2)`: `[247, 226, 207, 191, 178]` (`v_2(4) = 36`) | **`429,567`** | **`2,147,483,404`** | `+244` |
| **W3** (`Ceiling - 1`) | `679,477,247` | `5000` | `(9, 1)`: `[753, 673, 602, 539, 484]` (`v_1(4) = 22`) | `(17, 2)`: `[297, 273, 253, 234, 219]` (`v_2(4) = 41`) | **`673,895`** | **`2,136,173,818`** | `+11,309,830` |

### Key improvements over [`EighthBlowupDualWindow.lean`](../../../ArkLib/Research/ProximityGap/Frontier/EighthBlowupDualWindow.lean)

These compare the certified allowances of the two accounting schemes. They are statements about the written accounting, not new safe error counts.

- **`5k` (`671,088,640`) `j = 4` residual allowance**: **`110,297`** — a **`186.8\times` drop** from `main`'s baseline `20,607,410` and **`1.71\times` tighter** than Blowup-Dual's `189,082`.
- **Non-exceptional + `(1,1,1,6)` allocation**: the certificate stays below `2^{31}` up to **`e = 678,017,000`** (`+6,928,360` errors past `5k`, i.e. **`82.6%`** of the way across the open bracket `[671,088,640, 679,477,248]`, and `+97,000` errors higher than Blowup-Dual's `677,920,000`). The bracket itself does not move, because the profiles `(1,1,1,1)`–`(1,1,1,5)` and the noncollinear `4 + 1` profile are not covered.
- **Ceiling-1 (`679,477,247`) `j = 4` residual allowance**: **`673,895`** (**`1.62\times` tighter** than Blowup-Dual's `1,090,505`).
- **Sharpened `671,088,640` quartet & rational-cover floors** (`core_sharpened_floors`). Lean proves these as integer implications whose premises (the head-mass, collision and image-size inequalities, and `other \le 110,297`) are hypotheses; their reading as properties of an over-budget configuration is written:
  - Saturated `(1,1,1,1)` orbit floor: **`B \ge 268,380,302`** (within **`55,152`** of the 2-to-1 double-site threshold `2d = 268,435,454`, i.e., `> 49.9897%` of all `4d = 536,870,908` double sites).
  - Profile `(1,1,1,5)` fresh-label collision cap: **`\le 110,300`** out of `2,147,483,652` fresh slots (`> 99.9948%` collision-free).
  - Universal non-Galois homothetic-cover image floor across `0 \le s \le 4`: **`|h(H_{\mathrm{reg}})| \ge 671,033,468`** (within `55,172` of `5k`), isolated singleton fibers **`\ge 268,325,112`**, and partial-involution pair cap **`P \le 402,708,356`**.

## Mathematical structure and Lean vs. written boundary

### 1. Unconditional simultaneous 2D Hermite-Hasse jet interpolation (Lean-checked)

In a degree-`s` Veronese tangent determinant of local order `a`, fixing `p \le \min(j, s + 1)` rich heads and all order-`< q` bivariate Hasse derivatives (`q \le a + 1`, `p q \le s + 1`) supplies `P = p \binom{q + 1}{2}` fixed rows with total derivative order `V = p q (q - 1)(q + 1) / 3`.

`veronese_hermite_jet_separation` and `veronese_hermite_jet_linearIndependent` prove unconditionally over **every field `F` of arbitrary characteristic** (with no collinearity or general-position hypothesis) that these `P` Hasse evaluation functionals `f \mapsto [X_0^u X_1^v]\, f(X_0 + x_k, X_1 + y_k)` (`u + v < q`) are linearly independent on `F[X_0, X_1]_{\le s}`. The proof builds explicit separating polynomials `Q = (\prod_{j \ne i} L_j^q) \cdot \mathrm{trunc}_{< q}\!\bigl((\sum_{m < q} N^m) X_0^a X_1^b\bigr)(X_0 - x_i, X_1 - y_i)` of total degree `\le (p - 1)q + (q - 1) = p q - 1 \le s` without factorials or power series.

### 2. Core-conditioned surfaces (`h = 0..4`) (surface existence Lean-checked; head selection and stripping written)

Written setup: given `j` rich heads (each with `> K` selected witnesses and core size `\ge C = t - \ell` where `\ell = \lfloor e / K \rfloor + 1`), first build the `h = 0` primary surface (`s_1(0) \le K`), bounding `j \le v_1(0)`. Then select `h = \min(j, 4)` rich heads arbitrarily, let `o_x \in \{0, \dots, h\}` be their core multiplicity at site `x`, and impose local mixed-Hasse order `r_x = r - u o_x` with weight cutoff `w = r t - h u d`.

Lean-checked: `local_rows_convex`, `rank_room`, and `surfaces` construct all **40 nonzero surfaces** (`W0–W3 \times \{\text{primary}, \text{companion}\} \times \{h = 0..4\}`) via `exists_order_surface` on any injective domain of size `2^{30}` over any field, for every owner function `o` satisfying the coverage bound `h C \le \sum_x o_x` and the pair bound `\sum_x \binom{o_x}{2} \le \binom{h}{2} d`. The theorem takes `o` and these two bounds as hypotheses; it does not derive them from rich heads.

Written: because `u_1 = 1` gives `v_1(h) + h = v_1(0)` and `s_1(h) + h \le K`, `s_2(h) + h \le K`, every remaining rich head among the `j - h` unchosen heads divides both conditioned surfaces and is stripped out before residual pricing.

### 3. Greedy received-line multiplicity excess and shared-factor allocation (Lean-checked algebra + written geometry)

- **Lean-checked** (as inequalities between rationals or natural numbers, with no reference to the code): `greedy_square_mass`, `fill_bonus`, `blowupH_core_mono` for the defined height `blowupH_core`, `residual_charge_le`, `linear_residual_le`, `characteristic_guards`, `dual_rows_checked`, `dual_prices`, `allocation`, and `core_sharpened_floors`. The price formulas `conicPriceFast`, `fixedJetLevel` and `factorUnitPrice` are definitions; Lean checks the dual inequalities between them, not that they bound any population.
- **Written geometric bridges** (same boundary as `eighth-blowup-dual-window.md`, `core-multiplicity-mca.md`, and `shared-factor-degrees.md`): blown-up scroll excess intersection for `blowupH_core`, additivity/nonnegativity of `\Delta(G)` on factorizations, plane-curve reflexivity, fixed-jet Veronese determinant extraction for the 11-tier ladder `s \in \{2, 3, 4, 5, 7, 8, 9, 10, 12, 14, 15\}`, and the 5-column conic bound at `b = m = 2`. At `W2` and `W3`, `j = 4` covers non-exceptional profiles (`(1,1,1,6)` at `W2`, `(1,1,1,7)` at `W3`) and `j = 5` uses the collinear cap (leaving the `4 + 1` noncollinear and `(1,1,1,1)`–`(1,1,1,5)` / `(1,1,1,6)` profiles above `5k` open as documented in `eighth-successor-tight-window.md`).
