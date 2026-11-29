# The MCA threshold law in the linear-budget regime

Report for the Proximity Prize campaign (work done 2026-11-28/29). Reference checkout `ref` =
origin/main 622f3c924. Several carbon notes cited are untracked in the working tree `wt`; they
are marked **[wt-only]** and have not been checked against the reference. Evidence labels as in
`grand-challenge-theory.md`: **[L]** Lean in tree, **[W]** written proof in tree, **[C]**
computation (in tree, or in this report with the named script), **[H]** conjecture or
heuristic. Every script used is in `scripts/probes/mca_threshold_law/` (section 7).

## 0. Results in one page

1. **One exact linear program reproduces every incumbent attack** [C]. I encode a head
   configuration by the partition of heads into equal values at each site of a quotient
   `mu_M`, the number of distinct foreign directions per option, and the allowance for a
   common locator. The exact rational LP "maximize distinct labels subject to every joint
   core `>= t-1`" then returns the five benchmark ceilings with no tuning:

   | Cell | Incumbent (tree) | LP value | Configuration |
   |---|---:|---:|---|
   | P1 rate 1/2 | 313,174,699 | 313,174,699 | four collinear septic heads on `mu_16` |
   | P1 rate 1/4 | 480,946,859 | 480,946,859 | three collinear heads, `mu_16` cubic pencil |
   | P2 rate 1/2 | 380,283,564 | 380,283,564 | six cyclic Lagrange cubics on `mu_8` (random vertex points suffice) |
   | P2 rate 1/4 | 553,648,129 | 553,648,129 | planar cubic quartet on `mu_16` |
   | P2 rate 1/8 | 679,477,248 | 679,477,248 | 3 collinear + 1 transverse head (679,477,249 without the two extra `u,v` coincidences) |

   The LP also reproduces the ten-secant witness (402,653,185) from random points. This is the
   computational content of the structure theorem in section 1. As a by-product, three
   collinear heads on the power pencil `X^{n/4}` give `M(h+1) >= 3h+6` at rate 1/2
   (`h = n/4`; the tree's explicit stack had `3h+2`). With the tree's Lean bound
   `M(h) <= 3(h+1)` this gives a **new exact window**: `e* = h+1` for
   `B in {3h+3, 3h+4, 3h+5}` on every smooth half-rate domain.
2. **The transfer hypothesis as stated (full-fibre pencils transfer from `C`) settles no open
   cell.** It settles only the first open step of the two first-prime cells. At rate 1/2,
   268,435,457 would need a pencil of degree `2^28-1`, and at rate 1/4, 447,392,428 would need
   one of degree `2^28-2`. Neither degree has odd part 1 or 3, so both steps become safe. It
   also removes the conditional second-prime quarter-rate attack at 536,870,913, which needs the
   same degree. Every later step needs existence statements about configurations with
   *partial* fibres, about
   *noncollinear* quartets, or about *four or more* collinear heads. No characteristic-0
   classification of those exists either.
3. **Under the extended hypothesis DCS** (section 2.0), together with head extraction EX in the
   relevant windows, every predicted value is the **upper endpoint of its current bracket**. DCS says that over `F_p` with `p > n^C`, the only head
   configurations whose coincidence excess beats the generic count are pullbacks of
   configurations on `mu_8` or `mu_16`, as is proved over `C` for three-fibre pencils.

   | Cell | Bracket | **Predicted e\*** | Extremal configuration |
   |---|---|---:|---|
   | P1, 1/2 | 268,435,457 – 313,174,699 | **313,174,699** | septic quartet (`FirstPrimeSepticCores`) |
   | P1, 1/4 | 447,392,428 – 480,946,859 | **480,946,859** | cubic-pencil three collinear heads (`n+2` labels) |
   | P2, 1/2 | 313,250,001 – 380,283,564 | **380,283,564** | six cyclic Lagrange cubics on `mu_8` |
   | P2, 1/4 | 534,425,001 – 553,648,129 | **553,648,129** | planar cubic quartet, edge sizes 3,3,2,2,1,1 |
   | P2, 1/8 | 671,088,640 – 679,477,248 | **679,477,248** | 3+1 transverse on the cubic pencil at ratio 3/32 |

4. **Conjecture DHCL** (section 3). It gives `e*_mca(n,k,B)` as the minimum of a finite list of
   explicit floor expressions, one per head family. The families are:
   - one head: `B`;
   - two heads: `max(ceil(N/2), floor(B/2))`;
   - three heads: `max(tau_3, floor(B/3))`;
   - collinear "capacity lines" of the form `floor((B + a n + b k)/6) + 1`;
   - quartets, 3+1 and Lagrange-design core floors;
   - a generic-design tail for large `B`;
   - the circuit and prescribed-product pieces near capacity.

   I tested it against **every exact MCA first-failure value I found in the tree**: 78 record
   rows and 550,052 budget points (section 4). **Every point inside the transfer regime
   matches.** The single mismatch is the octagon in characteristics 3, 17 and 31, a
   small-characteristic anomaly outside the hypothesis. DHCL also lies inside every bracket the
   tree proves (18 checks, including the rate-1/16 deficit windows).
5. **The single statement** (section 5) is the **cubic benefit bound (CBB)**: on `mu_n` in
   `F_p`, `k <= n/4`, no configuration of at most four heads of row degree below `k` has larger
   LP capacity than the better of two families. One is the generic two- and three-planar-head
   family (`2(e+1)`, or `3(e+1)` for `e >= tau_3`); the other is the pulled-back `mu_16` cubic
   configurations (three-collinear pencil, planar quartet, 3+1). Its quantitative core is two
   inequalities:
   - pencils of degree `m <= k-2` with `r` grid points on three fibres satisfy
     `r - 2m <= 3k/4` and `2r - 3m <= 9k/4`;
   - noncollinear planar quartets of degree `D` have meeting excess `<= 3D + 3k/4`.

   The four-head form also covers four collinear heads not beating three, which the tree proves
   for 32- and 64-site quotients. CBB contains the transfer hypothesis at the relevant degrees
   `k-2`. Together with the existing reductions and the written head-extraction windows (still
   to be extended for P2), it would settle **three of the five cells**: P1 1/4, P2 1/4 and
   P2 1/8. The remaining two cells need the septic (four collinear heads) and the six-head
   special-design analogues.

## 1. Structure theorem: M(e) as a maximum over head configurations

Notation:
- `n = 2^nu`, `k = n/2^c` with `c = 1..4`, `d = k-1`, `N = n-k`;
- `e` errors, `t = n-e`, `T = t-1`;
- a received pair is `u = (u0,u1)`;
- a **head** is a codeword pair `W = (W^0, W^1)`, with joint core `C_W = {x : u(x) = W(x)}` and
  `c_W = |C_W|`;
- a bad scalar `z` is **carried** by `W` if its witness is `W^0 + z W^1`. Its agreement set is
  then `C_W` together with *fresh* sites `x` outside `C_W` where the fold agrees.

### 1.1 Proved ingredients

* **(P1) One head** [L]. Labels on one head use disjoint fresh sites. A head with core `c`
  therefore carries at most `floor((n-c)/max(1,t-c))` labels, which is `e+1` at `c = T`. A head
  of deficit `u` (core `T-u`) carries at most `1 + floor(e/(u+1))`.
* **(P2) Local geometry** [L/W]. Let site `x` be covered by head `h`, meaning `u(x) = W_h(x)`.
  The fresh label of a foreign head `i` there is `z = -delta^0/delta^1` with
  `delta = (W_i - W_h)(x)`. So a covered site supplies at most one label per distinct
  projective direction `[W_i(x) - W_h(x)]`:
  - for a *collinear* family (all differences parallel over `F(X)` to one primitive direction)
    this is 1, or 0 when all heads agree at `x`;
  - an uncovered site (a *hole*) supplies at most one label per distinct head value.
* **(P3) Core-sum bounds** [L]:
  - two heads overlap in at most `d` sites, or `d - s` along a primitive direction of degree `s`;
  - three noncollinear heads have `sum c <= n + 2d` (triangle determinant);
  - four heads with no collinear triple have `sum c <= n + 4d`;
  - `j` heads in general position have `sum c <= n + d j(j-1)/3`;
  - four noncollinear degree-`D` pairs have total meeting excess at most `4D`
    (`PlanarSharpnessAndBarriers.four_noncollinear_meeting_excess_le`).
* **(P4) Exact capacity is an LP** [L for collinear `j = 3,4`: `ThreeHeadRootScore`,
  `FourHeadPartitionAllocation`; written plus Lean-checked specific constructions for the planar
  quartet, the 3+1 and the cyclic cubics]. Take heads of *twisted quotient form*:
  ```
  W_i = W_* + J(X) Psi_i(X^{n/M}),
  Psi_i = (X g_i, g_i) (collinear)  or  (a U_i + b X V_i, V_i) (planar),
  deg J = R <= k - 2 - D n/M.
  ```
  Then
  ```
  LP(kappa; e) = max  sum_x l(x, o_x)    over o_x in {hole} ∪ pi_x
                 s.t. #{x : i in o_x} >= T  for every head i,
  ```
  where `pi_x` is the equal-value partition at `x`, `l(x, hole)` = number of blocks, and
  `l(x, beta)` = number of distinct foreign directions (1 for collinear families, 0 when
  `beta` is all heads). Some received pair attains `LP(kappa; e)` once the field is larger than
  roughly the square of the label count. Conversely, labels carried with one fresh site each
  never exceed it. With deficits, the dual-price form is
  ```
  L + sum_i (L_i - 2) u_i <= sum_x max_o [ l(x,o) + mu |o| ] - mu j T     for every mu >= 0,
  ```
  which gives charges 3, 5, 6 at `mu = 2` for three collinear heads. The septic is bound at
  `mu = 3/2`. One caution: my own hand-derived dual bounds first omitted that locator roots may
  replace low-value fibre sites. Every number in this report therefore comes from the exact LP.
* **(P5) Closed forms** [L/W]:
  - three collinear heads `(0, JP, JQ)`: `V(e) = 3n - 6T + 3(k-2) + S`, with root score
    `S = 2[r(P) + r(Q) + r(P-Q)] - 3m`;
  - four collinear heads: the partition-allocation capacity over 15 partition counts;
  - `j` planar heads with all cores `T` and holes only at all-distinct sites: exactly `j(e+1)`,
    feasible iff `n + Q >= jT`, where `Q = sum_x (v_x - 1)` is the coincidence excess.
* **(P6) Head extraction in windows** [W bridges, L for surfaces and pricing]. In every window
  where the tree is exact or nearly so, all but `O(10^4)` labels of an over-budget pair lie on a
  few rich heads:

  | Window | Rich heads |
  |---|---|
  | two-head windows | `<= 2` |
  | three-head windows | `<= 3` |
  | P1 rate 1/4 through 480,946,858 | `<= 4` collinear, or 3 plus `<= 2047` outsiders |
  | P1 rate 1/2 through 312,400,000 | collinear, `4 <= j <= 76` |
  | P2 rate 1/8 at 671,088,639/640 | a quartet with no collinear triple |

  Label/core conservation [L, `PlanarSharpnessAndBarriers`] adds three head-count barriers:
  - P1 rate 1/4 needs `<= 4` heads below 483,183,821;
  - no collinear family beats P2 rate 1/8 below 683,871,281;
  - P2 rate 1/2 needs `>= 6` heads below 429,496,729.

### 1.2 The theorem

**Theorem S (proved part).** Take a received pair and a family of heads carrying its labels
with one fresh site each. Then `#labels <= LP(kappa; e)`. For every configuration of twisted
quotient form, some received pair attains `LP(kappa; e)`. Hence

```
M(e) >= max over admissible configurations kappa of LP(kappa; e),
```

with equality inside the windows of (P6).

**Conjecture S (completeness) [H].** Suppose `n = 2^nu >= 2^10`, the rate is one of the four,
`p > n^C`, `e <= n-k-3` and `B <= n^2`. Then the maximum is attained by configurations of at
most `J(B)` heads, all but `O(1)` labels use one fresh site, and
`M(e) = max_kappa LP(kappa; e) + O(1)`.

**Admissibility** (which configurations exist):

| Configuration | Constraint (generic existence) | Special members known | Status |
|---|---|---|---|
| 2 heads | overlap `<= k-2` | — | [L] |
| 3 planar | `sum c <= n+2d`; the plateau construction reaches `n+2d-1` | — | [L]; exact unless `N = 2 mod 3` |
| 3 collinear | pencil of degree `m <= k-2` with many grid points on 3 fibres | full fibres iff `m in {2^a, 3·2^a}`, `3m <= n` over `C` | [W] over `C`; open in `F_p` |
| 4 collinear | 15 partition counts | septic quartet on `mu_16` (`T = 12` triple fibres) | sharp among 16-fibre quotients [L/W]; 2/4/8-fibre quotients cannot beat it [wt-only] |
| 4 planar | meeting excess `<= 4D` [L] | cubic quartet on `mu_16`, saturated (`12 = 4D`) | optimal among cubics [L] |
| 3+1 | transverse determinant degree `<= k-1+l` | cubic pencil plus transverse head | exact among 64-quotient 3+1 [W] |
| `j` planar, generic | `Q <= (j-1)(D+1) - 2` | cyclic cubics | optimal among full-rank arrangements [L, `full_rank_planar_core_cap`] |

The generic count is the generalized-Singleton regime, with thresholds `tau_j ~ (j-1)N/j`.
Every incumbent except the P2 half-rate one is a *special* configuration whose excess beats
that count, and each is a pullback from `mu_8` or `mu_16`.

### 1.3 New observations from this pass

* **The septic is an escaped power pencil.** At rate 1/2 the septic quartet's capacity line is
  `6e - 3n/4 + 2`. The best three-collinear line there, from the power pencil `X^{n/4}` with
  `S = 3n/4`, is `6e - 3n/4`: the same slope and intercept. The fourth head only removes the
  cap `3(e+1)`. The P1 half-rate question is therefore whether four collinear heads can realize
  a capacity line above that of the best three-fibre pencil.
* **Rate 1/2 near `N/2`** (`h = n/4`):
  - `M(e) = e + 1` for `e <= h-2`, and `M(h-1) = h+2` (exact at `n = 2^30` in the tree);
  - `M(h) >= 2h + 2`;
  - at `e = h+1`, three collinear power-pencil heads give `3h + 6 = 3(e+1)`
    (`verify_power_pencil.py`; the LP is infeasible at `e = h`, then has capacity exactly
    `3(e+1)` from `h+1` on). Each head's core is exactly `T = 3h-2` (two cosets plus `h-2`
    locator roots on the fourth coset), with two holes. This beats the tree's explicit stack
    (`3h+2`) by four.

  **New exact window [C + L].** The tree's Lean bound `M(h) <= 3(h+1)`
  (`ApolarHalfBreakpoint`) and `M(h+1) >= 3h+6` together give **`e* = h+1` exactly for
  `B in {3h+3, 3h+4, 3h+5}`** on every smooth half-rate domain of length `n = 4h` over a large
  enough field. At `n = 2^30` these budgets are 805,306,371 – 805,306,373, and e\* = 268,435,457.

  An earlier draft also used four power-pencil heads giving exactly `4h` at `h+1`. The tree
  states that configuration as needing a pencil with four near-full fibres of degree `h-1`,
  which TR excludes, so it was dropped. DHCL predicts `e* = h+1` for `2h+2 <= B <= 3h+5`.
  The part `2h+2 <= B <= 3h+2` needs `M(h) = 2h+2`.
* **Septic feasibility floor.** The septic family is infeasible below `9n/32 + 1 = 301,989,889`
  errors: the locator roots must be taken out of the fibres. In terms of `B`, its exact LP
  threshold is

  ```
  max( 9n/32 + 1,  floor((B + 3n/4 - 2)/6) + 1,  floor((B+1)/4) + n/32 )
  ```

  checked at nine budgets from `n` to `1.35n` (`work/s4_lp.txt`). The second term is the
  slope-6 line and governs for `B <= 9n/8`; the third is the hole-limited line. The family
  never exceeds `B = 1.75n`.
* **Generic designs are exhausted.** A random sweep of 2,215 Lagrange vertex designs on `mu_4`,
  `mu_8` and `mu_16` (`design_sweep.py`) found none beating any P2 incumbent. This agrees with
  the analytic bound `x >= [(j-1)(1-rho) - b]/j` with `b <= (j-3)/M`, and with the tree's Lean
  bound `c/2K <= 31/48`.

## 2. The five open cells under the transfer hypothesis

### 2.0 Hypotheses

* **TR (as given).** Over `F_p` (`p ~ 2^158, 2^160`, `n = 2^30`), split pencils on `mu_n`
  exist in exactly the degrees allowed over `C`:
  - three full fibres iff `m in {2^a, 3·2^a}` with `3m <= n`;
  - four or more full fibres only for `m = 2^a` (from `X^m`);
  - plus the in-tree exclusions: septic and nonic descents, and antipodal sextics on `mu_128`.
* **TR+ (partial fibres).** For any pencil of degree `m <= k-2` on `mu_n`, the three-fibre
  score `2r - 3m` and benefit `r - 2m` are at most those of the best full dyadic pencil of degree
  `<= k-2`: `9k/4` and `3k/4` for `k <= n/4`, and `3n/4` and `n/4` at rate 1/2.
* **QS (quartet spectrum).** A planar quartet of degree `D <= k-2` on `mu_n` has meeting excess
  at most `3D + 3k/4` for `k <= n/4`. Equivalently, saturated quartets occur only at ratios
  `3/(16·2^a)`.
* **SO (septic and special-design optimality).** Four or more collinear heads have capacity at
  most that of the septic quartet, and six or more planar heads at most that of the cyclic
  cubics.
* **DCS = TR + TR+ + QS + SO.** Every special configuration is a pullback from `mu_8` or `mu_16`.
* **EX (extraction).** Conjecture S holds in the window needed. It is proved in the windows of
  (P6); the remaining gaps are listed per cell.

### 2.1 P1, rate 1/2: bracket 268,435,457 – 313,174,699, predicted **313,174,699**

The extremal configuration has four collinear heads `(X J f_i(X^{n/16}), J f_i(X^{n/16}))`.
The `f_i` are the four septics of `rate-half-seven-twenty-fourths.md`: 12 triple fibres, two
single pairs, one double pair and one all-distinct fibre, with a locator on `n/16 - 2` sites.
The capacity is `min(4(e+1), 6e - 3n/4 + 2)` for `e >= 9n/32 + 1`. It first exceeds `n` at
`floor((7n/4 - 2)/6) + 1 = 313,174,699`.

The chain of statements:

1. [L+W] Through 312,400,000, every configuration with at most three rich heads and every
   noncollinear configuration is excluded (`FirstPrimeHalfBlowupClimb`). An overrun there has
   `4 <= j <= 76` collinear rich heads with direction degree at most 58,628,724.
2. [W] Through 286,331,153 an overrun is exactly a four-head partition allocation
   (`four-head-partition-allocation.md`).
3. **TR** at degree `2^28 - 1` excludes the full pencil, so 268,435,457 is safe
   (`first-prime-punctured-four-list.md`). This is the only step TR decides.
4. **SO**: no collinear family of 4 to 76 heads of degree `<= n/2 - 2` has capacity `> n` at
   `e <= 313,174,698`.
   - Proved within 16-fibre quotients, multi-fresh labels included [L/W].
   - 2-, 4- and 8-fibre quotients cannot beat it [wt-only].
   - Open: quotients of 32 or more fibres (beating the septic needs coincidence systems
     overdetermined by four, `3C_4 + 2T >= 3(d+1) + 4`), non-quotient families, and `j >= 5`.
5. **EX**: close 312,400,001 – 313,174,698 (774,698 counts) for `j <= 3` and for noncollinear
   families.

Steps 3–5 together with 1–2 give E = 313,174,699.

### 2.2 P1, rate 1/4: bracket 447,392,428 – 480,946,859, predicted **480,946,859**

The extremal configuration has three collinear heads from the `mu_16` cubic pencil
`A = {0,1,8}`, `B = {2,9,10}`, `C = {3,5,7}`, pulled back. Its score is `S = 9n/16` and it gives
`n+2` labels at 480,946,859.

The chain of statements:

1. [W] By the quartic classification, through 480,946,858 an overrun lives on at most four
   collinear heads, or on three plus at most 2047 outsiders (`quarter-collinear-interval.md`).
   [L] Five or more heads are impossible below 483,183,821.
2. [W] The three-head first failure is `E_3 = 1 + floor((3,489,660,928 - S)/6)`, with `S` the
   root score (`quarter-three-head-root-score.md`).
3. [W] `E` is `E_4 - 1` or `E_4`, and `E < E_4` forces `S = 3` or `4 mod 6`
   (`quarter-mca-four-collinear.md`).
4. **TR** at degree `n/4 - 2` excludes the full split pencil, so 447,392,428 is safe. This is the
   only step TR decides.
5. **TR+** gives `S = 9n/16 = 603,979,776`, hence `E_3 = 480,946,859`. Since
   `603,979,776 = 0 mod 6`, step 3 gives `E = E_4`.
   - Finite test on the 64-site quotient: no map of degree `<= 15` with three fibres of total
     `r` and `2r - 3m >= 37`.
   - Fibre profiles with two full fibres are already excluded over `C` and in both fields (the
     seven-centre theorem and the `mu_32` septic census).
   - What remains are profiles with at most one full fibre: `(14,13,13)`, `(15,14,12)`,
     `(15,13,13)`, `(14,14,13)`, …
6. `E_4 = E_3`, i.e. four collinear heads do not beat three. This is proved for 32- and 64-site
   quotient families [W] and needed in general. Under DCS every special configuration is such a
   quotient family. The 32-site theorem (optimum 480,946,859, any number of heads, multi-fresh
   labels allowed) and the 64-site reduction to score `>= 37` then close the cell without a
   separate argument.

Steps 4–6 together with 1–3 give E = 480,946,859.

### 2.3 P2, rate 1/2: bracket 313,250,001 – 380,283,564, predicted **380,283,564**

The extremal configuration has six planar heads: the cubic Lagrange interpolants through the
cyclic 4-blocks of six vertex fibres of `mu_8`, with `D = 3`, `V = 6`, `j = 6`, and a common
locator on `n/8 - 2` sites. It is a *generic* design: random vertex points reproduce the
threshold [C]. It is optimal among full-rank generic arrangements
[L, `second_prime_half_full_rank_optimal`].

The chain of statements:

1. [L] Label barriers: four or fewer heads need `e >= n/2`, five need `e >= 429,496,729`, six
   need `e >= 357,913,941`.
2. [W] The lower bound 313,250,001 comes from interpolation. **EX is open** on
   313,250,001 – 380,283,563, since no head-extraction theorem exists here. This is the hardest
   gap of the five.
3. Collinear families: the best collinear lines at rate 1/2 (power pencil, septic) reach `2n`
   only near `0.46n`. In the LP the septic never reaches `2n` at all. A proof is needed that
   collinear families of any size stay below `2n` before 380,283,564.
4. **SO for planar designs**: no special planar configuration of 6 to 10 heads has coincidence
   excess above the generic `(j-1)(D+1) - 2`. The first finite case is `mu_8` with `j = 6`,
   `D = 3`, `Q >= 19`. Every nonzero vector annihilating `F[t]_{<=3}` on `mu_8` has at least five
   nonzero entries, so such a configuration needs a head with at least five coincidence sites.

Under 2–4, E = 380,283,564. Confidence is lowest here: TR is never used.

### 2.4 P2, rate 1/4: bracket 534,425,001 – 553,648,129, predicted **553,648,129**

The extremal configuration has four planar cubics on `mu_16` with pair-coincidence sets
`|E_01| = |E_23| = 3`, `|E_02| = |E_13| = 2`, `|E_03| = |E_12| = 1`. It is saturated (`Q = 12 = 4D`),
pulled back by `t = X^{n/16}`, twisted, and has a locator on `n/16 - 2` sites. Its threshold is
the core floor `n - 1 - floor((n + 3(k-2) + 3k/4)/4) = 33n/64 + 1`.

The chain of statements:

1. [L] Four or fewer heads need `e >= n/2`. Any noncollinear triple needs `3T <= n + 2d`, which is
   `e >= n/2` here. Below `n/2` only collinear families of at least five heads remain. Excluding
   them is still needed; the four-head collinear charge bound already needs `e > 0.5625 n`.
2. **TR** at degree `n/4 - 2` excludes the transverse split pencil, which would give 536,870,913
   (`SecondPrimeTransversePencil`).
3. **QS**: quartet benefit `<= 3k/4 = 3n/16`, which gives 553,648,129.
   - The 3+1 family is label-limited at this rate (`e >= 13n/24`) [C].
   - A degree-7 saturated quartet on `mu_32` would give about 545,259,520. Its sign-symmetric
     form is excluded [C in tree].
4. **EX** on 534,425,001 – 553,648,128 for families of at most six heads.

Under 1–4, E = 553,648,129.

### 2.5 P2, rate 1/8: bracket 671,088,640 – 679,477,248, predicted **679,477,248**

The extremal configuration has three collinear heads from the `mu_16` cubic pencil embedded at
ratio 3/32 (`t = X^{n/32}`), plus a transverse head. The transverse head agrees with head 0 on
the `k-2` zeros of `L` and with head 2 at two sites. It gives at least 2,148,807,811 labels [L].
The planar cubic quartet at ratio 3/32 gives 679,477,249 [C].

The chain of statements:

1. [W] Safe through 671,088,639 (`eighth-rich-head-safety.md`).
2. At 671,088,640 an overrun needs a quartet with no collinear triple, deficits `(1,1,1,q)` with
   `q <= 5`, and core sum within `q-1` of saturation [W]. Such a quartet has benefit about
   `k > 3k/4`, so QS excludes it.
3. Further exclusions:
   - [L] no collinear family below 683,871,281;
   - [W/C] the septic 3+1 (ratio 7/64) is excluded by the `mu_64` septic census in both fields;
   - TR+ and QS exclude degree-13 to degree-15 pencils with three near-full fibres on `mu_128`,
     and quartets at ratios in `(3/32, 1/8)`.
4. **EX** through 679,477,247. The written allocation enumeration exists at 671,088,639/640, and
   at 677,920,000 [wt-only].

Under 1–4, E = 679,477,248.

### 2.6 The two in-tree reductions named in the task

* **"The unrestricted first failure is `E_4 - 1` or `E_4`."** This closes P1 rate 1/4 once `S`
  is known.
  - If `S = 9n/16` (which is 0 mod 6), then `E = E_4`.
  - `E_4 = E_3 = 480,946,859` unless four collinear heads beat three.
  - If some partial pencil had `S = 9n/16 + 6i`, the threshold would drop by `i`. A value
    `S = 3` or `4 mod 6` is the only way to land one below `E_4`.
* **"The optimum among 32-site quotient attacks is 480,946,859."** Under DCS every special
  configuration is a pullback from `mu_16`, hence factors through `X^{n/32}`, or through
  `X^{n/64}` for the embedded ratio. The 32-site theorem and the 64-site three-head reduction
  then give 480,946,859. The only escape is a special configuration that is *not* a quotient
  pullback, which is exactly what DCS forbids.

## 3. Conjecture DHCL (closed form)

The domain is `n = 2^nu >= 2^10`, `k = n/2^c`, `N = n-k`, `h = n/4`, `0 <= B <= n^2`,
`p > n^C`. The conjecture states

```
e*(n,k,B) = min( E_C, E_1, E_2, E_3, E_P, E_T3, E_S4, E_Q4, E_31, E_L6, E_G )
```

with "all radii safe" when `B >= C(n,k+1)`. The terms are:

| Term | Formula | Family | Domain |
|---|---|---|---|
| `E_C` | `n-k-1` if `B < C(n,k+1)`; `n-k-2` if `B < ceil(C(n,k+2)/n)` | circuits; prescribed-product list | capacity regime, only small `n` |
| `E_1` | `B`; at rate 1/2 also `h-1` for `B in {h, h+1}` | one head; `M(h-1) = h+2` | all |
| `E_2` | `max(ceil(N/2), floor(B/2))` | two heads | all |
| `E_3` | `max(tau_3, floor(B/3))`, with `tau_3 = n-1-floor((n+2k-2)/3)` | three planar heads; `tau_3 = ceil(2N/3)` unless `N = 2 mod 3`, where the saturated triangle gives one less [H] | all |
| `E_P` | `max(h+1, floor(B/3))` | three power-pencil collinear heads | rate 1/2 |
| `E_T3` | `max(floor(B/3), floor((B+3n-3k-9k/4)/6)+1, n-1-floor((n+2k+3k/4-4)/3))` | three collinear heads, cubic pencil of degree `3k/4` | `k <= n/4` |
| `E_S4` | `max(floor((B+1)/4) + n/32, floor((B+3n/4-2)/6)+1, 9n/32+1)` | septic quartet (exact LP threshold on the checked range) | rate 1/2 |
| `E_Q4` | `max(floor(B/4), n-1-floor((n+3(k-2)+3k/4)/4), tau_3)` | planar cubic quartet | `k <= n/4` |
| `E_31` | `n-1-floor((n+3k-4+3k/4)/4)`, raised until `3n - 2 + 3k/2 - 3T > B` | 3+1 transverse | `k <= n/8` |
| `E_L6` | `max(floor(B/6), n-1-floor((n+5(k-2)+3n/(8·2^{c-1}))/6), tau_3)` | six cyclic Lagrange cubics | all |
| `E_G` | `min over designs (M,D,V,j) of max(floor(B/j), n-1-T*)` | generic Lagrange designs, `V >= D+3`, `D n/M <= k-2`, `j <= 2C(V,D+1)/(D+2)` | tail |

In `E_G`, `T* = min( floor((n + (n/M)(j(D+1) - V) + (j-1)(k-2-Dn/M))/j), n - floor(B/j) - 1 )`.

In the evaluator `dhcl.py`, the LP families T3, S4, Q4, T31 and L6 use the closed forms only as
lower bounds. The exact LP decides whenever a family can attain the minimum, and the floors
come from the LP. **At the eight benchmark cells the closed forms agree with the LP.**

**Asymptotic sanity.** `E_G` reproduces the list-type law. At rate 1/2 it gives
`0.4686n` at `B = 2^40` (the coset-list threshold with `s* = 64` is `0.46875n`) and
`(1/2 - 1/64)n` at `B = n^2`, which is `1 - rho - e*/n ~ 1/M` with `C(M, rho M) ~ B/n`.

**Profile at `n = 2^30`, `0 <= B <= 2n`.** Every band was checked against the LP-backed
evaluator at its endpoints and four interior points (`band_check.py`, `work/band_check.txt`).

*Rate 1/2* (`h = n/4`):

| Budget band | DHCL e\* | Family |
|---|---|---|
| `0 .. h-1` | `B` | one head (tree exact) |
| `h, h+1` | `h-1` | `M(h-1) = h+2` (tree exact value at `n = 2^30`) |
| `h+2 .. 2h+1` | `h` | two heads (tree exact) |
| `2h+2 .. 3h+5` | `h+1` | three power-pencil heads; **exact on `3h+3 .. 3h+5`** (new) |
| `3h+6 .. 905,969,666` | `floor(B/3)` | three power-pencil heads |
| `905,969,667 .. 1,006,632,961` | 301,989,889 = `9n/32+1` | septic floor |
| `1,006,632,962 .. 9n/8` | `floor((B+3n/4-2)/6)+1` | septic slope-6 line; **P1 at `B = n`: 313,174,699** |
| `9n/8 .. ~31n/24` | `floor((B+1)/4)+n/32` | septic hole line |
| `~1.29n .. ~1.375n` | 369,098,753 = `11n/32+1` | four generic secants on `mu_8` (`D=1`, `V=4`) |
| `~1.375n .. ~1.75n` | `floor(B/4)`, then 375,809,639 = `0.35n` | 4 secants, then 5 generic conics (`D=2`, `V=5`) |
| `~1.8n .. 2n` | 380,283,564 | six cyclic cubics; **P2 at `B = 2n`** |

*Rate 1/4*:

| Budget band | DHCL e\* | Family |
|---|---|---|
| `0 .. 3n/8` | `B` | one head |
| `3n/8 .. 7n/8` | `max(3n/8, floor(B/2))` | two heads |
| `7n/8 .. 15n/16` | 469,762,049 | cubic-pencil floor |
| `15n/16 .. 21n/16` | `floor((B+27n/16)/6)+1` | three collinear cubic-pencil heads; **P1 at `B = n`: 480,946,859** |
| `21n/16 .. 3n/2+2` | `n/2` | three planar heads at `tau_3` |
| `3n/2+3 .. 1.547n` | `floor(B/3)` | three planar heads |
| `1.547n .. 2n` | 553,648,129 | planar cubic quartet; **P2** |

*Rate 1/8*:

| Budget band | DHCL e\* | Family |
|---|---|---|
| `0 .. 7n/16` | `B` | one head |
| up to `2 tau_3 + 1 = 1,252,698,795` | `max(7n/16, floor(B/2))` | two heads |
| up to `3 tau_3 + 2 = 1,879,048,193` | `tau_3` = 626,349,397 | three planar heads (saturated `tau_3`; 626,349,398 with the proved construction) |
| up to 2,038,431,746 | `floor(B/3)` | three planar heads |
| up to `2n` | 679,477,248 | 3+1 transverse; **P2** |

*Rate 1/16*:

| Budget band | DHCL e\* | Family |
|---|---|---|
| `0 .. 15n/32` | `B` | one head |
| up to `5n/4 + 1` | `max(15n/32, floor(B/2))` | two heads |
| up to `15n/8 + 2` | `5n/8` | three planar heads |
| up to `2n` | `floor(B/3)` | three planar heads; **P2: 715,827,882** |

The first-prime cells at rates 1/8 and 1/16 lie in the two-head bands; both give `n/2`.

**Uncertainty inside DHCL: deficient heads.** In a window just below a full-head threshold
`tau_j`, a deficient `j`-th head (core `T-u`) can add up to `floor(e/(u+1))` labels if its fresh
sites can be grouped by equal scalars. DHCL asserts that this contributes `O(1)`.
- The tree only brackets such windows. At rate 1/16, for `1,454,025,385 <= B <= 1,565,873,493`,
  e\* is 671,088,639 or 671,088,640, and DHCL picks 671,088,640.
- DHCL predicts the 5/8 plateau already from `B = 2·(5n/8) = 1,342,177,280`, i.e.
  `M(10k - 1) = 20k`.
- A dyadic grouping, with fresh scalars a function of `X^4` on a quartic-direction third head,
  could instead give about `2(e+1) + e/5` there. That would move the value one step lower for
  some of those budgets.

None of the five benchmark budgets lies near such a transition.

## 4. Test against the exact values in the repository

### 4.1 Exact first-failure values (`test_table.py`; 78 rows, 550,052 budget points)

Each record row is tested at both endpoints of its budget range, at every integer when the range
has at most 2001 values, and otherwise at 20,000 random interior points. "Family" is the DHCL
piece attaining the minimum.

| Record | n | k | B | DHCL family | result |
|---|---:|---:|---|---|---|
| A1 `e* = B` for `B <= n/4-1` (ApolarSpikeBudgetRange) [L] | 2^30 | all four rates | 1..268,435,455 | H1 | match |
| A2 `e* = B` at `B = n/4, n/4+1`, rates `<= 1/4` [L] | 2^30 | n/4, n/8, n/16 | 268,435,456–457 | H1 | match |
| A3 rate 1/2: `e* = n/4` for `B in [n/4+2, n/2+1]` (SharpApolarMCA) [L] | 2^30 | n/2 | 268,435,458..536,870,913 | H2 | match |
| A3 rates 1/4, 1/8, 1/16: `min(B, N/2)` [L] | 2^30 | n/4..n/16 | same | H1/H2 | match |
| A4 boundary prime `68719477285·2^120+1` (`B = 268,435,458`): 268,435,456 and 3× 268,435,458 [L] | 2^30 | all | 268,435,458 | H2 / H1 | match |
| A5 `p = 9134…6161` (`B = 268,435,458`), `k <= 2^28`: 268,435,458 [L] | 2^30 | n/4..n/16 | 268,435,458 | H1 | match |
| A6 `p = 1370…5041` (`B = 402,653,184`): `n/4` at rate 1/2, `3n/8` at `k <= 2^28` [L] | 2^30 | all | 402,653,184 | H2 / H1 | match |
| A7 `p = 11·2^125+1` (`B = 1`): 1 at all rates [L] | 2^30 | all | 1 | H1 | match |
| A8 rate 1/16: `min(B, max(15n/32, floor(B/2)))` [L] | 2^30 | n/16 | 1..1,295,252,617 | H1/H2 | match |
| A9 two-head windows at rates 1/4, 1/8, 1/16 [W/L] | 2^30 | n/4, n/8, n/16 | up to 894,784,855 / 1,163,220,311 / 1,297,438,039 | H1/H2 | match |
| A10, A18 rate 1/8: `floor(B/2)` on `[939,524,096, 1,147,429,993]` [L] | 2^30 | n/8 | as stated | H2 | match |
| A11 rate 1/16: `floor(B/2)` on `[1.22e9, 1,297,438,041]` [L] | 2^30 | n/16 | as stated | H2 | match |
| A12 rate 1/16: `max(671,088,640, floor(B/3))` on `[1,565,873,494, 2^31]` [L] | 2^30 | n/16 | as stated | H3 (=G) | match |
| A13 three-head law at smaller dimensions, where `3(n-j) <= n+2k` [L] | 2^30 | 2^26, 2^25, 67,108,863 | 2,013,265,923..2^31 | H3 | match |
| A14 quartic field (`B = 2,039,086,914`): 679,695,638 [L] | 2^30 | 54,198,367..2^26 | 2,039,086,914 | H3 | match |
| A15 P2 rate 1/16 (`B = 2^31`): 715,827,882 for `2 <= k <= 2^26` [L] | 2^30 | 2, 1000, 2^20, 2^26 | 2^31 | H3 | match |
| A16 P1 rates 1/8, 1/16: 536,870,912 [L] | 2^30 | n/8, n/16 | 2^30 | H2 | match |
| A17 `B = 2,102,772,736`, rate 1/16: 700,924,245 [L] | 2^30 | n/16 | as stated | H3 | match |
| B1 octagon, large characteristic: 0, 1, 2 (`B <= 5`), 3 (`6 <= B <= 55`), safe (`B >= 56`) [L/W] | 8 | 4 | 0..64 | H1/H2/C1/safe | match |
| **B1c octagon, characteristics 3, 17, 31: 2 at `B = 6`** | 8 | 4 | 6 | H2 gives 3 | **MISMATCH** (`b = 7` there; small `p`, outside transfer) |
| C1 sixteen sites, `B = 3`: 3, 3, 3, 3 [C/W] | 16 | 8, 4, 2, 1 | 3 | H1 | match |
| C2 `GF(17^32)`, `B = 6`: 4, 6, 6, 6 [L] | 16 | 8, 4, 2, 1 | 6 | H2 / H1 | match |
| C3 `k = 2`, `B = 111` (prime `111·2^128+1`): 12 [L] | 16 | 2 | 111 | C2 (prescribed product) | match |
| C4 budget two: 2 whenever `k+3 <= n` [L] | 16 | 1, 2, 4, 8, 13 | 2 | H1 | match |
| D1 length 32, `B in [3,928,630, 10,518,299]`: 14, 23, safe, safe [L] | 32 | 16, 8, 4, 2 | as stated (`B > n^2`) | C2, C1, safe | match |
| E1 length 64, rate 1/8, `B in [612,012,989, 2,366,768,981]`: 54 [L] | 64 | 8 | as stated (`B > n^2`) | C2 | match |
| E2 length 64, rate 1/16, `B = 3`: 3 [W] | 64 | 4 | 3 | H1 | match |
| F1 length 128, `B in [1.0994e34, 1.7587e35]`: 62, safe, safe, safe [L] | 128 | 64, 32, 16, 8 | as stated (`B > n^2`) | C2 / safe | match |
| G1, G2 lengths 8192 and 16384, rate 1/16, `B = 3`: 3 [L] | 8192, 16384 | n/16 | 3 | H1 | match |

The interval endpoints at lengths 64 and 128 coincide exactly with the circuit-packing bound
`floor(C(n,k+1)/C(k+2,2))` and with the prescribed-product count `ceil(C(n,k+2)/n)`. This
confirms the capacity piece `E_C`.

**Mismatches, reported honestly.**
1. The octagon in characteristics 3, 17 and 31 (one record). It is a small-characteristic
   accident outside the transfer regime.
2. Nothing else. Dimension one (k = 1 at `n = 2^30`; tree value 805,306,367 at P1) is not one of
   the four rates and is not covered by DHCL.

### 4.2 Bracket consistency (`test_brackets.py`, 18 checks, all inside)

- Rate 1/16 deficit windows, all inside: `{671088639, 671088640}` on
  `[1,454,025,385, 1,565,873,493]`; the four tabulated budgets 1.33e9 – 1.4e9;
  `[floor(B/2)-24, floor(B/2)]` and `[floor(B/2)-29, floor(B/2)]`.
- P2 dimension windows `[715,827,881, 715,827,882]` and `[715,827,878, 715,827,882]`: inside.
- The eight benchmark brackets: inside.
- The exact count `M(447,392,427) = 894,784,856` at P1 rate 1/4: consistent.

Predictions with no tree value to compare:
- rate 1/2 gives `h+1` for `B in [2h+2, 3h+5]`, exact on `[3h+3, 3h+5]` (section 1.3);
- `p = 459·2^150+1` at rate 1/8 (`B = 1,925,185,536`) gives 641,728,512;
- rate 1/4 at `B = 3n/2` gives `n/2`;
- rate 1/8 at `B = 3n/2` gives 626,349,397;
- rate 1/2 at `B = 3n/2` gives 375,809,639 (five generic conics on `mu_8`; the cyclic cubics take over from about `1.8n`).

### 4.3 DHCL bands at `n = 2^30`

See the band tables in section 3 (`band_check.py`, `work/band_check.txt`). All bands agree
with the LP-backed evaluator at the sampled points.

## 5. The single statement that would settle the most cells

**Cubic benefit bound (CBB), four-head form.** Let `p > n^C` (it suffices to take the benchmark
primes), `n = 2^30`, and `k in {n/4, n/8}`. Then for every configuration `kappa` of at most four
heads of row degree below `k` on `mu_n` in `F_p`, and every `e`,

```
LP(kappa; e)  <=  max( 2(e+1),  3(e+1)·[e >= tau_3],  LP(T3; e),  LP(Q4; e),  LP(T31; e) ),
```

The first two terms are the generic two- and three-planar-head capacities.

where T3, Q4 and T31 are the three configurations built on the pulled-back `mu_16` cubic: the
three-collinear cubic pencil, the planar cubic quartet and the 3+1. Its quantitative core is
two inequalities. Equality holds for the pulled-back `mu_16` cubic.

1. **Pencils.** Let `P, Q` be coprime of degree `m <= k-2`, and let `r` be the number of points of
   `mu_n` on three fibres of `P/Q`. Then `r - 2m <= 3k/4` (3+1 benefit) and `2r - 3m <= 9k/4`
   (three-collinear root score).
2. **Planar quartets.** Four pairwise distinct noncollinear pairs of degree `D <= k-2` have
   meeting excess on `mu_n` at most `3D + 3k/4`.

The four-head form adds one more case to these two: four *collinear* heads do not beat three,
the step `E_4 = E_3` at P1 rate 1/4. The tree proves that case for 32- and 64-site quotient
families.

**Why this statement.**
* It is the single quantitative fact behind three cells:
  - P1 1/4 needs `S <= 9k/4` (step 5). The residue argument then gives `E = E_4`, and the
    four-collinear case of CBB gives `E_4 = E_3 = 480,946,859`;
  - P2 1/4 needs the quartet bound (step 3);
  - P2 1/8 needs both the 3+1 benefit and the quartet bound (steps 2–3), which also excludes the
    saturated quartet at 671,088,640.

  It also contains TR at the two degrees that matter, `n/4 - 2` and `n/8 - 2`.
* It is the natural strengthening of the proved complex spectrum. For full fibres, `r = 3m`
  gives `r - 2m = m <= 3k/4` exactly by the degree spectrum (`m in {2^a, 3·2^a}`, `m <= k-2`).
  CBB extends this from full to partial fibres, and from pencils to planar quartets.
* It is testable now at finite size. Over `C` and both fields:
  - on `mu_64`, no pencil of degree 13–15 has score `>= 37`;
  - on `mu_32` and `mu_64`, no planar quartet of degree 7, respectively 13–15, has excess above
    `3D + 3·2^{-4} M`.

  The tree has done the full-fibre and sign-symmetric cases. The cases with at most one full
  fibre and the asymmetric quartets remain.
* It does not need EX to be *stated*, but turning it into the three values still needs the
  extraction windows: P1 1/4 is fully covered by the written quartic classification, P2 1/8 up
  to 671,088,640, and P2 1/4 not yet.

The other two cells need different statements:
- P1 1/2 needs the four-collinear analogue of CBB ("SO", the septic bound) together with
  774,698 counts of extraction;
- P2 1/2 needs a special-design bound for six or more planar heads together with an extraction
  theorem from 313,250,001. That is the least developed part of the whole picture.

## 6. What is not established here

* Conjecture S (completeness) is used everywhere outside the windows of (P6), and DCS is a
  hypothesis, not a theorem. The test table checks DHCL only where exact values exist, which is
  mostly the one-, two- and three-head regimes and the capacity regime. The new collinear,
  quartet and design pieces are tested only through the brackets and the incumbents.
* The deficient-head question (section 3) could move DHCL by one Hamming step in transition
  windows such as the rate-1/16 interval before the 5/8 plateau.
* `tau_3` at `N = 2 mod 3` uses the saturated triangle (determinant bound attained). It is
  supported by a dimension count (cubic direction pairs with `a+b+c = 2m`, `m >= 3`, and
  nonconstant directions), but not constructed here. It affects rates 1/2 and 1/8 at
  `n = 2^30` only through `E_3`, and no tested value.
* At rate 1/2 the value `M(h-1) = h+2` is exact in the tree at `n = 2^30`, but fails at `n = 8`
  (`M(1) = 2`). DHCL uses it only for `n >= 64`.
* The design sweep is random and finite. It confirms the tree's Lean optimality of the cyclic
  cubics among generic arrangements and says nothing about special designs.
* Nothing here is kernel-checked. All LP values are exact rational arithmetic; floating point
  was used only to locate thresholds, and each one was confirmed by the exact LP at `e` and
  `e-1`.

## 7. Scripts (all in `scripts/probes/mca_threshold_law/`)

Only the files listed below belong to this report; the directory also holds unrelated files
from other passes. Run any of them with `timeout 1200 nice -n 10 python3 <file>` from this
directory (numpy only).

| File | Purpose |
|---|---|
| `exact_lp.py` | exact rational two-phase simplex (Bland's rule) |
| `float_lp.py` | floating-point simplex, screening only |
| `head_lp.py` | head-configuration LP; option builders; `first_failure_fast` (float bisection plus exact confirmation); merging of identical quotient sites |
| `verify_incumbents.py`, `verify_eighth.py` | reproduce the five incumbents (section 0, item 1) |
| `design_search.py`, `design_sweep.py` | Lagrange vertex designs over `F_p`, `p = 2^64-2^32+1`; random sweep of 2,215 designs |
| `conjecture.py` | LP versions of the dyadic families (T3, S4, Q4, L6, T31) at the largest admissible dyadic ratio |
| `dhcl.py` | Conjecture DHCL: closed forms, LP-backed evaluator `dhcl_lp`, generic-design tail `E_gen` |
| `closed_vs_lp.py` | closed forms versus LP on a budget grid (`work/closed_vs_lp.txt`) |
| `test_table.py` | the 78-row exact-value test (`work/test_table.md`) |
| `test_brackets.py` | bracket consistency and the extra predictions (`work/test_brackets.md`) |
| `band_check.py` | analytic DHCL bands for `0 <= B <= 2n` checked against the LP-backed evaluator (`work/band_check.txt`); `profile.py` is an unfinished grid version |
| `verify_power_pencil.py` | rate-1/2 power-pencil three-head family: infeasible at `h`, capacity `3(e+1)` from `h+1` (gives the new exact window) |
| `work/extract_mca_sentences.py` | extraction of exact-value sentences from `PROGRESS.md` |
