# List inverse theorem on smooth domains: conjecture, census, proof at agreement k+1, obstruction

Status: complete (all runs finished; the last one, IL modulo `P1`, `P2` at `n = 256`, confirmed
the constant 3 there).
Labels: **PROVED** (written proof here, checked on small cases), **CONDITIONAL** (on what),
**CONJECTURED**, **REFUTED**, **COMPUTED** (exact computation by a script in `scripts/probes/list_inverse_theorem/`).
All scripts are in `scripts/probes/list_inverse_theorem/`; the new ones have the prefix `inv_`.

## Summary

1. **Theorem R1 (PROVED, char 0): inverse theorem at agreement `k+1`.** Every centre that is not a
   product-class centre has at most `max_j B_j` codewords, where `B_j` is an explicit bound
   (Section 3.3) built from three facts: (i) the codewords through a fixed `(e-2)`-set of error
   positions are the 2-cycles of one Moebius involution, and a non-dihedral involution has at most
   5 (proved for all `n = 2^nu`) / 3 (computed exactly for `n <= 256`) 2-cycles in `mu_n`;
   (ii) the dihedral pairs of a codeword are the level sets of an explicit function
   `mu_T(x) = x^2 u_T(x) Z_T'(x)` of its error vector; (iii) a large level set of `mu_T` forces the
   centre to be "product class plus few anchors". Consequences: the maximum list at agreement
   `k+1` is the product class `P(n,k)`, attained **only** by product-class centres, for
   `n >= 64` at rate 1/2, `n >= 1024` at rate 1/4, `n >= 8192` at 1/8, `n >= 65536` at 1/16
   (proved constant 5; with the involution constant 3, computed for `n <= 256` and conjectured
   beyond, the last three thresholds would drop to 512, 4096, 32768). The same holds over `F_p` for
   every `p > 12^{n/2}` (Section 3.6), and over `F_{P1}`, `F_{P2}` for `n = 64, 128, 256`.
   Stability (for `n >= n_0(rho, eps)`): a list larger than `eps P` comes from product class plus at
   most `log(2/eps)/log(1/(1-rho)) + 1` anchors, with all but `O(P/(rho^2 n))` members full; the second
   largest list is `(1 - rho + o(1)) P` (one anchor): the gap is sharp. In apolar terms: `L > eps P`
   forces `g_1 = XY prod_{y in J}(X - yY)`, `b = |J|`.
2. **Theorem Q (PROVED char 0; COMPUTED over `F_{P1}`, `F_{P2}` for `s = 64, 128, 256`): quotient rigidity
   at rate 1/2.** On the punctured quotient `mu_s \ {1}` (the setting of `R(s)`), `s = 64, 128, 256`,
   the maximum list at agreement `m+1` is `R(s)`, only for product-class centres, and every other
   centre has at most `0.901 / 0.711 / 0.609 R(s)`.
3. **Census (COMPUTED, Section 2).** Agreement `k+1`: product class is the best in every cell.
   Agreement `k+2`: the best lists are much larger than previously known (21 vs 8 at `n=16`, rate
   1/4; 13 vs 8 at rate 1/2; 58 at `n=32`, rate 1/8), and **every maximiser with `k >= 4` is
   "rational of type `(a,c)` plus anchors"**, detected by a new test that sees through the generic
   apolar stratum (strip the orders at `0, infinity`, run the apolar test on the middle of the
   syndrome): (2,2) + 3 anchors forming 3/4 of a `mu_4`-coset (21), (2,2) + 1 anchor at `-1` (13),
   product + 10 anchors (58). **REFUTED**: "product class plus anchors is extremal at `k+2`" (type
   (2,2) beats type (1,1) at `n = 16`). Agreement `k+3`: rational (2,2), often plus antipodal anchor
   pairs, is best. Also the 40 recorded maximisers of the tied cell `(8,2,k+1)` are all
   rational plus anchors. The only maximisers with no detected structure are at `k = 2` (lines),
   agreement `k+2`: 10 at `n=16` (proved unstructured by an exhaustive rank test), 22 at `n=32`
   (rigid, generic stratum).
4. **Conjecture IC (Section 1)**: lists above `n^{c_0}` come from
   `(h,E)`-rational centres (pullbacks of rational quotient centres, `h <= r`, with
   `O(log(Lambda/L))` exceptional fibres); below the generic stratum, `g_1` is G-split.
5. **Obstruction (Section 4)**: at `r >= 2` the extremal families have exponentially small density
   among `e`-subsets, so any local-to-global count (the engine of Theorem R1) is exponentially too
   weak, and sporadic rigid configurations exist; Step A needs a global argument producing rotation
   invariance of the centre, which no current method provides.

## 0. Setup and dictionary

`G = mu_n`, `n = 2^nu`, `K` a field containing `mu_n` (characteristic 0, or `p` with `p` odd).
`C = RS[K, G, k]`, `N = n - k`, agreement `t = k + r`, error radius `e = N - r`.

* **Centre functional.** A received word `u` (mod `C`) is the functional `Phi` on `K[X]_{<N}` with
  `Phi(X^i) = s_{i+1} = sum_x u(x) x^{i+1}`. A **raw member** is `T in C(G, e)` with
  `Phi(X^j Z_T) = 0` for `0 <= j < r` (`Z_T` the locator). Every list member at agreement
  `>= k + r` is supported inside some raw member; the error vector of a raw member is unique.
  **Exact member**: error vector has support exactly `T` (agreement exactly `k + r`).
  **Short member**: agreement `>= k + r + 1`.
* At `r = 1`: `Phi` is a functional on `K[X]_{<=e}`; `T` is a raw member iff `Phi(Z_T) = 0`, and then
  `Phi = sum_{x in T} c_x ev_x` (`c_x = x u_T(x)`).
* `ev_0` = constant coefficient, `ev_infty` = coefficient of `X^{N-1}` (top). **Rational
  (product-class) centre**: `Phi in span(ev_0, ev_infty)`; its members are the `e`-subsets with a
  fixed product (the class `U(n)`; maximum `P(n,k) = max_c #{T in C(G,e): prod T = c}`).
* **Anchor representation**: `Phi = alpha ev_0 + beta ev_infty + sum_{y in J} gamma_y ev_y`,
  `J subset G`. **Anchor complexity** `j(Phi)` = least `|J|` (`j = 0` iff rational; always
  `j <= e - 1`). Anchors are the "spike sites" of the profile report: changing the received
  word at a site `y` adds a multiple of `ev_y`.
* **Apolar dictionary.** The annihilator of the syndrome is `(g_1, g_2)`, `d_1 = deg g_1 <= d_2`,
  `d_1 + d_2 = N + 1`, `b = d_1 - r - 1` (grand-challenge-theory.md Section 2). If
  `Phi = sum_theta (local functionals at theta)` is a shortest (Waring/Sylvester) decomposition then
  `g_1 = prod_theta (X - theta Y)^{m_theta}`. Hence: rational of type `(a, c)` plus anchors `J`
  is exactly `g_1 = X^a Y^c prod_{y in J}(X - yY)`, `d_1 = a + c + |J|`, `b = a + c + |J| - r - 1`.
  Call `Phi` **G-split** if `g_1` has all its roots in `{0, infty} cup G`.
  The pulled-back product class `U(n/h)` at agreement `k + h` is rational of type `(h, 1)`, `b = 0`.

## 1. The inverse conjecture (task 1)

### 1.1 Structured centres

Fix a dyadic `h | n`, `s = n/h`, `pi(x) = x^h`. Call a centre `w` **`(h, E)`-rational** if `E` is a
union of `pi`-fibres and, off `E`, `w = H * (w~ o pi)` where `H | Z_E` and `w~` is a quotient centre on
`mu_s` that is rational of some type `(a~, c~)` (`a~ + c~ >= 2`; type `(1,1)` = product class). Values
on `E` are free (reserved fibres, anchors). This covers every known large list: `U(s)` (`E` empty),
`R(s)` (one reserved fibre, `deg H = h-1`), the anchored refinements of the benchmark witnesses
(more exceptional fibres), rational centres of every type (`h = 1`), and product class plus anchors.
In apolar terms, below the generic stratum (`d_1 < floor((N+1)/2)`) an `(1, E)`-rational centre is
exactly a centre with **G-split** `g_1 = X^a Y^c prod_{y in E}(X - yY)`, `b = a + c + |E| - r - 1`, and
the pullbacks keep `g_1` G-split (`U(s)`: `g_1 = X^h Y`, `b = 0`; `R(8)`: `g_1 = X^2Y^2(X+1)`, `b = 1`).

### 1.2 Conjecture IC

**Conjecture IC (CONJECTURED; char 0, and `F_p` in the transfer range).** There is an absolute
constant `c_0` and, for each rate, a constant `c_1` such that for all `n = 2^nu`, `1 <= r < N/2` and
every centre `w` at agreement `k + r` on `mu_n`:
1. (*structure*) if `L(w) > n^{c_0}`, then `w` is `(h, E)`-rational for some dyadic `h <= r`, with
   `E` a union of at most `c_1 (1 + log2(Lambda_h / L(w)))` fibres, `Lambda_h` the largest quotient
   product class at level `n/h`;
2. (*apolar form*) in particular, if `L(w) > n^{c_0}` and the shortest such representation has
   length `a + c + |E| < floor((N+1)/2)`, then `g_1` is G-split, `g_1 = X^a Y^c prod_{y in E}(X - yY)`,
   `b = a + c + |E| - r - 1`; in general the structure is detected by the middle-segment test of
   Section 2 (finding 2), not by `g_1`;
3. (*sporadic regime*) the centres that are not `(h,E)`-rational have `L(w) <= n^{c_0}`
   (the contrapositive of item 1, stated for emphasis: no exponential list without fibre structure).

Item 1 is Step A of grand-challenge-theory.md Section 7 with "rational" replaced by
"`(h,E)`-rational", which the data show is necessary.
In the language of `(g_1, g_2)`: members are the split squarefree `E = A g_1 + B g_2`,
`deg B <= b`; for a G-split `g_1 = X^a Y^c prod_{y in E}(X - yY)` the "full" members are those whose
residue modulo `g_1` vanishes at the `G`-roots of `g_1` (their error sets contain the exceptional
sites), and their residues at `0, infinity` (orders `a`, `c`) are the shared power sums / product;
the remaining members have residues spread over the `(b+1)`-dimensional space `g_2 K[X]_{<=b}`
modulo `g_1` (the "mode" members of the profile report).

**Consistency with all data (COMPUTED).**
* `r = 1`: every maximal list found is a product class (`g_1 = XY`, `b = 0`); exhaustive at
  `(16, 8)`; PROVED for `n >= 64` at rate 1/2 etc. by Theorem R1, which gives item 1 with `h = 1`,
  `|E| <= log(2/eps)/log(1/(1-rho)) + 1` for lists `> eps P` and `n >= n_0(rho, eps)`.
  At `(8, 2)` non-rational centres tie with the product class at 7 (profile: 46 normal forms); all 40
  recorded maximisers there are `(1,E)`-rational: product + 1 or 2 anchors, or type (2,2) + 1 anchor
  (`inv_structure_detect_n8.out`). So even this small-`n` tie is structured.
* `r >= 2`: every maximiser found with `k >= 4` is `(1,E)`-rational (types (1,1) or (2,2), up to 10
  anchors), including those in the generic stratum (Section 2, findings 2-5). The only candidates for
  item 3 are the `k = 2` lists at `k+2`: the 10-list at `n = 16` is proved unstructured (exhaustive
  rank test), forcing `c_0 >= log 10/log 16 = 0.83`; the 22-list at `n = 32` would force `0.89`. **Every** recorded configuration with `d_1` below the generic stratum has a G-split
  `g_1` (`inv_gsplit_check.out`, 15 cells, 0 exceptions), which is item 2 in the strongest form the
  data allow.
* In the prize regime (`n = 2^30`, lists `> 2^128 = n^{4.27}`) item 1 is what Conjecture E needs.

**What is not conjectured.** Item 1 does not claim that all but `O(1)` members are "full": the
1-anchor centres have members avoiding the anchor whose locator value at the anchor is an affine
function of their product (`Z_T(y) = a + b Z_T(0)`); they are members of the same `(1,{y})`-rational
centre but lie in many product classes. "After discarding `O(1)` members" (theory note, Step A) is
therefore too strong; the right statement is about the centre, not the members.

## 2. Census (task 2)

Method (`inv_census_run.py`, `inv_census_lib.py`): exact list profiles over `F_p`,
`p = 15*2^27 + 1`, via all `binom(n,k)` interpolants; seeds = best rational classes of every type
`(a, b)` with `a + b = r + 1`, product centres, anchored product centres, perturbations, uniform
random words; steepest-ascent hill climbing on single coordinates. Every reported maximiser was
**re-realised** over a 61-bit prime and over `P1` (`inv_census_verify.py`: solve the linear system
"`w|_A` is a codeword on `A`" for the recorded agreement sets, take a random solution, recompute
the exact list): all reproduce exactly (`inv_census_verify.out`), so none is a small-prime accident.
Apolar data (`apolar()` in `inv_census_lib.py`): `d_1`, `b`, multiplicities of `0, infinity`,
roots in `G`, whether `g_1` is G-split. Search values are **lower bounds** (COMPUTED); exact values
are marked.

| cell (n, k, agreement) | best found | structure of best (apolar) | best structured value | status |
|---|---:|---|---|---|
| 16, 8, k+1 | **715** exact | product class, `g_1 = XY`, `b = 0`, unique type | 715 | exhaustive (profile) |
| 16, 8, k+2 | >= 13 | **rational (2,2) + 1 anchor at `-1`** (length 5 > generic 4, so invisible to `g_1`) | 12: product + 2 antipodal anchors (`g_1 = XY(X-z^2)(X-z^10)`, `b = 1`) | search (profile had 8) |
| 16, 8, k+3 | 3 exact | rational (0,4), (2,2), R(8) | 3 | exact (profile, in tree) |
| 16, 4, k+1 | **273** | product class only | 273 | non-degenerate exhaustive (profile, p62); degenerate centres: targeted search max 191 |
| 16, 4, k+2 | **>= 21** | **rational (2,2) + 3 anchors** = 3 points of a `mu_4`-coset (e.g. `{z^3, z^7, z^15}`); length 7 > generic 6, so `g_1` is non-split (no root of unity); rigid | product + 4 anchors: 14; U(8) = 7 (`g_1 = X^2 Y`) | search; type (2,2) beats type (1,1) |
| 16, 4, k+3 | >= 6 | rational (2,2) + an antipodal anchor pair (`g_1 = X^2Y^2(X-y)(X+y)`, `b = 2`), or + 4 anchors | R(8) = 5 (`g_1 = X^2Y^2(X+1)`, `b = 1`) | search |
| 16, 2, k+1 | 35 | product class | 35; packing bound 37 | search (3000 restarts) |
| 16, 2, k+2 | **>= 10** | **sporadic**: exhaustive rank test (`inv_min_gsupport_16_2_2.out`): no representation "rational `(a,c)` + anchors" of length `<= 10`; the shortest (length 11) is the error vector of a 5-rich line, i.e. no structure | 9: product + 6 anchors (among the top list); 8 by anchored search | search |
| 16, 2, k+3 | >= 4 | rational (2,2) + 2 or 5 anchors | 4 | search |
| 32, 2, k+1 | 155 | product class | 155; packing bound 160 | search (1500 restarts) |
| 32, 2, k+2 | **>= 22** | **no structure detected** (generic stratum, no unique `(a,c)` + anchors representation; no antipodal structure) | | search |
| 32, 2, k+3 | >= 8 | rational (2,2) + 3 anchors, `b = 3`, G-split | rational (0,4): 7 | search |
| 32, 4, k+1 | 6293 | product class | 6293 | search |
| 32, 4, k+2 | **>= 58** | **product class + 10 anchors**: `g_1 = XY prod_{10 y}(X - y)`, `d_1 = 12 < 14`, `b = 9`, G-split | 58 | search: structured wins |
| 32, 4, k+3 | >= 29 | **pure rational (2,2)**: `g_1 = X^2Y^2`, `b = 0` | 29 | search: structured wins |
| 32, 8 and 32, 16, any | not searched | (`binom(32,8)` interpolants per step is beyond this toolkit) | | Theorem R1 does not bite at `n = 32` |

**Findings.**
1. At agreement `k+1` the product class is the best found in every cell, and is the unique
   maximiser where exhaustive data exist; Theorem R1 makes this a theorem for `n >= 64` (rate 1/2).
2. **Hidden structure in the generic stratum.** When the shortest "rational type `(a,c)` + anchors"
   representation of a centre is longer than `floor((N+1)/2)`, the minimal apolar generator `g_1`
   is a different, non-split form and hides the structure. The test of `inv_structure_detect.py`
   (for each `(a,c)`, the middle segment `Phi(X^i)`, `a <= i <= N-1-c`, must be an exponential sum
   over the anchor set; compute its minimal annihilator and test splitting over `mu_n`) recovers it:
   the 21-lists at `(16,4,k+2)` are **rational (2,2) + 3 anchors**, the anchors being three points of
   a `mu_4`-coset (`{3,7,15}`, `{7,11,15}`, `{5,9,13}`, `{0,4,8}` in exponents); the 13-list at
   `(16,8,k+2)` is rational (2,2) + the anchor `-1`; the `k+3` maximisers are rational (2,2) plus
   antipodal anchor pairs. (`inv_structure_detect.out`; the 21-list was also checked by an
   exhaustive rank test, `inv_min_gsupport.py`: no representation of length <= 6, one of length 7.)
3. **REFUTED: "the maximal list at agreement `k+2` is attained by product class plus anchors"**:
   at `n = 16` type (2,2) plus anchors beats type (1,1) plus anchors (21 > 14, 13 > 12). The
   correct structured class at `r >= 2` is "rational of **some** type plus anchors", with anchors
   tending to form partial fibres (cosets of `mu_2`, `mu_4`), the shape of a reserved fibre.
4. **Structure wins in every cell with `k >= 4`.** The only maximisers with no detected structure are
   at `k = 2` (codewords are lines), agreement `k+2`: 10 at `n=16`, 22 at `n=32`, rigid (solution space
   = code + one dimension), generic stratum, no antipodal structure, no unique short representation.
   They grow roughly like `0.7 n` in the data. For the 10-list the exhaustive rank test shows that no
   representation of length `<= 10` exists (the shortest, of length 11, is the error vector of a
   5-rich line), so it is genuinely unstructured; Conjecture IC therefore needs
   `c_0 >= log 10/log 16 = 0.83`, and `c_0 >= log 22/log 32 = 0.89` if the 22-list is unstructured too.
5. At `n = 32`, rate 1/8, the best centre at `k+2` is a product class with 10 anchors (58 codewords;
   `j (1-rho)^j` is maximal near `j = 1/rho = 8`); its anchor exponents
   `{0,8,16,24} cup {5,21} cup {9,25} cup {2,26}` contain a full `mu_4`-coset and two antipodal pairs,
   again the shape of reserved fibres. At `k+3` the best is a pure rational (2,2) class (29).
   Every recorded configuration (top 40 per cell) whose `d_1` lies below the generic stratum has a
   G-split `g_1` (`inv_gsplit_check.py`, `inv_gsplit_check.out`: 15 cells, 0 exceptions).
6. The structured families of the profile report have G-split generators exactly when their
   `d_1 <= floor((N+1)/2)`: `U(8)` has `g_1 = X^2 Y` (`b = 0`), `R(8)` at rate 1/4 has
   `g_1 = X^2Y^2(X+1)` (the free site of the reserved fibre is an anchor, `b = 1`), but at rate 1/2
   `R(8)` lies in the generic stratum (`d_1 = 4`) and its structure is invisible to `g_1`
   (`inv_alkindi_type.py`). So "G-split `g_1`" is a usable invariant only below the generic stratum.

## 3. The inverse theorem at agreement k + 1

### 3.1 Local structure: involutions

For `R in C(G, e-2)` put `(A_R, B_R, C_R) = (Phi(Z_R), Phi(X Z_R), Phi(X^2 Z_R))`. The raw members
containing `R` are `R cup {x, y}` with `Q_R(x,y) := A_R xy - B_R(x+y) + C_R = 0`. Let
`m_R` be their number.

**Lemma 3.1 (types) PROVED.** Exactly one of: (null) `A=B=C=0`; (star) `B^2 = AC`, not null:
`Q_R = A(x-beta)(y-beta)`; (involution) `B^2 != AC`: the raw members through `R` are the 2-cycles
inside `G \ R` of the Moebius involution `g_R(x) = (Bx - C)/(Ax - B)`. Involution subtypes:
`B = 0` (**c/x**: `g_R(x) = (C/A)/x`), `A = C = 0` (**-x**), otherwise **other**.
In types null and star, `Phi` lies in the span of at most `e - 1` evaluations at points of `G`
(a codeword within distance `e - 1`).

**Lemma 3.2 (member formulas) PROVED.** Let `T` be a raw member, `Phi = sum_{x in T} c_x ev_x`,
`nu_T(x) = c_x Z_T'(x)`, `mu_T(x) = x nu_T(x)` (`= x^2 u_T(x) Z_T'(x)`). For `R = T \ {x, y}`:
`A_R = (nu(x) - nu(y))/(x-y)`, `B_R = (mu(x) - mu(y))/(x-y)`,
`C_R = (x^2 nu(x) - y^2 nu(y))/(x-y)`, and `B_R^2 - A_R C_R = nu(x) nu(y)`.
Proof: partial fractions `X^i/((X-x)(X-y))` for `i = 0, 1, 2` and `Phi(Z_T) = 0`.
Consequently, for an **exact** member `T` (all `nu_T != 0`) every `R = T \ {x,y}` is of involution
type; it is c/x iff `mu_T(x) = mu_T(y)`; it is -x iff `y = -x` and `nu_T(x) = nu_T(-x)`; the two
cannot happen together. (COMPUTED check: `inv_r1_verify.py`, 0 mismatches over all pairs of all
exact members of 13 test centres on `mu_16`, `k = 8, 4`.)

**Lemma 3.3 (circle lemma) PROVED (char 0).** A Moebius involution with two 2-cycles inside the
unit circle `S^1` maps three points of `S^1` into `S^1`, hence preserves `S^1`. The involutions
preserving `S^1` are `z -> c/z` (`|c| = 1`) and `g_p(z) = (p - z)/(1 - p_bar z)` (`|p| != 1`); the
2-cycles of `g_p` on `S^1` are exactly the pairs `{a, b}` whose chord passes through `p`
(`a + b = p + p_bar ab`), and those of `c/z` are the chords of one parallel class.
So: 2-cycles of a non-dihedral involution inside `mu_n` = chords of the regular `n`-gon through one
point `p != 0` off the circle.

**Lemma 3.4 (involution lemma, weak form IL_5) PROVED (char 0, all n = 2^nu).** A point
`p not in {0} cup S^1` lies on at most 5 chords of the regular `2^nu`-gon. Hence every 'other'
involution has at most 5 two-cycles in `mu_{2^nu}`.
*Proof.* `p in Q(zeta_n)` (two chords determine it). Write `K = Q(zeta_n)`, `K' = Q(zeta_n^2)`,
`p = p_0 + p_1 zeta` (`p_i in K'`), every `a in mu_n` as `alpha` or `alpha zeta` with
`alpha in mu_{n/2}`, and compare `1`- and `zeta`-coordinates of `a + b = p + p_bar ab`:
(even, even) chord: `alpha beta = -p_1 zeta^2/p_bar_1`, `alpha + beta = p_0 + p_bar_0 alpha beta`;
(odd, odd): `0 = p_0 + p_bar_0 alpha beta zeta^2`, `alpha + beta = p_1 + p_bar_1 alpha beta`;
(even, odd): `alpha - p_bar_1 alpha beta = p_0`, `beta - p_bar_0 alpha beta = p_1`.
If `p_1 != 0` and `p_0 != 0`: at most one (e,e) chord, at most one (o,o) chord, and eliminating
`beta = p_1/(1 - p_bar_0 alpha)` gives the nonzero quadratic
`p_bar_0 alpha^2 - (1 + |p_0|^2 - |p_1|^2) alpha + p_0 = 0`, so at most two (e,o) chords: at most 4.
If `p_0 = 0`, rotate by `zeta^{-1}` (a symmetry) to reach `p_1 = 0`. If `p_1 = 0` (`p in K'`): (e,o)
chords force `|p| = |alpha| = 1`, excluded; (o,o) chords are the single diameter
`{alpha zeta, -alpha zeta}` with `alpha^2 = p_0/(p_bar_0 zeta^2)`; (e,e) chords are the chords of
the `n/2`-gon through `p`. Descending, the extra chords are diameters of the line `0p`, of which
there is at most one in total; the descent ends at a level of the first kind (`<= 4`) or at
`n' <= 4` (where a point off `S^1 cup {0}` lies on at most one chord). Total `<= 4 + 1`. QED.

**Computation 3.5 (strong form IL_3) COMPUTED (char 0, n <= 256).** `inv_involution_lemma.c`
enumerates every involution determined by two disjoint pairs in `mu_n` modulo a 61-bit prime
`P = 1 mod n`. Maximum number of 2-cycles: c/x type `n/2`, -x type `n/2`, other **3**, for
`n = 8, 16, 32, 64, 128, 256` (histograms in `inv_involution_lemma.out`). The reduction is
faithful: modulo `P` the type c/x, the type -x and non-degeneracy are detected exactly as in
characteristic 0 (`B = ab - cd` vanishes mod a prime above `P` iff `ab = cd`; a -x type mod `P`
forces genuinely antipodal pairs; two disjoint pairs never give a degenerate relation), and
reduction can only add 2-cycles. So the char-0 statement follows for these `n`; it also holds over
the specific `F_P` used. When this note was written IL_3 for all `n` was **CONJECTURED**.

**Update 2026-12-17 (swarm lane 18): IL_3 is PROVED and kernel-checked for every `n = 2^nu` in
characteristic 0** (`ArkLib/Research/ProximityGap/Frontier/_S16L18InvolutionLemmaThree.lean`,
theorem `card_chords_le_three_charZero`, standard axioms only, no `native_decide`). Prior art: for
points inside the circle the bound is the case `n = 2^nu` of B. Poonen and M. Rubinstein, *The
number of intersection points made by the diagonals of a regular polygon*, SIAM J. Discrete Math.
11 (1998) 135-156, arXiv:math/9508209 (at most three diagonals through an interior point other
than the centre when `n` is even and `6 not | n`; the case `6 not | n` goes back to Bol and to
Heineken and Harborth). The points outside the circle and the algebraic form over any field of
characteristic 0 are what the Lean file adds. The step of Theorem R1 that uses IL_c ("an `R` of
type other lies in at most `c` raw members") is kernel-checked there too, for `c = 3`, as
`card_rawMembers_le_three` (any linear functional `Phi` on `F[X]`, characteristic 0). Consequently the `c = 3` column of Corollary R1
below no longer depends on the range `n <= 256` of this computation; it still rests on the written
proofs of Theorem R1 and Corollary R1, which are not formalised, and it is a characteristic-0
statement about lists at agreement `k + 1` only. Exact bad primes for small `n` are in
`docs/kb/swarm-2026-12-16/reports/lane-18.md`, Section 1.4.

### 3.2 From local to global: the level-set lemma

**Lemma 3.6 PROVED.** Let `T` be an exact member and `L subset T` a set on which `mu_T` is
constant. Then `Phi in span(ev_0, ev_infty) + span(ev_x : x in T \ L)`; in particular
`j(Phi) <= e - |L|`.
*Proof.* The rational functional `Phi_T = ev_0 - Z_T(0) ev_infty` has `T` as a member and
`mu^{(Phi_T)}_T == -Z_T(0)` is constant (`Z_{T\x}(0) = -Z_T(0)/x`). Subtracting the right multiple
of `Phi_T` kills every coefficient `c_x`, `x in L`. QED.

**Lemma 3.7 PROVED.** Let `Phi = alpha ev_0 + beta ev_infty + sum_{y in J} gamma_y ev_y` with `J`
minimal (`|J| = j >= 1`). For an exact member `T`:
(a) if `J subset T` ("full"): `mu_T` is constant on `T \ J` and takes on `J` values different from
that constant; the full exact members satisfy `prod T = -beta/alpha` (`alpha != 0`), so there are
at most `P_J := max_c #{T supseteq J : prod T = c}` of them;
(b) if `J not subset T` ("non-full"): every level set of `mu_T` has size `<= min(j, e - j)`.
*Proof.* Expanding `ev_0`, `ev_y` in the basis `{ev_x : x in T} cup {ev_infty}` gives, for
`x in T \ J`, `mu_T(x) = -alpha Z_T(0) + sum_{y in J \ T} gamma_y Z_T(y) x/(y - x)`. In case (b)
the second term is a rational function of exact degree `|J \ T|`, so each value is taken at most
`|J \ T|` times on `T \ J`; adding the `|J cap T|` remaining points gives `<= j`; Lemma 3.6 and
minimality give `<= e - j`. In case (a) a point of `J` with the bulk value would, by Lemma 3.6,
produce a representation with `j - 1` anchors. QED.
(COMPUTED check, `inv_r1_verify.py`: for product + j random/tuned anchors on `mu_16`, `k = 8, 4`,
`j = 1..4`, the full members' bulk level set has size exactly `e - j` and non-full members have
all level sets of size `<= 1` when `j = 1`.)

### 3.3 Theorem R1

Let `c` be a valid constant in the involution lemma (`c = 5` always; `c = 3` for `n <= 256`).
Put `C = binom(n, e-2)`, `lambda_j = min(j, e-j)`, `nu_j = e(e-1-lambda_j)/2`,
`L_2 <= binom(n,k)/binom(k+2,2)` (codewords at agreement `>= k+2`; a `k`-subset lies in at most one
agreement set).

**Theorem R1 PROVED (char 0; any field for which IL_c holds).** If `Phi` is not rational and
`J` is a minimal anchor set, `|J| = j >= 1`, then
```
L(Phi) <= max(0, P_J (1 - (j(e-j) - j)/nu_j)) + c C / nu_j + L_2 .
```
*Proof.* `L = #exact + #short`, `#short <= L_2`. For an exact member `T` let `nu(T)` be the number of
pairs `{x,y} subset T` with `T \ {x,y}` of type other. Each other-type `R` lies in at most `c` raw
members, so `sum_{T exact} nu(T) <= c C`. By Lemmas 3.2 and 3.7 a non-full exact member has at most
`e(lambda_j - 1)/2` c/x pairs and at most `floor(e/2)` -x pairs, so `nu(T) >= nu_j`; a full one has
`nu(T) >= j(e-j) - j`. Hence `F (j(e-j) - j) + M_nf nu_j <= c C` with `F <= P_J`. QED.

**Corollary R1 (thresholds) PROVED + COMPUTED.** Taking the maximum over `j` (exact class counts by
Ramanujan sums, `P_J <= P_1` for `j = 1`, `<= P_2` for `j >= 2`, `<= binom(n-j, e-j)`;
`inv_r1_bound2.py`, output `inv_r1_bound2.out`), every non-rational centre has `L < P(n,k)`,
so **the maximum list at agreement `k+1` is `P(n,k)` and is attained only by product-class
centres**, in characteristic 0, for:

| rate | PROVED with `c = 5` (all `n`) | with `c = 3`: PROVED for `n <= 256`, CONDITIONAL on IL_3 beyond | ratio `max_j B_j/P` at `n = 2^30` |
|---|---|---|---:|
| 1/2 | `n >= 128` (ratios 0.831, 0.671, 0.587 at 128, 256, 512) | `n >= 64` (0.905 at 64: proved) | 0.500 |
| 1/4 | `n >= 1024` (0.911) | `n >= 512` (0.946; conditional) | 0.750 |
| 1/8 | `n >= 8192` (0.955) | `n >= 4096` (0.972; conditional) | 0.875 |
| 1/16 | `n >= 65536` (0.977) | `n >= 32768` (0.985; conditional) | 0.9375 |

(Exact class counts for `n <= 512` in `inv_r1_bound2.out`; main-term form for larger `n` in
`inv_r1_thresholds.out`, with an error `<= n^2 2^{-n/2}` in the class counts; for `n > 2^16` the
maximum over `j` is `B_1` because `P_2 + c C/nu_{e/2} < B_1`.)

Asymptotically `max_j B_j / P -> 1 - rho` (`P_1/P -> e/n`, the other terms are `O(1/(rho^2 n))`),
and one-anchor centres have `L >= P_1 ~ (1 - rho) P`: **the gap is sharp**: the second largest list
at agreement `k+1` is `(1 - rho + o(1)) P`, attained by product class plus one anchor.

### 3.4 Stability form and the apolar corollary

**Corollary R1' PROVED (char 0).** Let `n >= n_0(rho, eps)` (explicitly: `max_j B_j` computed with
`P_J <= (1-rho)^j P (1+o(1))`). If `L(Phi) > eps P(n,k)` then
`Phi = alpha ev_0 + beta ev_infty + sum_{y in J} gamma_y ev_y` with
`|J| <= log(2/eps)/log(1/(1-rho)) + 1`, `g_1 = XY prod_{y in J}(X - yY)` (G-split, `b = |J|`), and all
but `O(P/(rho^2 n))` members are product-class members containing `J`.
*Proof.* Theorem R1 with `F <= P_J`, `P_J/P <= (e/n)^j (1 + o(1))`, and the non-full term
`c C/nu_j = O(P/(rho^2 n))` uniformly in `j`; `|J|` small makes the decomposition unique
(`d_1 = |J| + 2 < (N+1)/2`), so `g_1` is as stated. QED.
In particular a centre whose `g_1` is not G-split with `d_1 < (e+2)/2` needs `j >= e - d_1`
anchors (two decompositions of total length `<= e+1` coincide), hence has
`L <= (1-rho)^{e - d_1}(1+o(1)) P + 4cC/(e(e-2)) + L_2
<= ((1-rho)^{(1-rho)n/2 - 1} + O(1/(rho^2 n))) P`:
item 3 of Conjecture IC holds at `r = 1` with `n^{c_0}` replaced by `o(P)` (explicitly as above).

### 3.5 Quotient rigidity at the crossing levels (rate 1/2)

The proof of Theorem R1 uses only Lemmas 3.1-3.7 (valid for every evaluation set) and the
involution lemma for the points used. On the punctured quotient `D = mu_s \ {1}` (the setting of
`R(s)`: code `RS[D, s/2]`, agreement `s/2 + 1`) the class counts are subset-sum counts in
`Z/s \ {0}` (`inv_r1_punctured.py`, outputs `inv_r1_punctured.out`, `inv_r1_punctured_128_256.out`):

| `s` | `R(s)` | `max_j B_j / R(s)`, `c = 3` | `c = 5` | conclusion |
|---|---|---:|---:|---|
| 32 | 8,287,155 | 1.453 | 2.264 | not decided |
| 64 | 13,449,656,342,106,051 | **0.9001** | 1.2355 | rigid with `c = 3` |
| 128 | 9.068e34 | **0.7106** | **0.8283** | rigid, unconditional in char 0 |
| 256 | 1.109e73 | **0.6082** | **0.6688** | rigid, unconditional in char 0 |

**Theorem Q PROVED (char 0) / COMPUTED (`F_{P1}`, `F_{P2}`).** At rate 1/2 and `s = 64, 128, 256`,
the largest list of the punctured quotient problem at agreement `m+1` is `R(s)`, attained only by
product-class centres, and every other centre has at most `0.901, 0.711, 0.609` times as many
codewords. Over `F_{P1}` and `F_{P2}` this holds for `s = 64, 128, 256` because IL_3 was verified
modulo `P1` and `P2` there (`inv_IL_P{1,2}_n{64,128,256}.out`: other-type maximum 3, histograms
identical to characteristic 0). The same holds unpunctured
(`U(s)`). This is the quotient step (B) of the profile report for the rate-1/2 crossing level
`s* = 64`, for its `r = 1` part (no anchors); it does not touch Step A. At rate 1/4 the same
method does not decide the crossing level `s* = 64` (ratio 2.45 with `c = 3`; 3.94 at `s = 32`,
`inv_r1_punctured.out`), and at rates 1/8, 1/16 (`s* = 128`) it is further away still
(unpunctured ratios 4.62 and 14.18 at `n = 128`, `inv_r1_bound2.out`); there the quotient
rigidity remains open.

### 3.6 Characteristic p

Lemmas 3.1, 3.2, 3.6, 3.7 and the counting are field-independent; only the involution lemma uses
characteristic 0 (through the circle). In `F_p`:
* for `n <= 256` IL can be checked directly (done for `P1, P2`, `n = 64, 128, 256`: constant 3);
* **PROVED: for every `n = 2^nu` and every prime `p = 1 mod n` with `p > 12^{n/2}`, IL_5 holds
  over `F_p`, hence Theorem R1 (with `c = 5`) and Corollary R1' hold over `F_p`; for `n <= 256` the
  same holds with `c = 3`.** Proof: if pairs `3, 4, ...` are 2-cycles mod a prime `frak p | p` of
  the involution defined by pairs 1, 2, the 12-term determinants `D(1,2,i)` (sums of 12 roots of
  unity, `|sigma(D)| <= 12` at each of the `n/2` embeddings) lie in `frak p`, so `p | N(D)` and
  `|N(D)| <= 12^{n/2} < p` force `D = 0`: the configuration is a characteristic-0 one, and the
  type (c/x, -x, other, degenerate) is detected faithfully mod `frak p` (Computation 3.5). E.g. all
  `p > 2^{115}` at `n = 64`, `p > 2^{230}` at `n = 128`.
  This is the "transfer range" `p > n^{O(n)}` of grand-challenge-theory.md Step A;
* for large `n`, **CONDITIONAL** on a Stepanov/Corvaja-Zannier bound
  `#{x in mu_n : g(x) in mu_n} <= c_CZ n^{2/3}` for non-dihedral Moebius involutions over `F_p`
  (`n < p^{3/4}`), Theorem R1 holds with `c = c_CZ n^{2/3}/2`; the non-full term becomes
  `O(c_CZ/(rho^2 n^{1/3})) P`, which at `n = 2^30` and `c_CZ ~ 12` is `0.047 P` (rate 1/2),
  `0.19 P` (rate 1/4): the theorem still bites at rates 1/2 and 1/4, not at 1/8, 1/16.

## 4. What blocks the general case (task 4)

The proof of Theorem R1 has three ingredients. Each has a precise failure beyond `r = 1`.

**(a) Density: local counting cannot see structured lists at `r >= 2`.** The local lemma at
agreement `k + r` lives on `(e - r - 1)`-sets `R`: the members through `R` are the
`(r+1)`-subsets of `G \ R` on the curve
`Gamma_R = {Phi(X^j Z_R prod_i (X - x_i)) = 0, j < r}` in `Sym^{r+1}(P^1)` (for `r = 1`, a
`(1,1)`-curve, i.e. an involution). Even granting a uniform torsion-point bound `c_r` for
non-special curves, the double count gives
`L binom(e, r+1) <= c_r binom(n, e-r-1) + (special R)`, i.e. `L <= c_r (r+1)! n/k^{r+1} P (1+o(1))
= O(P/n^r)`. At `r = 1` this is `O(P/n)` against the dense product class (`P`, density `1/n` among
`e`-subsets), so the special (dihedral) `R` must carry the list, and Lemma 3.6 turns that into
global structure. At `r >= 2` every structured family has density `2^{-Omega(n)}`
(anchored product classes at `k+2`: `P^{c}` with `c` about 0.4-0.6 in the computed cases, e.g.
`58 = P^{0.46}` at `(32,4)`, and top modes `R(s)^{0.51..0.58}` at levels 64-256 in the profile
report; pullbacks `U(n/2)`: about `P^{1/2}`), so a typical `(e-r-1)`-set lies in no member, the bound `O(P/n^r)` is
exponentially above every list that occurs, and no local statistic distinguishes structured from
unstructured centres. In the prize regime (`r = eta n`) the density of an over-budget list is about
`2^{-(1-O(eta)) n}`. **Any proof of Step A at `r >= 2` must be global** (multiplicative/Galois, as
in the norm descent of grand-challenge-theory.md Section 5.2), not a local-to-global count.

**(b) Structure hides in the generic stratum, and sporadic lists exist.** At `r >= 2` the maximisers
are often rational of type (2,2) plus anchors with representation length above `floor((N+1)/2)`
(the 21-list at `(16,4,k+2)` has length 7 > 6): then the Waring decomposition of `Phi` is not
unique, `g_1` is a different non-split form, and no single member's error vector determines the
structure (Theorem R1's level-set mechanism needs uniqueness). Separately, rigid configurations with
no detected structure exist at `k = 2` (10 lines at `(16,2,k+2)`, 22 at `(32,2,k+2)`; for the first,
no "rational + anchors" representation of length `<= 10` exists by exhaustive rank test), so an
inverse theorem at `r >= 2` needs a threshold of at least about `n^{0.83..0.89}`.

**(c) The local lemma itself.** At `r = 1` it is a statement about torsion points on
`(1,1)`-curves (chords of the regular `n`-gon through one point), proved with constant 5 and
computed with constant 3. At `r = 2` the curves `Gamma_R` are intersections of two symmetric
`(1,1,1)`-surfaces; their special components (translates of subtori: `xyz = c`, `x = -y`, ...)
and a uniform bound for the rest are not classified. This is a uniform Manin-Mumford problem for
2-power torsion; for the needed uniformity in `n` no theorem is available, but unlike (a) it is not
the main obstruction.

**(d) Transfer to `F_p`.** The circle argument (Lemma 3.3) has no analogue in characteristic `p`.
For `n <= 256` IL is a finite computation (done for `P1, P2`, `n <= 256`); for large `n` the
substitute is a Stepanov-type `n^{2/3}` bound (CONDITIONAL), which suffices at `r = 1` for rates
1/2 and 1/4 at `n = 2^30` but not at rates 1/8, 1/16 (Section 3.6). For Step A in the prize regime,
the global step must also transfer, and there the only available tool (norm descent) needs
`r/n > log2(2n)/(2 log2 p)`, i.e. `r/n > 0.098` at `p ~ 2^158`, while the predicted thresholds
need `r/n` about `2/s* = 0.008 - 0.03`.

**Summary of the obstruction.** At `r = 1` the extremal family is dense and the inverse theorem
reduces to a uniform torsion-point lemma on `(1,1)`-curves (done). For `r >= 2` the extremal families
are exponentially sparse and coexist with rigid sporadic configurations of polynomial size, so the
missing ingredient is a global classification of centres with exponentially large lists: show that
such a centre is invariant (modulo the code, up to `O(log(Lambda/L))` exceptional fibres) under a
rotation subgroup `mu_h` with `h <= r`. Equivalently: its syndrome is supported, off the exceptional
fibres, on one residue class modulo `h` near the two ends. No current method produces such an
invariance from a list-size hypothesis.

## 5. Scripts and outputs (all in `scripts/probes/list_inverse_theorem/`)

| File | Purpose | Output |
|---|---|---|
| `inv_involution_lemma.c` | IL: max 2-cycles of non-dihedral involutions in `mu_n`, exact mod a 61-bit prime (faithful for char 0, Section 3.1) | `inv_involution_lemma_small.out` (`n = 8..64`), `inv_involution_lemma.out` (`n = 128, 256`) |
| `inv_involution_lemma_gmp.c` | same modulo `P1`, `P2` (GMP) | `inv_IL_P{1,2}_n{64,128,256}.out` |
| `inv_lib.py` | 61-bit field, locators, centre functionals, raw/exact members | - |
| `inv_r1_verify.py` | checks Lemmas 3.1, 3.2, 3.7, IL and the counting inequality on 13 centres each at `(16,8)`, `(16,4)` | `inv_r1_verify.out` |
| `inv_r1_bound.py` | exact class counts (Ramanujan sums, DP-checked), crude Theorem R1 bound | `inv_r1_bound_crude.out` |
| `inv_r1_bound2.py` | `j`-resolved Theorem R1 bound, exact for `n <= 512` | `inv_r1_bound2.out` |
| `inv_r1_thresholds.py` | main-term form for `n` up to `2^30`, thresholds per rate | `inv_r1_thresholds.out` |
| `inv_r1_punctured.py` | Theorem R1 on `mu_s \ {1}` (setting of `R(s)`) | `inv_r1_punctured.out`, `inv_r1_punctured_128_256.out` |
| `inv_census_lib.py`, `inv_census_run.py` | census: exact lists, structured seeds, hill climbing, apolar type | `inv_census_n*_k*_r*.jsonl`, `inv_census_log_*.txt` |
| `inv_census_verify.py` | re-realises each maximiser over a 61-bit prime and over `P1` | `inv_census_verify.out`, `inv_census_verify_n32k4.out` |
| `inv_census_summary.py` | per-cell summary | `inv_census_summary.out` |
| `inv_g1_torsion.py` | factor degrees of `g_1`, roots of unity among its roots | `inv_g1_torsion.out` |
| `inv_alkindi_type.py` | apolar type of `U(8)`, `R(8)` on `mu_16` | `inv_alkindi_type.out` |
| `inv_degenerate_search.py` | targeted search over degenerate centres at `(16,4,k+1)` | `inv_degenerate_search_16_4.out` |
| `inv_benchmark_primes.txt` | `P1`, `P2` in decimal | - |
| `inv_anchored_search.py` | best product class + `j` anchors at `k+2`, `k+3` (hill climb on anchor coordinates only) | `inv_anchored_search.out` |
| `inv_structure_detect.py` | detects "rational type `(a,c)` + anchors" also inside the generic apolar stratum (middle-segment apolar test) | `inv_structure_detect.out` |
| `inv_min_gsupport.py` | exhaustive rank test for the shortest G-supported representation | `inv_min_gsupport_16_2_2.out`, `inv_min_gsupport_16_4_2.out` |
| `inv_gsplit_check.py` | "below the generic stratum implies G-split" over all census records | `inv_gsplit_check.out` |
| (census at `(8,2,k+1)`) | `inv_census_run.py 8 2 1 800 77`, structure test | `inv_census_n8_k2_r1.jsonl`, `inv_structure_detect_n8.out` |
