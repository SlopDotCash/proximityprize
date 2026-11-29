# List inverse theorem on smooth domains: conjecture, exact census, a proof at agreement k+1, and the obstruction

Status: complete for this pass (2026-11-29). Every numerical claim below was produced by a script saved in
`scripts/probes/list_inverse_theorem/`. Labels: **PROVED** (proof written here and checked on small cases by exact computation),
**CONDITIONAL** (on a named hypothesis), **CONJECTURED**, **REFUTED**, **COMPUTED** (exact computation).

## Summary

1. **Conjecture I (Section 2, CONJECTURED).** This is the strongest form consistent with all data. A large list is
   *torus-anchored*. After discarding at most n^C members, every error set T shares the a lowest and c highest
   locator coefficients of Z_{T ∪ W}, for one of at most n^C anchor sets W ⊂ G, with a + c >= κr. In apolar terms,
   X^a Y^c Z_W(X,Y) is apolar to the syndrome. This replaces "rational type" (g_1 = X^a Y^{r+1-a}, b = 0), which is **REFUTED** as the description
   of maximal lists.
   - At r = 2, rates 1/2 and 1/4, the anchored centres beat the rational ones: 8 against 7, with b = 1 and
     g_1 = XY·Z_W.
   - At rate 1/8 on mu_16, the best lists at r = 2 (grid, 8) and r = 3 (exact maximum 6) are small Johnson-saturating
     designs with large balance, and g_1 does not split over {0, ∞} ∪ G (item 2). So the conjecture needs an
     exceptional allowance.
   - In characteristic 0 the shared coefficients force the pullback form: the error sets differ by unions of
     mu_h-cosets (Lemma D, **PROVED**).
2. **Census (Section 3).**
   - **NEW, PROVED:** on mu_16 at rate 1/8 (k = 2), agreement 5, the maximum list is exactly **6**. The previous
     record was 4; the rational maximum is 3. Every maximal configuration (540 at the normalisation used) has
     d_1 = 7, b = 3 (the maximal balance), and g_1 has no root at 0 or infinity (COMPUTED, complete under a proved
     reduction). The witnesses are exact lists in characteristic 0 and modulo two 61/62-bit primes. The upper bound
     is an integral Johnson count.
   - **NEW, PROVED:** at rate 1/8, agreement 4 on mu_16, a list of size **8** exists (previously 7), by a "grid"
     construction with centre w(ζ^m) = ζ^{m mod 4}. It works in every field containing mu_16.
   - The other mu_16 cells are bracketed. Where exact values are known, the maximisers are product classes at r = 1
     and anchored product classes at r = 2.
   - mu_32 at agreement k+1, rate 1/2: the product class (17,678,835) is the unique maximiser except possibly for
     centres with two or more product-anchor decompositions (CONDITIONAL on Lemma P, which is COMPUTED for
     n <= 256).
   - mu_32 at agreement k+2, rate 1/2: a one-anchor product centre has a list of at least **1,342** (COMPUTED in
     characteristic 0), more than the quotient family U(16) = 715. The anchor modes come from multiplicative
     relations among the numbers 1 - ζ^a.
3. **Theorem A (Section 4, CONDITIONAL on Lemma P: P_nd(n) <= 3; Lemma P is COMPUTED in characteristic 0 for
   n <= 256 and holds over F_p for p > 12^{n/2}).** Take agreement k+1 and any centre w. Every codeword at agreement
   exactly k+1, apart from at most θ_far(n,k) = [3C(n,e-2) + 2(h-3)C(n,e-3)/(e-2)]/C(e,2) of them, lies in a product
   class of an *anchored product centre*: w ≡ α/x + βx^k + u (mod RS[k]) with |supp u| <= e-3. The member's error
   set contains supp u, and its agreement set has a prescribed product. So any centre with more than θ_far members
   is an anchored product centre. This applies from n = 16 at rate 1/2 (693 < 715), n = 128 at rate 1/4, n = 512 at
   rate 1/8 and n = 2048 at rate 1/16. The proof is local: involutions on the 2-cycles of an (e-2)-set, a saturation
   lemma, and a consumption lemma for closer codewords.
4. **Obstruction (Section 5).**
   - The proof works only at r = 1. There the local object is a Moebius involution, and its 2-cycles on mu_n are
     classified (P_nd = 3).
   - For r >= 2, counting over pairs of error positions gives only a Johnson-type bound (Lemma R2), and no local
     type separates structured from unstructured members. That bound is far above every known structured list: on
     mu_32 at r = 2 it is 2.48·10^6 against 1,342.
   - Higher-order local pencils need the classification of pencils with many completely split fibres on mu_n, which
     is the transfer wall of the theory note (§5.3, §7D). Even with such a classification, the counting loses against
     the structured families in the prize regime.
   - Lemma P over F_p at n = 2^30 is itself the smallest instance of the transfer wall.

## 0. Setting and notation

F ⊇ G = mu_n, n = 2^ν. C = RS[F, G, k], N = n - k, agreement t = k + r, error radius e_r = N - r (we write
e = e_1 = N - 1). The syndrome functional of a word w is Φ(P) = Σ_{x∈G} w(x)·x·P(x) on V_{N-1} = F[X]_{<=N-1}; it
satisfies Φ(X^i) = s_{i+1} (grand-challenge-theory.md §2). A codeword lies within distance j of w, with error support
S (|S| = j), iff Φ vanishes on Z_S·V_{N-1-j}. List members are the minimal such S. Apolar ideal (g_1, g_2) with
d_1 + d_2 = N + 1, and balance b = d_1 - r - 1 (computed by Hankel kernels, `pgtools.structure`).

Two structural families recur.

- **Product classes (U(s) at h = 1).** The centre x^k + c/x has Φ = λ_0 ev_0 + λ_∞ ev_∞, g_1 = XY and b = 0. The
  members are the error sets T whose complement has prescribed product. The maximal size is
  PC(n,k) = max_c #{(k+1)-subsets of Z/n with sum c} (exact Ramanujan-sum formula, checked by DP for n <= 64).
- **Anchored product centres.** w ≡ α/x + βx^k + u (mod RS[k]) with u supported on an anchor set W ⊂ G. Then
  Φ = λ_0 ev_0 + λ_∞ ev_∞ + Σ_{y∈W} μ_y ev_y, and when 2 + |W| <= (N+1)/2 we have g_1 = XY·Z_W and b = |W| - (r - 1).

## 1. Sources read

- grand-challenge-theory.md (§2 languages, §5 sharp conjecture, §7 Step A) in the wt4 tree.
- structured-profile.md (§3 small-quotient census, §5 Conjecture E) and its scripts (`rational_classes.py`,
  `anchored.py`, `richc3.c`, `mobius_cycles.py`). These were imported read-only for the rational-class recheck.
- low-degree-center-list-rigidity.md (norm descent for rational centres).

## 2. The inverse conjecture (part 1)

**Definition.** A *torus-anchored decomposition* of a centre w is a triple D = (a, c, W) with a, c >= 0 and W ⊂ G
such that the binary form X^a Y^c Z_W(X,Y) is apolar to Φ. Equivalently, Φ = Φ_tor + Σ_{y∈W} μ_y ev_y, where Φ_tor
vanishes on every monomial X^i with a <= i <= N-1-c. That is, w ≡ (a Laurent polynomial with exponents in
[-a,-1] ∪ [k, k+c-1]) + (values on W) modulo RS[k]. Its *depth* is a + c. A member T is *D-shaped* if the monic
polynomial Z_{T∪W} has a fixed vector of its a lowest and c highest coefficients (the same vector for all D-shaped
members). Equivalently, Π(T ∪ W) and the power sums p_j(T ∪ W) for 1 <= j < c and p_{-j}(T ∪ W) for 1 <= j < a
are fixed.

**Conjecture I (torus-anchored inverse conjecture) [CONJECTURED].** For every rate ρ there are constants C, κ > 0
with the following property. Take any n = 2^ν, any r >= 1 and any centre over a field of characteristic 0 (or of
characteristic p above the transfer bound p > (2n)^{n/2}). Then there is a family 𝒟* of at most n^C torus-anchored
decompositions D = (a, c, W), each of depth a + c >= κr and with |W| <= e_r - 3, such that all but at most n^C
members of the list at agreement k + r are D-shaped for some D ∈ 𝒟*.

Two restrictions that would be natural are deliberately absent.

- No bound |W| = O(r). At r = 1 a product centre with j anchors keeps a list of size about PC(G \ W), exponential
  for every fixed j (Section 4).
- "A single decomposition" is not required. Theorem A allows several decompositions, and two of them can only
  coexist with anchor sets of total size >= e.

The large lists are then those whose D-classes are large. The class size decreases with |W| and with the depth.

Remarks.

- **(I.1) Equivalence with the task's form.** D-shaped members share a + c - 1 consecutive end coefficients of
  Z_{T∪W}. By **Lemma D (PROVED, characteristic 0)**, if two {0,1}-vectors on mu_n have equal power sums p_1..p_m,
  their difference is invariant under multiplication by mu_h, where h = 2^{⌊log2 m⌋+1}. The proof: Σ v_x x = 0 forces
  v_x = v_{-x}, because {ζ^j : j < n/2} is a Q-basis of Q(ζ_n); then fold through x ↦ x^2 and induct. Hence the
  D-shaped error sets T ∪ W differ by unions of fibres of x ↦ x^h with h ≍ max(a, c). This is exactly a pullback of a
  quotient list at level s = n/h, with a reserved part (the points of W that are errors) and anchor sites (the
  points of W that are agreements). Over F_p the same step is the norm descent of theory §5.2 and needs its band.
  When max(a, c) = 1 there is no reduction of level (h = 1). The list is then a sublist of a product class, cut out
  by anchor-value conditions Z_{G\T}(y) = v_y. Their coincidences are multiplicative relations among the numbers
  y - x (cyclotomic units), not power-sum relations. These are the "signed modes" of the in-tree constructions;
  on mu_32 a single mode has 1,342 members (Section 3.2). Conjecture I asserts only that members are D-shaped, a
  necessary condition, not that a whole D-class lies in the list.
- **(I.2) The known families are D-shaped.**

  | family | a | c | W | depth vs r |
  |---|---|---|---|---|
  | U(s) | h | 1 | ∅ | a + c = r + 1 |
  | R(s) (Al Kindi) | h | h | {x_0} | 2h = r + 1 |
  | in-tree anchored witnesses at level s* | h* | h* | {x_0} ∪ anchor fibre | a + c = r + 1 - g, gain g < h* |
  | product + spikes at h = 1 | 1 | 1 | spikes | a + c = 2 >= r for r <= 2 |

  For R(s), Z_{T∪W} = (X - x_0)·M(X^h); for the anchored witnesses, T ∪ W is the base reserved member.
  - The polynomial part of the R(s) centre has syndrome supported on the first h and last h coordinates, and the
    spike at x_0 adds ev_{x_0}. Hence X^h Y^h (X - x_0Y) is apolar.
  - It is g_1 (with b = 1) only when its degree 2h + 1 is below (N+1)/2. Checked (`reserved_structure.out`): R(8) on
    mu_16 at rate 1/4 has g_1 = X^2Y^2(X - x_0Y), d_1 = 5, b = 1.
  - At rate 1/2 the same form has degree 5 > (N+1)/2. It is then apolar but is the second generator (d_1 = 4,
    b = 0, g_1 without torus roots).
  - So the conjecture is stated with "apolar to X^aY^cZ_W", not "g_1 = X^aY^cZ_W".
- **(I.2b) Checked structure of the best known lists at agreement k+2 on mu_16 (COMPUTED).**
  - The anchored 8-lists at rates 1/2 and 1/4 have d_1 = 4, b = 1 and g_1 = X·Y·Z_W, where W is the pair of anchor
    sites (`anchored_structure.out`).
  - The anchored 7-list at rate 1/8 has d_1 = 7, b = 4 and g_1 = X·Y·Z_W with |W| = 5.
  - Every member of these lists has the same torus trace for (a, c, W) = (1, 1, W): the lists are D-shaped
    (`dshape_test.out`).
  - Existence of an apolar form X^aY^cZ_W is not enough by itself. Above degree d_2 such forms are cheap: every
    sampled sporadic 6-list at rate 1/8 has some of degree 9, with |W| <= 6. Yet its six members have six different
    torus traces for every one of them. That is why the conjecture asks for D-shaped members, not just a
    decomposition. The run over all 540 maximal 6-lists is reported in `dshape_all.out`.
- **(I.3) Why "rational type" is the wrong normal form.**
  - At r = 2 (mu_16, rates 1/2 and 1/4) anchored product centres beat every rational centre: 8 against 7
    (profile, [C]). There b = 1 and g_1 = XY(X - y_1Y)(X - y_2Y) has roots in G.
  - At r = 3, rate 1/8, the maximal list is 6 (Section 3). It is attained only by centres with d_1 = (N+1)/2
    rounded down and b = 3, which have no torus-anchored decomposition of positive depth with small W.
  - So "every maximal list is of rational type" (theory §7 Step A, first test) is **REFUTED** for small lists. The
    conjecture needs the exceptional allowance n^C.
  - For the linear-regime benchmarks (B = n, 2n) the allowance n^C is too generous. The application of Conjecture E
    needs the exceptional part to be o(n) at r ≍ n/32. This holds heuristically, since sporadic configurations at
    large r have O(1) size (Section 5.5), but it is unproved.
- **(I.4) What is proved.** At r = 1, Theorem A gives Conjecture I with depth 2 >= κr (κ = 2), W = W(c') with
  |W| <= e - 3, and the shape "product of the agreement set fixed, W(c') ⊆ T". It is weaker in two respects:
  - the exceptional part is θ_far(n,k) rather than n^C (θ_far is exponentially large, about 8·C(n,e)/k^2, but
    smaller than the product class when k^2 > 8n);
  - the number |𝒟(w)| of decompositions is not shown to be polynomial. It is bounded by the agreement-(k+4) list of
    x·w for RS[k+2].
- **Falsifiers.**
  - A list of size > n^C at some fixed gap r = ηn whose members do not share a + c >= κr end coefficients of
    Z_{T∪W} for any W of size O(r).
  - At r = 1: a centre with more than θ_far members at exact agreement k+1 and no product-anchor decomposition.
    This is impossible by Theorem A under Lemma P.

## 3. Exact census (part 2)

Methods.

- `pnd_char0.c`: exact cyclotomic arithmetic.
- `k2_five2.c`, `k2_t5_census.c`: exhaustive line-arrangement searches for k = 2, normalising two codewords to
  c_1 = 0, c_2 = x - 1. Feasibility is decided exactly by choosing one agreement class per point.
- `verify_k2_five.py`, `analyze_k2_configs.py`: independent rebuild in two primes and in C.
- `integral_johnson.py`: integer convexity.
- `theoremA_*.py`.

Arithmetic is exact modulo p62 = 4611685941117976577 and p61 = 2305842979148922881 (both ≡ 1 mod 2^32), and in
Z[ζ_16].

**Integral Johnson bound (PROVED).** Let s_x be the number of members agreeing with w at x. Then
Σ_x s_x >= tL and Σ_x C(s_x,2) = Σ_{i<j} |A_i ∩ A_j| <= (k-1)C(L,2). The left side of the second inequality is at
least the balanced value bal(n, tL). For k = 2, a point lies on at most ⌊(n-1)/(t-1)⌋ members, since they meet
pairwise only there. Output: `integral_johnson.out`.

**Reduction for the k = 2 searches (PROVED).**

- The number of *served* pairs (pairs agreeing with each other and with w at their common point) is at least tL - n.
- With U = C(L,2) - (tL - n) unserved pairs and L - 2U >= 2, two members c_1, c_2 can be chosen that are served
  with every other member.
- Every other member is then determined by its agreement points with c_1 and c_2, or lies on the pencil s(x-1).
  A pencil member must be fixed by an agreement with a determined member; the alternative configurations are
  infeasible by a count of singletons, written out in `k2_t5_census.c`.

### 3.1 mu_16 (n = 16)

| rate | k | r | t | value | structure of the maximisers | status |
|---|---:|---:|---:|---|---|---|
| 1/2 | 8 | 1 | 9 | **715** | product classes only (g_1 = XY, b = 0) | COMPUTED (profile: exhaustive, p61 and p62); PROVED here: every list with > 693 members at exact agreement 9 is anchored-product (Thm A) |
| 1/2 | 8 | 2 | 10 | >= 8 | best known: product + 2 spikes, b = 1, roots of g_1 in {0,∞} ∪ G | COMPUTED lower bound; exact value open |
| 1/2 | 8 | 3 | 11 | 3 | rational (2,2) = R(8) | in tree; integral Johnson <= 6 |
| 1/4 | 4 | 1 | 5 | >= 273 | product classes | COMPUTED: no centre without a codeword within distance 10 exceeds 273 (profile); centres with a codeword within distance 10: open |
| 1/4 | 4 | 2 | 6 | >= 8 | product + 2 spikes | COMPUTED lower bound |
| 1/4 | 4 | 3 | 7 | >= 5 | rational (2,2) | COMPUTED lower bound; integral Johnson <= 64 |
| 1/8 | 2 | 1 | 3 | [35, 37] | product class 35; rational classes of other shapes 7 | lower: construction; upper: point degree |
| 1/8 | 2 | 2 | 4 | **[8, 20]** | **NEW lower bound 8: grid construction** (below); anchored 7; 6-lists give 6 | lower: exact list 8 mod p61, p62 and in every field ⊇ mu_16; upper: point degree |
| 1/8 | 2 | 3 | 5 | **6** | **b = 3 (maximal), d_1 = 7, g_1 with no root at 0, ∞; 0 or 1 root in G**; 14 served pairs + 2 singletons | **NEW. PROVED**: witness exact in char 0 and mod p61, p62; upper bound integral Johnson (L = 7 would need Σ C(s_x,2) >= 22 > 21). Structure COMPUTED (complete at the normalisation) |
| 1/16 | 1 | r | 1+r | ⌊16/t⌋ | constant level sets | trivial |

**Grid construction (NEW, PROVED; `grid_construction.py`, `grid_construction.out`).** Let
w(ζ^m) = ζ^{m mod 4} on mu_16, so w = φ(x^4) is a pullback from level s = 4.

- The four constant codewords ζ^i agree with w exactly on the cosets ζ^i·mu_4.
- The four codewords ζ^{-4j}·x agree with w exactly on the "intervals" {ζ^{4j}, ζ^{4j+1}, ζ^{4j+2}, ζ^{4j+3}}.
- These are identities among roots of unity, so the eight codewords have agreement 4 in every field containing
  mu_16. The exact list at agreement >= 4 (and >= 3) is exactly 8, modulo both primes.
- The two partitions of G are transversal. The agreement graph is K_{4,4}, with each pair meeting at its own point
  of G, so the design is Johnson-saturating.
- Apolar data: syndrome supported on coordinates {3, 7, 11}; d_1 = 7, b = 4; g_1 = Y^3·(quartic with no root in G or
  at 0). The list is a union of two rotation-orbit classes with different torus traces, so it is not D-shaped for a
  single decomposition.
- Generalisation: on mu_n with n = a·b, take w(ζ^m) = ζ^{m mod a}. This gives a constants and b lines with b and a
  agreements respectively; on mu_32 (k = 2) it gives at least 12 members at agreement 4.

Apolar data of the maximal or best known list in each cell (COMPUTED; `rational_structure.out`,
`anchored_structure.out`, `k2_t5_L6_analysis.out`).

| cell (k, t) | best list | type | d_1 | b | g_1 |
|---|---:|---|---:|---:|---|
| (8, 9) | 715 | product class | 2 | 0 | XY |
| (8, 10) | 8 | product + 2 anchors | 4 | 1 | XY·Z_W, \|W\| = 2 |
| (8, 11) | 3 | rational (ties: shapes (0,4), (2,2)) | 4 | 0 | Y^4 (or X^2Y^2) |
| (4, 5) | 273 | product class | 2 | 0 | XY |
| (4, 6) | 8 | product + 2 anchors | 4 | 1 | XY·Z_W, \|W\| = 2 |
| (4, 7) | 5 | rational (2,2) | 4 | 0 | X^2Y^2 |
| (2, 3) | 35 | product class | 2 | 0 | XY |
| (2, 4) | **8** (new; was 7) | grid: pullback centre φ(x^4), two transversal orbit classes | 7 | 4 | Y^3·(quartic, no root in G ∪ {0}) |
| (2, 4), previous | 7 | product + 5 anchors | 7 | 4 | XY·Z_W, \|W\| = 5 |
| (2, 5) | **6 (exact)** | sporadic, not D-shaped | 7 | 3 | no root at 0, ∞; 0 or 1 root in G |

- At r = 1, and wherever the structured (product, rational, anchored) lists are the best known, g_1 splits over
  {0, ∞} ∪ G.
- At the two cells (2, 4) and (2, 5), the best lists are small Johnson-saturating designs (grid: 8; sporadic six
  lines: 6, exact maximum). There g_1 does not split over {0, ∞} ∪ G.
- Both designs live at the Johnson agreement ≈ sqrt(n(k-1)) = 4. At larger n and fixed relative gap their size stays
  O(sqrt n). Conjecture I treats them as exceptional members.

Grid on mu_32 (k = 2; `grid32.out`): exact list 12 at agreement 4 (8 members with 4 agreements, 4 with 8), for both
a = 4 and a = 8.

Details for the new cell (rate 1/8, agreement 5).

- `k2_five2.c` found 5-lists in every slice (about 28,000 configurations).
- `k2_t5_census.c` enumerated 212,079,060 candidate 6-configurations and found 540 feasible ones.
- `analyze_k2_configs.py`: every one has exact list 6 and apolar structure (d_1, b) = (7, 3). In 480 of them g_1 has
  no root in G; in 60 it has one root in G; none has a torus root.
- **All 540 rebuild exactly in characteristic 0** (`char0_rebuild_k2.py`). The served-pair linear system has full
  rank, and its complex solution has the identical pairwise agreement pattern, at exact 16th roots of unity.
- 30 sampled 5-configurations were rebuilt independently and give exact lists 5 or 6 modulo both primes
  (`verify_k2_five.py`).
- A typical maximal list has agreement sets
  (0,1,2,5,9), (0,3,6,10,13), (1,4,7,11,14), (2,3,4,8,12), (5,6,7,8,15), (9,10,11,12,15) (exponents of ζ_16).
  These are six lines pairwise meeting at 14 distinct points of the graph, plus 2 private points.
- The rational-type maximum is 3 for every shape (a, b) (`rational_check_k2.out`, the profile's own script).

### 3.2 mu_32 at agreement k+1

| rate | k | value | status |
|---|---:|---|---|
| 1/2 | 16 | PC = **17,678,835** | **CONDITIONAL on Lemma P (COMPUTED for n = 32).** The product class is attained. Every centre other than product centres and centres with >= 2 product-anchor decompositions has a smaller list. The bounds as fractions of PC: anchor-free 0.758, one anchor 0.872, two anchors 0.814, >= 3 anchors with a single decomposition 0.850 (`theoremA_uniqueness2.out`). Any centre with more than 0.674·PC members at exact agreement 17 is an anchored product centre |
| 1/4 | 8 | >= 876,525 (PC) | Theorem A inapplicable (θ_far = 1.94 PC); exhaustive search not feasible |
| 1/8 | 4 | >= 6,293 | same |
| 1/16 | 2 | [155, 160] | lower: product class; upper: point degree. Exact value open |

Beyond agreement k+1 on mu_32 (one extra data point). At rate 1/2, agreement k+2 = 18, a list of at least
**1,342** exists (COMPUTED, `anchor_mode32.c`, both primes). The centre is the product centre with one anchor value
at y = 1. Its members are the product-class sets A ⊂ G \ {1} with the most popular value of Z_A(1). This beats the
unreserved quotient family U(16) = 715 at that agreement, and its structure is torus-anchored with
(a, c, W) = (1, 1, {1}), consistent with Conjecture I.

Uniqueness at other lengths (same script): at rate 1/2, n = 64, 128, 256, every case except >= 2 decompositions is
below PC. The worst case is one anchor (0.708, 0.610, 0.557). At rate 1/4 the cases with no anchor, one anchor and
two anchors are below PC at n = 256. The case of >= 3 anchors is not covered there.

## 4. Theorem A: the inverse theorem at agreement k+1 (part 3)

**Lemma P (2-cycles of Moebius involutions on mu_n).** P_nd(n) is the largest number of 2-cycles contained in mu_n
of a Moebius involution of P^1 outside D_n = {x ↦ c/x, x ↦ -x}.

- **COMPUTED in characteristic 0: P_nd(n) = 3 for n = 8, 16, 32, 64, 128, 256.** The method is exact cyclotomic
  arithmetic. An involution through two cycles {a,b}, {c,d} has {x,y} as a further cycle iff the 12-term sum
  D = ab(x+y-c-d) + (a+b)(cd-xy) + xy(c+d) - cd(x+y) vanishes in Z[ζ_n]. That is tested by reducing its coefficient
  vector modulo X^{n/2} + 1.
- The search was exhaustive over pairs for n <= 128 and float-guided with exact verification for n <= 256. The two
  modes agree wherever both ran.
  - The float-guided mode is complete. An involution with two cycles on S^1 maps four points of S^1 into S^1, so it
    preserves S^1; its pole is therefore off S^1.
  - Hence y = g(x) is computed with relative error about 1e-13, far below the spacing 2π/n of the candidates. All
    three nearest candidates are verified exactly.
  - The cycle-count histograms are in `pnd_*.out`. For example n = 256 has 7,940,772 involutions with 2 cycles and
    220,248 with 3, none with 4.
- **PROVED (transfer):** for a prime p ≡ 1 mod n with p > 12^{n/2}, P_nd over F_p equals P_nd in characteristic 0.
  A nonzero D has all conjugates of absolute value <= 12, so |N(D)| <= 12^{n/2}.
- A uniform proof for all ν is open. External fact, recalled and not checked here: Beukers–Smyth bound the number of
  cyclotomic points on a non-binomial curve by 22·(Newton polygon area). That would give P_nd <= 11 for every n,
  and Theorem A with 11 in place of 3.
- **Route to a uniform proof (the two reductions are PROVED and COMPUTED, `sine_cancellation_check.py`).**
  - Write a cycle {ζ^{j_1}, ζ^{j_2}} as (S, D) = (j_1 + j_2, j_1 - j_2). Normalise the S^1-preserving involution as
    α x y - β(x+y) + ᾱ = 0 with β real.
  - Three cycles lie on one involution iff Σ_cyc cos(πD_i/n)·sin(π(S_j - S_k)/n) = 0. This was checked against the
    exact determinant on all 45,045 triples of disjoint pairs at n = 16.
  - By the antipodal-pair structure of vanishing sums of 2-power roots of unity, a sum of six sines sin(πm_l/n)
    vanishes iff its nonzero terms cancel in pairs (m ≡ -m' or m ≡ m' + n mod 2n). No disagreement in 80,000
    random trials.
  - Hence "four cycles" is a finite union of systems of linear congruences mod 2n, with coefficients ±1 and
    constants in {0, n}. P_nd(n) for all ν reduces to deciding these systems as ν grows, and their solution sets
    stabilise once ν exceeds the 2-adic valuations of their elementary divisors. Not carried out here.

**Hypothesis (P_3):** P_nd <= 3 in F for the given n.

**Lemmas used (all PROVED; all verified exactly on mu_16 by `verify_theoremA.py`, `verify_theoremA2.py`,
`verify_consumption.py`, `verify_R2.py`; outputs `*.out`).** Write (A_R, B_R, C_R) = (Φ(Z_R), Φ(XZ_R), Φ(X^2Z_R))
for an (e-2)-set R. Then R ∪ {x,y} is a raw member iff A_R xy - B_R(x+y) + C_R = 0.

- **M (minimal members see regular forms).** If T is a minimal member of size e and R ⊂ T has size e-2, then
  A_R C_R ≠ B_R^2. Otherwise Φ_R = 0, or Φ_R ∝ ev_{x0} with x0 in every completion, and in both cases T is not
  minimal. The completions are therefore the 2-cycles in G \ R of g_R(x) = (C_R - B_R x)/(B_R - A_R x). Moreover
  g_R ∈ D_n iff B_R = 0 with -C_R/A_R ∈ G (reflection), or A_R = C_R = 0 (half-turn). In D_n there are at most
  h = ⌊(k+3)/2⌋ completions, and at most 3 otherwise under (P_3).
- **L1 (half-turns are sparse).** Each (e-3)-set S has at most one extension S ∪ {z} of half-turn type. With
  a_i = Φ(X^i Z_S): A = a_1 - z a_0, B = a_2 - z a_1, C = a_3 - z a_2.
- **L2 (reflections are sparse off saturation).** If (Φ(XZ_S), Φ(X^2 Z_S)) ≠ (0,0), at most one z gives B_{S∪z} = 0.
- **L3 (saturation is a decomposition).** Φ(XZ_S) = Φ(X^2Z_S) = 0 holds iff x·w lies within distance e-3 of RS[k+2]
  with error support inside S. Indeed Φ(X·) on V_{e-2} is the syndrome functional of x·w for RS[k+2]. This holds
  iff w ≡ α/x + βx^k + u (mod RS[k]) with supp u ⊆ S. Write 𝒟(w) for the set of such codewords c' ∈ RS[k+2], and
  W(c') = supp(xw - c').
- **L4 (product classes).** If T ⊇ W(c') and |T| = e, then T is a member iff Π(G \ T) = κ(c') :=
  (-1)^{k+1} c'_0/c'_{k+1}. There are no members if c'_0 c'_{k+1} = 0.
- **L5 (consumption).** An (e-2)-set R with Φ_R = 0, or Φ_R singular with root x0 ∈ G \ R, is owned by exactly one
  member S_0 at agreement >= k+2, namely the unique S_0 with |S_0 \ R| <= 1. A member of support size s owns
  cons(s) = C(n-s, e-2-s) + s·C(n-s, e-1-s) such sets.
- **R2 (agreement >= k+2).** Two distinct minimal members at agreement k+r satisfy |T_1 ∪ T_2| >= N+1. Otherwise
  <T_1> ∩ <T_2> = <T_1 ∩ T_2> and neither would be minimal. So they share at most e_r - r - 1 positions, and the
  number of members at exact agreement k+r is at most min_{2<=j<=r} C(n, e_r - j)/C(e_r, j).

**Theorem A [CONDITIONAL on (P_3); PROVED given it].** Let 1 <= k <= n-6, e = n-k-1, and h = ⌊(k+3)/2⌋ (for k <= 3
the reflection and half-turn terms vanish, since then h <= 3). Let L_e be
the set of codewords at agreement exactly k+1 with a centre w, and L_{<e} those at agreement >= k+2. Then

  L_e ⊆ ⋃_{c'∈𝒟(w)} PC(c') ∪ Rest,  where PC(c') = {T ∈ L_e : T ⊇ W(c')} ⊆ {T : T ⊇ W(c'), Π(G\T) = κ(c')},

and

  C(e,2)·|Rest| + 3·Σ_{S∈L_{<e}} cons(|S|) <= 3·C(n, e-2) + 2·max(h-3, 0)·C(n, e-3)/(e-2).

In particular |Rest| <= θ_far(n,k).

*Proof.* Let 𝓡 be the set of (e-2)-sets contained in some member of Rest.

- Double counting: C(e,2)|Rest| <= Σ_{R∈𝓡} m(R).
- By M, each R ∈ 𝓡 is regular, so m(R) <= 3 unless R is a reflection or a half-turn, in which case m(R) <= h.
- No (e-3)-subset S of R ∈ 𝓡 is saturated. Otherwise L3 gives some c' with W(c') ⊆ S ⊂ T for the member T ⊃ R,
  and then T ∈ PC(c'), not Rest.
- By L2, each S is the base of at most one reflection R ∈ 𝓡; by L1, of at most one half-turn. Each R has e-2 such
  bases S, so |𝓡_refl|, |𝓡_half| <= C(n, e-3)/(e-2).
- By M and L5, 𝓡 avoids the Σ cons(|S|) owned sets, so |𝓡| <= C(n, e-2) - Σ cons.
- Summing: C(e,2)|Rest| <= 3|𝓡| + (h-3)(|𝓡_refl| + |𝓡_half|), which gives the inequality.
- The description of PC(c') is L4. ∎

**Corollary A1 (inverse form) [CONDITIONAL on (P_3)].** If |L_e| > θ_far(n,k), then w is an anchored product
centre: w ≡ α/x + βx^k + u (mod RS[k]) with |supp u| <= e-3. Moreover all but θ_far of its exact-(k+1) members
contain an anchor set W(c') in their error set and have agreement set of prescribed product. They share the constant
locator coefficient of Z_T, the case a = c = 1 of Conjecture I.

θ_far/PC (`theoremA_constants.out`, `theoremA_threshold.out`):

| rate | n = 16 | 32 | 64 | 128 | 256 | 512 | 1024 | 2048 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 0.970 | 0.674 | 0.406 | 0.225 | 0.118 | 0.061 | 0.031 | |
| 1/4 | 2.29 | 1.94 | 1.35 | **0.813** | 0.450 | 0.237 | 0.122 | |
| 1/8 | 4.80 | 4.57 | 3.88 | 2.69 | 1.63 | **0.899** | 0.474 | |
| 1/16 | 7.50 | 9.60 | 9.14 | 7.76 | 5.39 | 3.25 | 1.80 | **0.947** |

So the inverse form holds at rate 1/2 for n >= 16, rate 1/4 for n >= 128, rate 1/8 for n >= 512 and rate 1/16 for
n >= 2048. Asymptotically θ_far/PC ~ 8/(ρ^2 n). For n > 256 the result is CONDITIONAL on Lemma P at that n.

**Corollary A2 (uniqueness of the maximiser) [CONDITIONAL on (P_3)].** Let j = δ_P(w) be the distance from x·w to
RS[k+2], i.e. the number of anchors of the closest decomposition.

- If j <= 2, the decomposition is unique: another one would need >= 3 agreements inside W.
- One anchor: all members at agreement >= k+2 lie in the product class of G \ y, so |list| <= PC(G\y) + θ_1.
- Two anchors: |list| <= PC(G\W) + θ_2 + (1 - 6/e)·C(n-2, e-3)/C(e-1,2).
- No decomposition, or >= 3 anchors with a single decomposition: use θ_far, L5 and R2.

Numbers are in `theoremA_uniqueness2.out` and `theoremA_uniqueness3.out`. At rate 1/2 and n ∈ {32, 64, 128, 256}
all these bounds are < PC(n,k). So **the product class is the unique maximiser at agreement k+1, except possibly
for centres with two or more product-anchor decompositions.** At n = 16 the bounds do not suffice, and the census
supplies the answer (715, only product classes).

**Sanity checks (COMPUTED).** On mu_16 at k = 8, 4, 2 the following centres were checked:

- product centres;
- product centres with 1, 2, 3 random or tuned anchors;
- sum and inverse-sum classes;
- Moebius product classes (random, α_0α_1 ∈ G, α_1 = -α_0, α_0 ∈ G);
- double-root classes, random centres and sparse centres.

In every case each lemma and the decomposition held exactly. The non-torus b = 0 classes reach only 35 / 21 / 7
(against product classes 715 / 273 / 35). One anchor gives 311-330 lists at k = 8, matching PC(G\y) = 315 plus a
small remainder (`verify_theoremA*.out`).

## 5. What blocks the general case (part 4)

**5.1 Pair-local counting cannot see structure for r >= 2 (PROVED for the method; the size comparison is
COMPUTED).**

- At agreement k+r with r >= 2, every (e_r - 2)-set lies in at most one minimal member (R2). Pair-local double
  counting therefore gives exactly the Johnson-type bound B_loc = C(n, e_r-2)/C(e_r,2) ≈ 2C(n,k+r)/(k+r)^2. There is
  no local "type" left to separate structured members from unstructured ones: every R already has at most one
  completion.
- At r = 1 the analogous count leaves the remainder 3C(n,e-2)/C(e,2) ≈ 6C(n,e)/k^2, *below* the structured family
  (PC ≈ C(n,e)/n) once k^2 > 8n. That is why Theorem A works.
- At r >= 2, B_loc is far above every known structured list. Examples (COMPUTED):
  - n = 32, rate 1/2, r = 2: B_loc = 2.48·10^6, while the best known lists are 1,342 (one-anchor product mode, below)
    and U(16) = 715.
  - n = 64: B_loc = 2.7·10^15 against U(32) = 1.77·10^7.
- Caution, a correction to an earlier draft: torus-anchored families at h = 1 are *not* bounded by 2^{(n/2)H(ρ)}.
  - The one-anchor sublists of a product class are cut out by the condition Z_A(y) = v. In characteristic 0 these
    values coincide massively, because the numbers 1 - ζ^a satisfy many multiplicative relations (distribution and
    conjugation relations of cyclotomic units).
  - On mu_32, k = 16, the 8,286,751 members of a product class on G \ {1} take only 437,512 distinct anchor values,
    and the largest fibre has **1,342 members** (`anchor_mode32.c`, identical modulo p61 and p62).
  - Hence a list of at least 1,342 exists at agreement k+2 on mu_32. An exponential gap between B_loc and these
    families needs an upper bound on such modes, which is open.

**5.2 Higher-order local pencils need the split-pencil classification.**

- At agreement k+r the natural local object is, for |R| = e_r - r - 1, the pencil K_R ⊂ V_{r+1} of degree-(r+1)
  polynomials. The completions are its completely split fibres in G \ R.
- For r = 1 this is a Moebius involution, and Lemma P classifies it. That is a torsion-points problem on a symmetric
  (1,1)-curve, solved here computationally.
- For r >= 2 one needs:
  - (a) the analogue P_{r+1}: the maximum number of split fibres of a degree-(r+1) pencil on mu_n that is not a
    pullback through x ↦ x^h or a torus map;
  - (b) a saturation lemma identifying when many local pencils are special.
- (a) is the split-pencil question of theory §5.3/§7D: three disjoint full fibres of degree d exist iff 3d <= N and
  the odd part of d is 1 or 3 [P, in tree]. Even granting (a), the count C(n, e_r-r-1)·P_{r+1}/C(e_r, r+1) loses a
  factor of only 2^{O(r log n)} against C(n,e_r). Structured families are smaller by 2^{nH(ρ)(1-1/h)}.
- Local counting therefore forces structure only when r log2((k+2r)e/r) ≳ nH(ρ)(1 - 1/h). In the prize regime
  (rate 1/2, r ≍ n/32) the left side is about 0.18n and the right about 0.94n. **Local counting of any fixed order
  cannot prove Step A at the prize gaps.** The missing ingredient is global: an argument that uses the multiplicative
  structure of mu_n over the whole error set, as the norm descent does for rational centres.

**5.3 The transfer wall inside Lemma P.**

- Over F_p the proof of P_nd <= 3 uses p > 12^{n/2}, which is useless at n = 2^30.
- Heuristically there are about 2^{117} involutions through two cycles, and each further cycle has probability about
  n^2/(2p). At p ≈ 2^{158} one expects about 2^{19} accidental 3-cycle involutions and no 4-cycle ones [H]. So
  (P_3) is plausible in the benchmark fields but unproved.
- It is the smallest instance of the transfer wall (theory §6): a torsion-point statement for mu_n ⊂ F_p with
  p ≪ exp(n). Theorem A in F_p at prize sizes is therefore CONDITIONAL on it.

**5.4 Gaps inside the r = 1 theorem.**

- (i) A uniform proof of P_nd(n) = 3 for all ν. This is a finite classification of vanishing 12-term sums of 2-power
  roots of unity (antipodal pairings), plausibly mechanisable, not done.
- (ii) Centres with >= 2 product-anchor decompositions. These need a bound on the number of codewords of RS[k+2]
  near x·w at agreement k+4, an r = 2 list bound.
- (iii) θ_far is exponentially larger than the true non-torus part (35 at mu_16, rate 1/2). A sharper r = 1 theorem
  needs second-order local information.
- (iv) The mu_16, rate 1/4 cell at r = 1 (centres with a codeword within distance 10) and the k = 2 cells at
  r = 1, 2 remain open. The k = 2, r = 1 question is an orchard-type problem: with directions prescribed by mu_16,
  can 16 lines have 36 or 37 triple points?

**5.5 Small lists are sporadic.**

- The new maximum at rate 1/8, agreement 5 has b maximal. It is a "Johnson-saturating" design: lines pairwise
  meeting at distinct points of G.
- The grid construction at agreement 4 is another such design.
- Both kinds have size O(sqrt n) (L·(L-1)(k-1)/2 <= n) and live at or above the Johnson agreement sqrt(n(k-1)).
- The prize gaps (rate 1/2, agreement k + n/32) lie far below the Johnson agreement. There the generic dimension count
  gives only O(N/r) = O(1) unstructured members, but no theorem excludes larger sporadic lists.
- Conjecture I must allow an exceptional part, and Conjecture E's exact integers at the linear-regime cells need that
  part to stay below B ≈ n. That is plausible but unproved.

## 6. Files (all in `scripts/probes/list_inverse_theorem/`)

| file | content |
|---|---|
| `pgtools.py` | exact toolkit: field, locators, syndrome functional, exact lists, Hankel kernels, apolar structure |
| `pnd_char0.c`, `pnd_small.out`, `pnd_128_m0.out`, `pnd_128_m1.out`, `pnd_256_m1.out` | Lemma P in characteristic 0 |
| `verify_theoremA.py`, `verify_theoremA_k8.out`, `verify_theoremA2.py`, `verify_theoremA2.out` | exact checks of M, L1-L4 and of Theorem A |
| `verify_consumption.py`, `verify_consumption.out`, `verify_R2.py`, `verify_R2.out` | L5, R2 |
| `theoremA_constants.py`, `theoremA_constants.out`, `theoremA_threshold.py`, `theoremA_threshold.out` | θ_far/PC tables |
| `theoremA_uniqueness.py`, `theoremA_uniqueness2.py`, `theoremA_uniqueness3.py`, `theoremA_uniqueness*.out` | Corollary A2 |
| `k2_five.c`, `k2_five2.c`, `k2_five3.c`, `k2_five2_w*.out`, `k2_five_cfg_sample.txt`, `verify_k2_five.py` | 5-lists at rate 1/8, agreement 5 |
| `k2_t5_census.c`, `k2_t5_L6_p62.out`, `analyze_k2_configs.py`, `k2_t5_L6_analysis.out` | complete 6-list census and structure |
| `extend_k2.py`, `extend_k2_t4.out` | extensions to agreement 4 |
| `integral_johnson.py`, `integral_johnson.out` | integral Johnson bounds for all small cells |
| `rational_check_k2.out` | rational-type maxima at rate 1/8 (profile script, read-only import) |
| `char0_rebuild_k2.py`, `char0_rebuild_k2.out` | characteristic-0 rebuild of all 540 maximal 6-configurations |
| `anchor_mode32.c`, `anchor_mode32.out` | one-anchor modes of product classes on mu_32, rate 1/2 (list >= 1,342 at agreement 18) |
| `grid_construction.py`, `grid_construction.out`, `grid32.py`, `grid32.out` | grid construction (8 at mu_16 agreement 4; 12 at mu_32 agreement 4) |
| `anchored_structure.out`, `rational_structure.py`, `rational_structure.out` | apolar data of anchored and rational maximisers |
| `torus_anchored_test.py`, `dshape_test.py`, `dshape_test.out`, `dshape_all.py`, `dshape_all.out` | D-shape tests (controls and sporadic lists) |
| `sine_cancellation_check.py`, `sine_cancellation_check.out` | reformulation of Lemma P (route to a uniform proof) |

Aborted or unused: `k2_t5_census_par.c` (L = 7 search, made unnecessary by the integral Johnson count),
`k2_five_p62.out` (single-thread duplicate of `k2_five2`).
