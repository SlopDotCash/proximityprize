STATUS: EXHAUSTED

# Lane 28: inverse theorem at agreement k+2

Branch: `claude/pp1216-l28-inverse-theorem-k2`. Commits:
- `0679d3ae42`: pencil lemma (Lean) and the climb and cubic-fibre probes.
- `86fe75c913`: real-structure lemma (Lean), n = 32 data, coset-anchor family probe.
- The report commit itself.

Notation is as in `docs/research/proximity-gap/surveys/2026-11-29-list-inverse-theorem.md`:
- n = 2^ν, G = μ_n, N = n − k, agreement k + r, error size e = N − r.
- The centre functional is Φ(X^m) = s_{m+1}.
- A list member corresponds to an e-set T with Φ(X^j Z_T) = 0 for j < r.

Each claim carries one of three labels:
- **[Lean]**: kernel-checked; axioms are propext, Classical.choice, Quot.sound only.
- **[probe]**: computed. Files are named.
- **[analysis]**: a paper argument, not checked.

An inverse theorem at a fixed small excess agreement is **not** a list bound at the bracket radii. Section 4 gives the distance.

## Summary

- **Pencil lemma, all r [Lean].** Fix an exact member T and an (r+1)-set S ⊂ T, and put R = T∖S. The members through R are then exactly the fibres of one rational map of degree r+1 on G, namely I_S / Z_S.
  - At r = 2 this is a pencil of binary cubics.
  - So the k+2 analogue of R1's "2-cycles of a Möbius involution" is "**fibres of a degree-3 map**".
- **c_3(n) := max number of μ_n-fibres of one degree-3 map** [probe]:

  | n | 8 | 16 | 32 | 64 | 128 |
  |---|---|---|---|---|---|
  | c_3(n) | 2 | 3 | 3 | 3 | 3 |

  - These are upper bounds mod a 61-bit prime.
  - The lower bound of 3 comes from the in-tree census.
  - There are **no** "symmetric" degree-3 families on μ_{2^ν} [analysis]. That is the k+2 analogue of "only the dihedral involutions have many 2-cycles", and it holds with no exceptions at all.
- **Local counting is refuted as a route to an inverse theorem at k+2** [analysis + probe].
  - The bound c_3 ≤ 3 gives only L ≤ 3·C(n, e−3)/C(e, 3). That is 84 against a true value of 13 at (16, 8, k+2).
  - At large n it is O(P/n²), exponentially above the structured lists.
  - Pure pullback lists have every (e−3)-set in at most one member. The structure is invisible at the level of R-sets and first appears at the level of (e−4)-sets (nets of quartics).
- **Real-structure lemma [Lean, char 0].** For T on the unit circle, members of Φ are members of the conjugate-reversed functional Φ'.
  - So a rigid list has Φ' = λΦ with |λ| = 1.
  - Every rigid maximal list found satisfies this numerically over ℂ: n = 16 (13, 21) and n = 32 (544, 578, 64) [probe].
- **New data at n = 32** [probe, F_p; the coset-family counts agree at two primes]:

  | Cell | Rate | Agreement | Best found | Comparison |
  |---|---|---|---|---|
  | (32, 8, k+2) | 1/4 | 10 | ≥ **578** | pullback U(16) = 273 |
  | (32, 16, k+2) | 1/2 | 18 | ≥ **1684** | pullback of the (16, 8, k+1) product class: 715 (inherited from the quotient, not re-evaluated at n = 32) |
  | (32, 4, k+2) | 1/8 | 6 | ≥ **64** | in-tree record 58 |

  - At (32, 8, k+2) the best list found is a product class plus 4 anchors forming a full μ_4-coset. The value 578 is the exact list size of that word.
  - At (32, 16, k+2) the count is the number of distinct codewords of a "product class + 2 antipodal anchors" word.
  - The (32, 4, k+2) list has no rational-plus-anchors representation of detectable length.
  - The (32, 8) and (32, 16) cells were "not searched" in-tree.
- **No global inverse theorem at k+2 is proved.** I state a precise n = 16 conjecture with its exceptional classes, and a structural conjecture shape for n = 32 (§3).

## 1. Task 1: the algebraic object at k+2

### 1.1 Pencil lemma [Lean]

File: `ArkLib/Research/ProximityGap/Frontier/_S16L28PencilLemma.lean`, namespace `ProximityGap.S16L28`, commit `0679d3ae42`. It holds over any field K.

**`pencil_iff`.**
- Write Φ = Σ_{x∈T} c_x ev_x and take S ⊆ T.
- Then Φ(X^j · Z_{T∖S} · F) = 0 for all j + 2 ≤ |S| if and only if F(x) · c_x Z_{T∖S}(x) d_S(x) is constant on S.
- Here d_S(x) = ∏_{y ∈ S∖x}(x − y).

**`member_iff`.** This is the same statement with F = Z_{S'}. A set (T∖S) ∪ S' is a member exactly when Z_{S'} · ν is constant on S.

**`members_disjoint`.** Two distinct members through T∖S, with |S_1| = |S_2| = |S|, have disjoint S_i.

So the members through R = T∖S are the fibres of a single rational map of degree |S| = r+1, namely x ↦ I_S(x)/Z_S(x), where I_S interpolates 1/ν_T on S.

The proof chain is `sum_pow_div_dS` → `const_of_moments` → `pencil_iff` → `member_iff` → `members_disjoint`.

`#print axioms` for each of the five main theorems: `[propext, Classical.choice, Quot.sound]`. Unconditional.

### 1.2 The k+2 analogue of "few 2-cycles outside the symmetric families"

At r = 1 the map has degree 2, and R1 classifies it: either it is a dihedral involution with n/2 two-cycles, or it has at most 3 two-cycles (IL_3; lane 18).

At r = 2 the map is a degree-3 map φ, and the members through R are the φ-fibres lying entirely inside μ_n.

- **[analysis] There are no symmetric families.** A family of fibres growing with n needs a torsion-coset component of the correspondence curve (φ(x) − φ(y))/(x − y), which has bidegree (2, 2). That forces φ to be invariant under one of three maps:
  - x ↦ c/x or x ↦ −x: impossible, because those maps have even order and deg φ = 3;
  - x ↦ ωx with ω³ = 1: impossible, because μ_{2^ν} contains no such ω.
  Beukers–Smyth (external; not re-verified here) then bounds the number of fibres by a constant for all n.
- **[probe] `scripts/probes/s16_l28_cubic_fibres.c`**, output `_out_s16_l28_cubic_fibres.txt`. The values of c_3(n) are those in the Summary table (n = 8 to 128).
  - The number of 3-fibre lines through a base fibre containing 0 is 36, 540, 3276 and 15660 for n = 16 to 128. That is roughly n³ growth, so there are 3-parameter torsion families of 3-fibre cubics. They were **not** classified.
- **Small-prime sweep.**
  - n = 16, all 9761 primes p ≡ 1 (mod 16) below 10^6: c_3 = 3 except at p = 17, where it is 5 (μ_16 = F_17^*).
  - n = 32, all 1109 primes p ≡ 1 (mod 32) below 2·10^5: c_3 = 3 except at small primes (the largest exception is p = 2657, value 4). The full list is in the output file.
- **[analysis] Transfer threshold.** Every 2×2 minor deciding a collinearity has absolute value at most 72 at every complex embedding. So c_3(F_p) = c_3(char 0) for p > 72^{n/2}. The sweep shows the true threshold is far smaller (17 at n = 16, at most 2657 at n = 32).

### 1.3 Why this does not give an inverse theorem (refuted route) [analysis + probe]

Counting (R, member) incidences with at most c_3 members through each R gives:

  L_exact ≤ c_3 · C(n, e−3) / C(e, 3).

| Cell | Bound | True value |
|---|---|---|
| (16, 8, k+2) | 84 | 13 |
| (16, 4, k+2) | 286 | 21 |

At large n the bound is O(P/n²), exponentially larger than the structured lists, which are about C(n, e)^{1/2}.

The bound cannot be repaired locally. In pure pullback lists every (e−3)-set R lies in at most one member, so the structure is locally invisible. Structure only appears for (e−4)-sets, as nets of quartics that contain dihedral-pullback pencils. This confirms the survey's §4(a) obstruction at r = 2.

### 1.4 Laurent level-set calculus [analysis, not formalized]

Suppose a rational functional of type (a, c) has T as a member. Then ν_T(x) ∈ x^{−a} · K[x]_{≤ a+c−r−1}.

- At r = 2, type (2, 2) gives ν_T = (Ax + B)/x².
- Pure type (1, 1) has no members at r = 2.

This generalizes R1's Lemma 3.6.

For char-0 (2, 2) centres, e_1(T) is an affine function of e_e(T). Equal power sums pin down the antipodal-free part, because μ_{2^ν} gives a Z-basis of Z[ζ]. So full members organize into pullback classes.

The F_p transfer for p² > (2n)^{n/2} would go through lane 24's `equal_halves_gen`. Not formalized.

## 2. Task 2: data

All counts are distinct codewords, deduplicated by agreement set. The main prime is p = 2013265921. Searches give lower bounds.

### n = 16 (`_out_s16_l28_census_n16.txt`, `s16_l28_climb.c`)

| Cell | Rate | Agreement | Best | Maximisers (up to x ↦ ux + b) | Label |
|---|---|---|---|---|---|
| (16, 8, k+2) | 1/2 | 10 | 13 (783 hits / 40k climbs) | (2,2) + 1 anchor; (1,1) + 3 anchors {1, 4, 9} (= (2,2) + {2, 8}); (2,2) + 2 anchors {1, 7} | probe |
| (16, 4, k+2) | 1/4 | 6 | 21 (564 hits / 120k climbs) | (2,2) + 3 anchors on a μ_4-coset, e.g. {1, 5, 13} | probe |
| (16, 8, k+3) | 1/2 | 11 | 2 found (in-tree 3) | climber stuck | weak |
| (16, 4, k+3) | 1/4 | 7 | 4 found (in-tree 6, rational (2,2) seeds) | climber stuck | weak |

Further n = 16 facts:
- **Reproduced:** the refutation of "product class + anchors is extremal at k+2". At n = 16, rational type (2, 2) beats type (1, 1) in both cells.
- **Small primes.**
  - k = 8: p = 17 gives 35, and every other p ≡ 1 (mod 16) tested up to 449 gives 13.
  - k = 4: p = 17 gives 33, and every p from 97 to 1489 gives 21.
  - So accidents appear only at p = 17.
- **Real-structure check [probe].** All 13-lists and the 21-list are rigid (nullity 1), and Φ' = λΦ with |λ| = 1 holds to about 1e-15 over ℂ. This also re-realizes them as genuine characteristic-0 lists. Output: `_out_s16_l28_real_structure.txt`.

### n = 32 (`_out_s16_l28_n32.txt`, `s16_l28_coset_family.c`, `s16_l28_structure.py`)

**(32, 8, k+2), rate 1/4, agreement 10.**
- Climbs gave the list sizes 578, 544, 408, 385 and 383.
- Classification by the middle-segment apolar test:
  - 578: (1,1) + 4 anchors {6, 14, 22, 30}, a μ_4-coset;
  - 544: (1,1) + {2, 10, 18, 26}, a μ_4-coset;
  - 408: (1,1) + {2, 7, 18, 29};
  - 383: (1,1) + a μ_8-coset.
- So every large list found here is **product class + anchors**, with the anchors mostly forming whole cosets.
- The pullback U(16) of the quotient product class gives only 273.
- **[probe] Coset-anchor family.** `s16_l28_coset_family.c` maximizes exactly over "product word x^k + c'/x off E, free spikes on a μ_h-coset E".
  - Its optimum word (h = 4) has full list exactly 578, the climb record. The family itself accounts for 557 distinct codewords (568 (codeword, anchor) pairs; 11 codewords agree on two anchors). The remaining 21 members agree on k points off E plus two anchors.
  - The same counts (568 pairs, 557 distinct) come out at p = 469762049. This suggests the counts are characteristic-0, but that was not proved.
- Symmetry of the 578-list: only 19 of its 578 members are mapped into the list by x ↦ −x, while x ↦ 1/x (complex conjugation) maps 446 of them into the list. The sublist through the anchor ζ^16 (180 members) is closed under x ↦ y²/x, where y is that anchor.

**(32, 16, k+2), rate 1/2, agreement 18.**
- The coset family with h = 2 (two antipodal anchors) gives **1684 distinct codewords** at both primes. Of these, 134 agree on both anchors.
- Comparison: the pullback through x ↦ x² of the (16, 8, k+1) product class gives 715 members, inherited from the quotient (not re-evaluated at n = 32; at k = 8 the analogous pullback was evaluated: 273 = the (16, 4, k+1) value).
- Families with h = 4 give 1174, and h = 8 gives 144 one-point pairs.
- The full list of this word was not evaluated: C(32, 16) interpolants are beyond the climb code.

**(32, 4, k+2), rate 1/8, agreement 6.**
- The best found is 64; the in-tree record is 58 (product + 10 anchors).
- The 64-list is 63 members at agreement 6 plus one member at agreement 9 (k + 5).
- No representation "rational (a, c), a + c ≤ 12, plus anchors" of length at most half the segment exists. **Classification: new.**
- It is rigid, and self-conjugate to 4e-12.

**Classification of every list above the comparison size:**
- None of the lists is a pullback of a quotient list.
- At n = 32 with rate ≥ 1/4, all large lists are product class + anchors, with the anchors on small cosets.
- At n = 16, rational (2,2) + anchors (anchors on a μ_4-coset at rate 1/4).
- At rate 1/8, n = 32, one new unstructured type.
- No k+3 cell at n = 16 was searched adequately.

## 3. Task 3: what is proved, and the conjecture

### Proved [Lean]

**File 1:** `ArkLib/Research/ProximityGap/Frontier/_S16L28PencilLemma.lean` (commit `0679d3ae42`).
- Theorems: `pencil_iff`, `member_iff`, `members_disjoint`, `const_of_moments`, `sum_pow_div_dS`.
- Axioms: `[propext, Classical.choice, Quot.sound]`.
- Unconditional, over any field.

**File 2:** `ArkLib/Research/ProximityGap/Frontier/_S16L28RealStructure.lean` (commit `86fe75c913`).
- `member_conjRev`: if every x ∈ T has conj x · x = 1 and T is a member of s at excess r, then T is a member of the sequence m ↦ conj(s(|T| + r − 1 − m)).
  - Proof: conj(Z_T) = κ_T · reverse(Z_T), using `reverse_locC`, `map_conj_locC` and `conj_coeff_locC`.
- `rigid_selfConj`: if the solution space of a list's member conditions is one-dimensional (rigid), then conjRev N s = λ s with ‖λ‖ = 1.
- Axioms: `[propext, Classical.choice, Quot.sound]`.
- Unconditional; characteristic 0 (ℂ).
- Both files were checked with `scripts/pg-iterate.sh` and are leaf modules.

**Not formalized:**
- the generic local bound;
- the cubic-fibre bound c_3 ≤ 3;
- the Laurent calculus;
- the transfer thresholds.

### Conjecture IC_2(16) [probe-backed only, search not exhaustive]

The setting is (16, k, k+2) with k ∈ {4, 8}, over ℂ, or over F_p with p ≡ 1 (mod 16) and p ≠ 17.

- **k = 8:** the maximum list is 13. It is attained only by centres whose middle segment has a representation of one of three kinds, up to x ↦ ux + b:
  - rational (2, 2) + 1 anchor;
  - rational (2, 2) + 2 anchors {1, 7};
  - rational (1, 1) + 3 anchors {1, 4, 9}.
- **k = 4:** the maximum is 21, attained only by rational (2, 2) + 3 anchors lying on one μ_4-coset.
- All these lists are rigid and self-conjugate.
- Exceptional field: F_17, with lists of 35 and 33.

### Conjecture shape at n = 32, rate ≥ 1/4 [probe-backed, thin: 6 climbs at k = 8]

Any list at agreement k+2 larger than the pullback U(n/2) comes from a centre equal to "product class (1, 1) + anchors forming a union of at most O(1) cosets of μ_h, with h ≤ 8".

The best coset family beats the pullback by 2.1× at rate 1/4 (578 vs 273) and by 2.4× at rate 1/2 (1684 vs 715).

What this shape asks for is "anchors concentrate on cosets". The real-structure lemma is the only proved constraint pointing that way.

### Transfer to F_p [analysis]

- Cubic-fibre count: p > 72^{n/2}.
- (2, 2) pullback classes: p² > (2n)^{n/2}, via lane 24's single test.
- The data show no accident for p ≠ 17 at n = 16. For c_3 at n = 32, all accidents sit at p ≤ 2657 (searched to 2·10^5).

## 4. Task 4: what an inverse theorem at k+2 would give at n = 2^30 [analysis]

The excess r = n − k − e at the bracket endpoints is:

| Rate | Excess r over k, from upper bracket to lower bracket | r/n |
|---|---|---|
| 1/2 | 16,777,235 to 192,322,026 | 0.0156 to 0.179 |
| 1/4 | 12,582,911 to 217,207,745 | |
| 1/8 | 12,582,911 to 188,017,271 | |
| 1/16 | 6,291,455 to 146,675,135 | |

- The ceilings sit at r ≈ 3·2^22 − 1, which are pullbacks through x^h with h = 2^22.
- So about 10^7 to 2·10^8 agreement levels separate a k+2 theorem from the brackets. An inverse theorem at k+2 alone says nothing at the bracket radii.
- **Induction on r.** A *local* induction on r is implausible: §1.3 shows the structure is invisible to R-sets at r = 2 already.
- **Plausible induction scheme.** Induct over the dyadic level h (about 22 doublings). Each step needs a global descent of the form "large list ⇒ −x invariance up to O(log) exceptional fibres".
  - The n = 32 data cut **against** this descent shape. The best lists (product + coset anchors) are not −x invariant: only 19 of 578 members map into the list under x ↦ −x.
  - Their dominant symmetry is x ↦ 1/x (446 of 578), i.e. the real structure, and that does not descend to μ_{n/2}.
  - They beat the pullback by a constant factor (2.1× to 2.4×), so any descent step must absorb non-pullback families of comparable size at every level.
  - Each step is at least as hard as the base case.
- The monotonicity L_k(k+r) ≤ P(n, k+r−1) is useless at production scale.

## 5. Refuted

- **Local (R-set) counting as a route to an inverse theorem at k+2** (§1.3). The bound 84 at (16, 8, k+2) against a true 13 is analysis plus probe.
- **"Product class + anchors is extremal at k+2" at n = 16** (reproduced). At n = 32, rate ≥ 1/4, the best lists found *are* product + coset anchors, so the n = 16 refutation may be a small-n effect [probe, thin].
- **"Pullback of the quotient product class is the extremal k+2 list"** at n = 32, rates 1/4 and 1/2. It is beaten by coset-anchor families: 578 vs 273, and 1684 vs 715 [probe, two primes].

## 6. Ranked open leads

1. **Classify the 3-fibre cubic families on μ_n** (count about n³). This is the exact input for a sharp local bound and for the k+2 analogue of IL_3. A finite computation per n plus a torsion-coset argument.
2. **Coset-anchor families as the k+2 extremisers.** Prove an exact count for "product word + spikes on a μ_h-coset" in characteristic 0. The counts match at two primes. Then test at n = 64, rates 1/4 and 1/2, against U(n/2) and U(n/4).
3. **Real-structure / Hermitian route.** Rigid lists have self-conjugate centres (Lean). Combine this with the Laurent calculus to constrain the anchor set: a self-conjugate exponential sum with anchors on the circle.
4. **Net-level (e−4) structure**: special pencils of quartics through dihedral pullbacks.
5. **Explicit transfer thresholds** 72^{n/2} and (2n)^{n/2}, formalized via lane 24's `equal_halves_gen`.

## Files

**Lean:**
- `ArkLib/Research/ProximityGap/Frontier/_S16L28PencilLemma.lean`
- `ArkLib/Research/ProximityGap/Frontier/_S16L28RealStructure.lean`

**Probes:** `scripts/probes/s16_l28_climb.c`, `s16_l28_cubic_fibres.c`, `s16_l28_cubic_sweep.sh`, `s16_l28_coset_family.c`, `s16_l28_structure.py`, `s16_l28_real_structure.py`, `s16_l28_lib.py`.

**Outputs:** `_out_s16_l28_cubic_fibres.txt`, `_out_s16_l28_census_n16.txt`, `_out_s16_l28_n32.txt`, `_out_s16_l28_real_structure.txt`.
