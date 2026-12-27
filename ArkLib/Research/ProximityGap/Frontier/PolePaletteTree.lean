/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PolePalette
import ArkLib.Research.ProximityGap.Frontier.PoleLambda
import ArkLib.Research.ProximityGap.Frontier.AnchoredHalfRateSponsorList

/-!
# Binary tree selections on `μ_256 \ {1, -1}` and three-point locator identities

The 127 inverse pairs `{a, 256 - a}` (`1 ≤ a ≤ 127`) form a complete binary tree
rooted at `64`, with node `2b` having left child `b` and right child `128 - b`.
For any subset `T` obtained from a tree selection with constant root-to-leaf path
sum `7` and cardinality `130`:
- `∑_{j ∈ T} j` is even (at most 128 residues modulo 256);
- `L_T(0) = ζ^{∑ j}` and `L_T(1)^2 = ζ^{∑ j} * ∏_{a odd} U_a^7`, giving at most
  `256` pairs `(L_T(0), L_T(1))`;
- `L_T(-1)^2 = L_T(1)^2 * ∏_{internal v = 2b} (U_{128 - b} / U_b)^{d_v}`, giving at most
  `2` values of `L_T(-1)` per `(L_T(0), L_T(1), d)`.
-/

namespace ProximityGap.PolePaletteTree

open Finset Polynomial

set_option maxRecDepth 20000

/-! ## 1. Complete binary tree of inverse pairs -/

/-- Absolute difference `|dOff - 2|` for `dOff ∈ {0,1,2,3,4}`. -/
def absDiff (dOff : ℕ) : ℕ := if dOff ≥ 2 then dOff - 2 else 2 - dOff

/-- Difference-vector shape at subtree height `k` (`2^k - 1` internal nodes). -/
def DVec : ℕ → Type
  | 0 => Unit
  | k + 1 => Fin 5 × DVec k × DVec k

instance instDecEqDVec : ∀ k, DecidableEq (DVec k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => by
    haveI := instDecEqDVec k
    exact inferInstanceAs (DecidableEq (Fin 5 × DVec k × DVec k))

instance instFintypeDVec : ∀ k, Fintype (DVec k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => by
    haveI := instFintypeDVec k
    exact inferInstanceAs (Fintype (Fin 5 × DVec k × DVec k))

/-- Total `L¹` cost of a difference vector. -/
def dCost : {k : ℕ} → DVec k → ℕ
  | 0, () => 0
  | _ + 1, (d, dL, dR) => dCost dL + dCost dR + absDiff d.val

/-- Selection of orientations strictly *below* a node of subtree height `k`. -/
def Sel : ℕ → Type
  | 0 => Unit
  | k + 1 => Finset Bool × Finset Bool × Sel k × Sel k

instance instDecEqSel : ∀ k, DecidableEq (Sel k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => by
    haveI := instDecEqSel k
    exact inferInstanceAs (DecidableEq (Finset Bool × Finset Bool × Sel k × Sel k))

instance instFintypeSel : ∀ k, Fintype (Sel k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => by
    haveI := instFintypeSel k
    exact inferInstanceAs (Fintype (Finset Bool × Finset Bool × Sel k × Sel k))

/-- Full selection including the root pair `{64, 192}`. -/
abbrev FullSel := Finset Bool × Sel 6

/-- Difference offset `card pL + 2 - card pR ∈ {0,1,2,3,4}` at a node. -/
def nodeDiff (pL pR : Finset Bool) : Fin 5 :=
  ⟨pL.card + 2 - pR.card, by
    have hL : pL.card ≤ 2 := (card_le_univ pL).trans_eq (by decide)
    omega⟩

theorem absDiff_nodeDiff (pL pR : Finset Bool) :
    absDiff (nodeDiff pL pR).val =
      if pL.card ≥ pR.card then pL.card - pR.card else pR.card - pL.card := by
  have hL : pL.card ≤ 2 := (card_le_univ pL).trans_eq (by decide)
  have hR : pR.card ≤ 2 := (card_le_univ pR).trans_eq (by decide)
  change (if pL.card + 2 - pR.card ≥ 2 then pL.card + 2 - pR.card - 2
    else 2 - (pL.card + 2 - pR.card)) =
    if pL.card ≥ pR.card then pL.card - pR.card else pR.card - pL.card
  split_ifs <;> omega

/-- Signed difference vector induced by a selection. -/
def selD : {k : ℕ} → Sel k → DVec k
  | 0, () => ()
  | _ + 1, (pL, pR, sL, sR) => (nodeDiff pL pR, selD sL, selD sR)

/-- Constant root-to-leaf path sum strictly below a node. -/
def hasPSum : {k : ℕ} → Sel k → ℕ → Prop
  | 0, (), u => u = 0
  | _ + 1, (pL, pR, sL, sR), u =>
    ∃ uL uR, hasPSum sL uL ∧ hasPSum sR uR ∧ uL + pL.card = u ∧ uR + pR.card = u

instance instDecHasPSum : ∀ {k} (s : Sel k) (u : ℕ), Decidable (hasPSum s u)
  | 0, (), u => inferInstanceAs (Decidable (u = 0))
  | _ + 1, (pL, pR, sL, sR), u => by
    haveI := instDecHasPSum sL
    haveI := instDecHasPSum sR
    by_cases hL : pL.card ≤ u
    · by_cases hR : pR.card ≤ u
      · exact decidable_of_iff (hasPSum sL (u - pL.card) ∧ hasPSum sR (u - pR.card))
          ⟨fun ⟨a, b⟩ => ⟨u - pL.card, u - pR.card, a, b, by omega, by omega⟩,
           fun ⟨uL, uR, a, b, ha, hb⟩ => by
             have eL : uL = u - pL.card := by omega
             have eR : uR = u - pR.card := by omega
             subst eL; subst eR; exact ⟨a, b⟩⟩
      · exact isFalse fun ⟨_, _, _, _, _, hb⟩ => hR (by omega)
    · exact isFalse fun ⟨_, _, _, _, ha, _⟩ => hL (by omega)

theorem hasPSum_unique : ∀ {k} {s : Sel k} {u v : ℕ}, hasPSum s u → hasPSum s v → u = v
  | 0, (), _, _, hu, hv => hu.trans hv.symm
  | _ + 1, (pL, _, sL, _), _, _, ⟨uL, _, huL, _, h1, _⟩, ⟨vL, _, hvL, _, h2, _⟩ => by
    have := hasPSum_unique huL hvL
    omega

/-- Number of selected sites strictly below a node. -/
def selSize : {k : ℕ} → Sel k → ℕ
  | 0, () => 0
  | _ + 1, (pL, pR, sL, sR) => pL.card + pR.card + selSize sL + selSize sR

/-- Subset of `Fin 256` picked from the inverse pair `{a, 256 - a}`. -/
def pairSet (a : ℕ) (p : Finset Bool) : Finset (Fin 256) :=
  p.image fun b => ⟨(if b then 256 - a else a) % 256, Nat.mod_lt _ (by decide : 0 < 256)⟩

theorem card_pairSet {a : ℕ} (ha : 1 ≤ a ∧ a ≤ 127) (p : Finset Bool) :
    (pairSet a p).card = p.card := by
  apply card_image_of_injOn
  intro b1 _ b2 _ h
  have hv := congrArg Fin.val h
  cases b1 <;> cases b2 <;> simp at hv ⊢ <;> omega

theorem mem_pairSet_bounds {a : ℕ} (ha : 1 ≤ a ∧ a ≤ 127) {p : Finset Bool}
    {j : Fin 256} (hj : j ∈ pairSet a p) :
    j.val = a ∨ j.val = 256 - a := by
  obtain ⟨b, _, rfl⟩ := mem_image.mp hj
  cases b <;> simp <;> omega

theorem pairSet_mod_eq {a : ℕ} (ha : 1 ≤ a ∧ a ≤ 127) {p : Finset Bool}
    {j : Fin 256} (hj : j ∈ pairSet a p) :
    j.val % 2 = a % 2 := by
  rcases mem_pairSet_bounds ha hj with h | h <;> omega

/-- List of all pair representatives strictly below `node` at height `k`. -/
def childNodes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, node =>
    let l := node / 2
    let r := 128 - node / 2
    l :: r :: childNodes k l ++ childNodes k r

/-- All 127 pair representatives of the complete tree rooted at `64`. -/
def allNodes : List ℕ := 64 :: childNodes 6 64

theorem allNodes_nodup : allNodes.Nodup := by decide +kernel
theorem allNodes_bounds : ∀ a ∈ allNodes, 1 ≤ a ∧ a ≤ 127 := by decide +kernel
theorem allNodes_length : allNodes.length = 127 := by decide +kernel

/-- Evenness of every internal node at height `≥ 1` and oddness at height `0`. -/
def evenAt : ℕ → ℕ → Bool
  | 0, node => node % 2 == 1
  | k + 1, node => node % 2 == 0 && evenAt k (node / 2) && evenAt k (128 - node / 2)

theorem tree_parity_ok : evenAt 6 64 = true := by decide +kernel

/-- Selected sites strictly below `node` at subtree height `k`. -/
def sitesAt : {k : ℕ} → (node : ℕ) → Sel k → Finset (Fin 256)
  | 0, _, () => ∅
  | _ + 1, node, (pL, pR, sL, sR) =>
    let l := node / 2
    let r := 128 - node / 2
    pairSet l pL ∪ pairSet r pR ∪ sitesAt l sL ∪ sitesAt r sR

/-- Selected sites of a full selection (including the root pair `{64, 192}`). -/
def fullSites (fs : FullSel) : Finset (Fin 256) :=
  pairSet 64 fs.1 ∪ sitesAt 64 fs.2

private def repOf (j : Fin 256) : ℕ := if j.val ≤ 127 then j.val else 256 - j.val

private theorem repOf_pairSet {a : ℕ} (ha : 1 ≤ a ∧ a ≤ 127) {p : Finset Bool}
    {j : Fin 256} (hj : j ∈ pairSet a p) : repOf j = a := by
  rcases mem_pairSet_bounds ha hj with h | h <;> simp only [repOf, h]
  · rw [if_pos ha.2]
  · rw [if_neg (by omega)]; omega

private theorem repOf_sitesAt : ∀ {k : ℕ} (node : ℕ) {s : Sel k} {j : Fin 256},
    (∀ a ∈ childNodes k node, 1 ≤ a ∧ a ≤ 127) →
    j ∈ sitesAt node s → repOf j ∈ childNodes k node
  | 0, _, (), _, _, hj => by simp [sitesAt] at hj
  | k + 1, node, (pL, pR, sL, sR), j, hb, hj => by
    have hl : 1 ≤ node / 2 ∧ node / 2 ≤ 127 := hb _ (by simp [childNodes])
    have hr : 1 ≤ 128 - node / 2 ∧ 128 - node / 2 ≤ 127 := hb _ (by simp [childNodes])
    have hbL : ∀ a ∈ childNodes k (node / 2), 1 ≤ a ∧ a ≤ 127 :=
      fun a ha => hb a (by simp [childNodes, ha])
    have hbR : ∀ a ∈ childNodes k (128 - node / 2), 1 ≤ a ∧ a ≤ 127 :=
      fun a ha => hb a (by simp [childNodes, ha])
    simp only [sitesAt, mem_union] at hj
    simp only [childNodes, List.mem_append, List.mem_cons]
    rcases hj with ((h | h) | h) | h
    · exact Or.inl (Or.inl (repOf_pairSet hl h))
    · exact Or.inl (Or.inr (Or.inl (repOf_pairSet hr h)))
    · exact Or.inl (Or.inr (Or.inr (repOf_sitesAt (node / 2) hbL h)))
    · exact Or.inr (repOf_sitesAt (128 - node / 2) hbR h)

private theorem pairSet_inj_of_subset {a : ℕ} (ha : 1 ≤ a ∧ a ≤ 127) {p q : Finset Bool}
    (h : pairSet a p = pairSet a q) : p = q := by
  ext b
  let elem : Fin 256 := ⟨(if b then 256 - a else a) % 256, Nat.mod_lt _ (by decide : 0 < 256)⟩
  have hm (r : Finset Bool) : elem ∈ pairSet a r ↔ b ∈ r := by
    constructor
    · intro hx
      obtain ⟨b', hb', he⟩ := mem_image.mp hx
      have hv := congrArg Fin.val he
      cases b <;> cases b' <;> simp [elem] at hv ⊢ <;> omega
    · intro hb; exact mem_image.mpr ⟨b, hb, rfl⟩
  rw [← hm p, ← hm q, h]

private theorem child_disj {k node : ℕ} {pL pR : Finset Bool} {sL sR : Sel k}
    (hnd : (childNodes (k + 1) node).Nodup)
    (hb : ∀ a ∈ childNodes (k + 1) node, 1 ≤ a ∧ a ≤ 127) :
    Disjoint (pairSet (node / 2) pL) (pairSet (128 - node / 2) pR) ∧
    Disjoint (pairSet (node / 2) pL ∪ pairSet (128 - node / 2) pR) (sitesAt (node / 2) sL) ∧
    Disjoint (pairSet (node / 2) pL ∪ pairSet (128 - node / 2) pR ∪ sitesAt (node / 2) sL)
      (sitesAt (128 - node / 2) sR) := by
  have hnd' : (childNodes (k + 1) node).Nodup := hnd
  rw [childNodes, List.nodup_append] at hnd'
  obtain ⟨hleft_nd, _, hLR⟩ := hnd'
  simp only [List.nodup_cons, List.mem_cons, not_or] at hleft_nd
  obtain ⟨⟨hl_ne_r, hl_not_L⟩, hr_not_L, _⟩ := hleft_nd
  have hl_not_R : node / 2 ∉ childNodes k (128 - node / 2) :=
    fun h => hLR _ (by simp) _ h rfl
  have hr_not_R : 128 - node / 2 ∉ childNodes k (128 - node / 2) :=
    fun h => hLR _ (by simp) _ h rfl
  have hbl : 1 ≤ node / 2 ∧ node / 2 ≤ 127 := hb _ (by simp [childNodes])
  have hbr : 1 ≤ 128 - node / 2 ∧ 128 - node / 2 ≤ 127 := hb _ (by simp [childNodes])
  have hbL : ∀ a ∈ childNodes k (node / 2), 1 ≤ a ∧ a ≤ 127 :=
    fun a ha => hb a (by simp [childNodes, ha])
  have hbR : ∀ a ∈ childNodes k (128 - node / 2), 1 ≤ a ∧ a ≤ 127 :=
    fun a ha => hb a (by simp [childNodes, ha])
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun j h1 h2 =>
      hl_ne_r ((repOf_pairSet hbl h1).symm.trans (repOf_pairSet hbr h2))
  · exact Finset.disjoint_left.mpr fun j h1 h2 => by
      rcases mem_union.mp h1 with h1 | h1
      · exact hl_not_L (repOf_pairSet hbl h1 ▸ repOf_sitesAt (node / 2) hbL h2)
      · exact hr_not_L (repOf_pairSet hbr h1 ▸ repOf_sitesAt (node / 2) hbL h2)
  · exact Finset.disjoint_left.mpr fun j h1 h2 => by
      rcases mem_union.mp h1 with h1 | h1
      · rcases mem_union.mp h1 with h1 | h1
        · exact hl_not_R (repOf_pairSet hbl h1 ▸ repOf_sitesAt (128 - node / 2) hbR h2)
        · exact hr_not_R (repOf_pairSet hbr h1 ▸ repOf_sitesAt (128 - node / 2) hbR h2)
      · exact hLR _ (by simp [repOf_sitesAt (node / 2) hbL h1]) _
          (repOf_sitesAt (128 - node / 2) hbR h2) rfl

private theorem child_nodup_sub {k node : ℕ} (hnd : (childNodes (k + 1) node).Nodup) :
    (childNodes k (node / 2)).Nodup ∧ (childNodes k (128 - node / 2)).Nodup := by
  rw [childNodes, List.nodup_append] at hnd
  simp only [List.nodup_cons] at hnd
  exact ⟨hnd.1.2.2, hnd.2.1⟩

private theorem sitesAt_inj : ∀ {k : ℕ} (node : ℕ),
    (childNodes k node).Nodup →
    (∀ a ∈ childNodes k node, 1 ≤ a ∧ a ≤ 127) →
    Function.Injective (sitesAt (k := k) node)
  | 0, _, _, _, (), (), _ => rfl
  | k + 1, node, hnd, hb, (pL1, pR1, sL1, sR1), (pL2, pR2, sL2, sR2), heq => by
    obtain ⟨hndL, hndR⟩ := child_nodup_sub hnd
    have hnd' := hnd
    rw [childNodes, List.nodup_append] at hnd'
    have hleft_nd := hnd'.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hleft_nd
    obtain ⟨⟨hl_ne_r, hl_not_L⟩, hr_not_L, _⟩ := hleft_nd
    have hLR := hnd'.2.2
    have hl_not_R : node / 2 ∉ childNodes k (128 - node / 2) := fun h => hLR _ (by simp) _ h rfl
    have hr_not_R : 128 - node / 2 ∉ childNodes k (128 - node / 2) := fun h => hLR _ (by simp) _ h rfl
    have hbl : 1 ≤ node / 2 ∧ node / 2 ≤ 127 := hb _ (by simp [childNodes])
    have hbr : 1 ≤ 128 - node / 2 ∧ 128 - node / 2 ≤ 127 := hb _ (by simp [childNodes])
    have hbL : ∀ a ∈ childNodes k (node / 2), 1 ≤ a ∧ a ≤ 127 :=
      fun a ha => hb a (by simp only [childNodes, List.mem_append, List.mem_cons]; tauto)
    have hbR : ∀ a ∈ childNodes k (128 - node / 2), 1 ≤ a ∧ a ≤ 127 :=
      fun a ha => hb a (by simp only [childNodes, List.mem_append, List.mem_cons]; tauto)
    have eq_pL : pairSet (node / 2) pL1 = pairSet (node / 2) pL2 := by
      have hf (pL pR : Finset Bool) (sL sR : Sel k) :
          (sitesAt (k := k + 1) node (pL, pR, sL, sR)).filter (fun j => repOf j = node / 2) =
          pairSet (node / 2) pL := by
        ext j; simp only [sitesAt, mem_filter, mem_union]
        constructor
        · rintro ⟨((h | h) | h) | h, hr⟩
          · exact h
          · exact (hl_ne_r (hr.symm.trans (repOf_pairSet hbr h))).elim
          · exact (hl_not_L (hr ▸ repOf_sitesAt (node / 2) hbL h)).elim
          · exact (hl_not_R (hr ▸ repOf_sitesAt (128 - node / 2) hbR h)).elim
        · intro h; exact ⟨Or.inl (Or.inl (Or.inl h)), repOf_pairSet hbl h⟩
      rw [← hf pL1 pR1 sL1 sR1, ← hf pL2 pR2 sL2 sR2, heq]
    have eq_pR : pairSet (128 - node / 2) pR1 = pairSet (128 - node / 2) pR2 := by
      have hf (pL pR : Finset Bool) (sL sR : Sel k) :
          (sitesAt (k := k + 1) node (pL, pR, sL, sR)).filter (fun j => repOf j = 128 - node / 2) =
          pairSet (128 - node / 2) pR := by
        ext j; simp only [sitesAt, mem_filter, mem_union]
        constructor
        · rintro ⟨((h | h) | h) | h, hr⟩
          · exact (hl_ne_r ((repOf_pairSet hbl h).symm.trans hr)).elim
          · exact h
          · exact (hr_not_L (hr ▸ repOf_sitesAt (node / 2) hbL h)).elim
          · exact (hr_not_R (hr ▸ repOf_sitesAt (128 - node / 2) hbR h)).elim
        · intro h; exact ⟨Or.inl (Or.inl (Or.inr h)), repOf_pairSet hbr h⟩
      rw [← hf pL1 pR1 sL1 sR1, ← hf pL2 pR2 sL2 sR2, heq]
    have eq_sL : sitesAt (node / 2) sL1 = sitesAt (node / 2) sL2 := by
      have hf (pL pR : Finset Bool) (sL sR : Sel k) :
          (sitesAt (k := k + 1) node (pL, pR, sL, sR)).filter (fun j => repOf j ∈ childNodes k (node / 2)) =
          sitesAt (node / 2) sL := by
        ext j; simp only [sitesAt, mem_filter, mem_union]
        constructor
        · rintro ⟨((h | h) | h) | h, hr⟩
          · exact (hl_not_L (repOf_pairSet hbl h ▸ hr)).elim
          · exact (hr_not_L (repOf_pairSet hbr h ▸ hr)).elim
          · exact h
          · exact (hLR (repOf j) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
              (repOf j) (repOf_sitesAt (128 - node / 2) hbR h) rfl).elim
        · intro h; exact ⟨Or.inl (Or.inr h), repOf_sitesAt (node / 2) hbL h⟩
      rw [← hf pL1 pR1 sL1 sR1, ← hf pL2 pR2 sL2 sR2, heq]
    have eq_sR : sitesAt (128 - node / 2) sR1 = sitesAt (128 - node / 2) sR2 := by
      have hf (pL pR : Finset Bool) (sL sR : Sel k) :
          (sitesAt (k := k + 1) node (pL, pR, sL, sR)).filter (fun j => repOf j ∈ childNodes k (128 - node / 2)) =
          sitesAt (128 - node / 2) sR := by
        ext j; simp only [sitesAt, mem_filter, mem_union]
        constructor
        · rintro ⟨((h | h) | h) | h, hr⟩
          · exact (hl_not_R (repOf_pairSet hbl h ▸ hr)).elim
          · exact (hr_not_R (repOf_pairSet hbr h ▸ hr)).elim
          · exact (hLR (repOf j) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (repOf_sitesAt (node / 2) hbL h))) (repOf j) hr rfl).elim
          · exact h
        · intro h; exact ⟨Or.inr h, repOf_sitesAt (128 - node / 2) hbR h⟩
      rw [← hf pL1 pR1 sL1 sR1, ← hf pL2 pR2 sL2 sR2, heq]
    rw [pairSet_inj_of_subset hbl eq_pL, pairSet_inj_of_subset hbr eq_pR,
      sitesAt_inj (node / 2) hndL hbL eq_sL, sitesAt_inj (128 - node / 2) hndR hbR eq_sR]

private theorem root_nodup_and_bounds :
    (64 : ℕ) ∉ childNodes 6 64 ∧ (childNodes 6 64).Nodup ∧
    (∀ a ∈ childNodes 6 64, 1 ≤ a ∧ a ≤ 127) := by
  have hnd := allNodes_nodup
  simp only [allNodes, List.nodup_cons] at hnd
  exact ⟨hnd.1, hnd.2, fun a ha => allNodes_bounds a (by simp [allNodes, ha])⟩

theorem fullSites_inj : Function.Injective fullSites := by
  rintro ⟨p1, s1⟩ ⟨p2, s2⟩ heq
  obtain ⟨h64, hndC, hbC⟩ := root_nodup_and_bounds
  have hb64 : 1 ≤ 64 ∧ 64 ≤ 127 := by decide
  have hp : pairSet 64 p1 = pairSet 64 p2 := by
    have hf (p : Finset Bool) (s : Sel 6) :
        (fullSites (p, s)).filter (fun j => repOf j = 64) = pairSet 64 p := by
      ext j; simp only [fullSites, mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hr⟩
        · exact h
        · exact (h64 (hr ▸ repOf_sitesAt 64 hbC h)).elim
      · intro h; exact ⟨Or.inl h, repOf_pairSet hb64 h⟩
    rw [← hf p1 s1, ← hf p2 s2, heq]
  have hs : sitesAt 64 s1 = sitesAt 64 s2 := by
    have hf (p : Finset Bool) (s : Sel 6) :
        (fullSites (p, s)).filter (fun j => repOf j ∈ childNodes 6 64) = sitesAt 64 s := by
      ext j; simp only [fullSites, mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hr⟩
        · exact (h64 (repOf_pairSet hb64 h ▸ hr)).elim
        · exact h
      · intro h; exact ⟨Or.inr h, repOf_sitesAt 64 hbC h⟩
    rw [← hf p1 s1, ← hf p2 s2, heq]
  rw [pairSet_inj_of_subset hb64 hp, sitesAt_inj 64 hndC hbC hs]

theorem fullSites_shape (fs : FullSel) :
    (fullSites fs).card = fs.1.card + selSize fs.2 ∧
    (0 : Fin 256) ∉ fullSites fs ∧ (128 : Fin 256) ∉ fullSites fs := by
  obtain ⟨h64, hndC, hbC⟩ := root_nodup_and_bounds
  have hb64 : 1 ≤ 64 ∧ 64 ≤ 127 := by decide
  have hcard_sub : ∀ {k} (node : ℕ) (s : Sel k), (childNodes k node).Nodup →
      (∀ a ∈ childNodes k node, 1 ≤ a ∧ a ≤ 127) → (sitesAt node s).card = selSize s := by
    intro k
    induction k with
    | zero => intro node () _ _; simp [sitesAt, selSize]
    | succ k ih =>
      intro node (pL, pR, sL, sR) hnd' hb'
      obtain ⟨d1, d2, d3⟩ := child_disj hnd' hb'
      obtain ⟨hndL, hndR⟩ := child_nodup_sub hnd'
      have hbl : 1 ≤ node / 2 ∧ node / 2 ≤ 127 := hb' _ (by simp [childNodes])
      have hbr : 1 ≤ 128 - node / 2 ∧ 128 - node / 2 ≤ 127 := hb' _ (by simp [childNodes])
      have hbL : ∀ a ∈ childNodes k (node / 2), 1 ≤ a ∧ a ≤ 127 :=
        fun a ha => hb' a (by simp [childNodes, ha])
      have hbR : ∀ a ∈ childNodes k (128 - node / 2), 1 ≤ a ∧ a ≤ 127 :=
        fun a ha => hb' a (by simp [childNodes, ha])
      simp only [sitesAt, selSize]
      rw [card_union_of_disjoint d3, card_union_of_disjoint d2, card_union_of_disjoint d1,
        card_pairSet hbl, card_pairSet hbr, ih (node / 2) sL hndL hbL,
        ih (128 - node / 2) sR hndR hbR]
  have d0 : Disjoint (pairSet 64 fs.1) (sitesAt 64 fs.2) :=
    Finset.disjoint_left.mpr fun j h1 h2 => h64 (repOf_pairSet hb64 h1 ▸ repOf_sitesAt 64 hbC h2)
  have hmem_rep (j : Fin 256) (hj : j ∈ fullSites fs) : repOf j ∈ allNodes := by
    rcases mem_union.mp hj with h | h
    · simp [allNodes, repOf_pairSet hb64 h]
    · simp [allNodes, repOf_sitesAt 64 hbC h]
  refine ⟨by rw [fullSites, card_union_of_disjoint d0, card_pairSet hb64,
    hcard_sub 64 fs.2 hndC hbC], ?_, ?_⟩
  · intro h0; have := allNodes_bounds _ (hmem_rep 0 h0); simp [repOf] at this
  · intro h128; have := allNodes_bounds _ (hmem_rep 128 h128); simp [repOf] at this

/-! ## 2. Parity of the exponent sum -/

private theorem sum_sitesAt_even : ∀ {k : ℕ} (node : ℕ) {s : Sel k} {u : ℕ},
    1 ≤ k → evenAt k node = true →
    (childNodes k node).Nodup →
    (∀ a ∈ childNodes k node, 1 ≤ a ∧ a ≤ 127) →
    hasPSum s u → (∑ j ∈ sitesAt node s, j.val) % 2 = 0
  | 0, _, _, _, hk, _, _, _, _ => by omega
  | 1, node, (pL, pR, (), ()), u, _, hev, hnd, hb, ⟨uL, uR, hL, hR, huL, huR⟩ => by
    have hL0 : uL = 0 := hL
    have hR0 : uR = 0 := by simpa [hasPSum] using hR
    have heq_card : pL.card = pR.card := by omega
    simp only [evenAt, Bool.and_eq_true, beq_iff_eq] at hev
    obtain ⟨d1, _, _⟩ := child_disj (k := 0) (pL := pL) (pR := pR) (sL := ()) (sR := ()) hnd hb
    have hbl : 1 ≤ node / 2 ∧ node / 2 ≤ 127 := hb _ (by simp [childNodes])
    have hbr : 1 ≤ 128 - node / 2 ∧ 128 - node / 2 ≤ 127 := hb _ (by simp [childNodes])
    have hmodL : (∑ j ∈ pairSet (node / 2) pL, j.val) % 2 = pL.card % 2 := by
      have : ∀ j ∈ pairSet (node / 2) pL, j.val % 2 = 1 := fun j hj => by
        rw [pairSet_mod_eq hbl hj, hev.1.2]
      calc (∑ j ∈ pairSet (node / 2) pL, j.val) % 2
          = (∑ j ∈ pairSet (node / 2) pL, j.val % 2) % 2 := Finset.sum_nat_mod _ _ _
        _ = (∑ _j ∈ pairSet (node / 2) pL, 1) % 2 := by rw [Finset.sum_congr rfl this]
        _ = pL.card % 2 := by simp [card_pairSet hbl]
    have hmodR : (∑ j ∈ pairSet (128 - node / 2) pR, j.val) % 2 = pR.card % 2 := by
      have : ∀ j ∈ pairSet (128 - node / 2) pR, j.val % 2 = 1 := fun j hj => by
        rw [pairSet_mod_eq hbr hj, hev.2]
      calc (∑ j ∈ pairSet (128 - node / 2) pR, j.val) % 2
          = (∑ j ∈ pairSet (128 - node / 2) pR, j.val % 2) % 2 := Finset.sum_nat_mod _ _ _
        _ = (∑ _j ∈ pairSet (128 - node / 2) pR, 1) % 2 := by rw [Finset.sum_congr rfl this]
        _ = pR.card % 2 := by simp [card_pairSet hbr]
    simp only [sitesAt, union_empty]
    rw [sum_union d1]; omega
  | k + 2, node, (pL, pR, sL, sR), u, _, hev, hnd, hb, ⟨uL, uR, hL, hR, _, _⟩ => by
    have hsplit : (node % 2 == 0 && evenAt (k + 1) (node / 2)) = true ∧
        evenAt (k + 1) (128 - node / 2) = true := by
      rw [evenAt] at hev; exact (Bool.and_eq_true _ _).mp hev
    have hevL_sub : evenAt (k + 1) (node / 2) = true :=
      ((Bool.and_eq_true _ _).mp hsplit.1).2
    have hevR_sub : evenAt (k + 1) (128 - node / 2) = true := hsplit.2
    have hevL : (node / 2) % 2 = 0 := by
      have h : ((node / 2) % 2 == 0 && evenAt k ((node / 2) / 2) &&
        evenAt k (128 - (node / 2) / 2)) = true := by rw [evenAt] at hevL_sub; exact hevL_sub
      simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1
    have hevR : (128 - node / 2) % 2 = 0 := by
      have h : ((128 - node / 2) % 2 == 0 && evenAt k ((128 - node / 2) / 2) &&
        evenAt k (128 - (128 - node / 2) / 2)) = true := by rw [evenAt] at hevR_sub; exact hevR_sub
      simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1
    obtain ⟨d1, d2, d3⟩ := child_disj hnd hb
    obtain ⟨hndL, hndR⟩ := child_nodup_sub hnd
    have hbl : 1 ≤ node / 2 ∧ node / 2 ≤ 127 := hb _ (by simp [childNodes])
    have hbr : 1 ≤ 128 - node / 2 ∧ 128 - node / 2 ≤ 127 := hb _ (by simp [childNodes])
    have hbL : ∀ a ∈ childNodes (k + 1) (node / 2), 1 ≤ a ∧ a ≤ 127 :=
      fun a ha => hb a (by rw [childNodes]; simp only [List.mem_append, List.mem_cons]; exact Or.inl (Or.inr (Or.inr ha)))
    have hbR : ∀ a ∈ childNodes (k + 1) (128 - node / 2), 1 ≤ a ∧ a ≤ 127 :=
      fun a ha => hb a (by rw [childNodes]; simp only [List.mem_append, List.mem_cons]; exact Or.inr ha)
    have eL : (∑ j ∈ pairSet (node / 2) pL, j.val) % 2 = 0 := by
      have : ∀ j ∈ pairSet (node / 2) pL, j.val % 2 = 0 := fun j hj => by
        rw [pairSet_mod_eq hbl hj, hevL]
      calc (∑ j ∈ pairSet (node / 2) pL, j.val) % 2
          = (∑ j ∈ pairSet (node / 2) pL, j.val % 2) % 2 := Finset.sum_nat_mod _ _ _
        _ = (∑ _j ∈ pairSet (node / 2) pL, 0) % 2 := by rw [Finset.sum_congr rfl this]
        _ = 0 := by simp
    have eR : (∑ j ∈ pairSet (128 - node / 2) pR, j.val) % 2 = 0 := by
      have : ∀ j ∈ pairSet (128 - node / 2) pR, j.val % 2 = 0 := fun j hj => by
        rw [pairSet_mod_eq hbr hj, hevR]
      calc (∑ j ∈ pairSet (128 - node / 2) pR, j.val) % 2
          = (∑ j ∈ pairSet (128 - node / 2) pR, j.val % 2) % 2 := Finset.sum_nat_mod _ _ _
        _ = (∑ _j ∈ pairSet (128 - node / 2) pR, 0) % 2 := by rw [Finset.sum_congr rfl this]
        _ = 0 := by simp
    have sLe := sum_sitesAt_even (node / 2) (by omega) hevL_sub hndL hbL hL
    have sRe := sum_sitesAt_even (128 - node / 2) (by omega) hevR_sub hndR hbR hR
    simp only [sitesAt]
    rw [sum_union d3, sum_union d2, sum_union d1]; omega

theorem fullSites_sum_even (fs : FullSel) (h : ∃ u, hasPSum fs.2 u) :
    (∑ j ∈ fullSites fs, j.val) % 2 = 0 := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨h64, hndC, hbC⟩ := root_nodup_and_bounds
  have hb64 : 1 ≤ 64 ∧ 64 ≤ 127 := by decide
  have d0 : Disjoint (pairSet 64 fs.1) (sitesAt 64 fs.2) :=
    Finset.disjoint_left.mpr fun j h1 h2 => h64 (repOf_pairSet hb64 h1 ▸ repOf_sitesAt 64 hbC h2)
  have e64 : (∑ j ∈ pairSet 64 fs.1, j.val) % 2 = 0 := by
    have : ∀ j ∈ pairSet 64 fs.1, j.val % 2 = 0 := fun j hj => by
      rw [pairSet_mod_eq hb64 hj]
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl this]; simp
  have eC := sum_sitesAt_even 64 (by decide) tree_parity_ok hndC hbC hu
  rw [fullSites, sum_union d0]; omega

/-! ## 3. Algebraic identities for `U_a`, `L_T(0)`, `L_T(1)^2`, and `L_T(-1)^2` -/

variable {F : Type} [Field F]

/-- `U_a(ζ) = (1 - ζ^a)(1 - ζ^{-a}) = (1 - ζ^a)(1 - ζ^{256 - a})`. -/
def Uval (ζ : F) (a : ℕ) : F := (1 - ζ ^ a) * (1 - ζ ^ (256 - a))

theorem Uval_ne_zero {ζ : F} (hord : ∀ k, 0 < k → k < 256 → ζ ^ k ≠ 1)
    {a : ℕ} (ha : 1 ≤ a ∧ a ≤ 127) : Uval ζ a ≠ 0 :=
  mul_ne_zero
    (sub_ne_zero.mpr (hord a (by omega) (by omega)).symm)
    (sub_ne_zero.mpr (hord (256 - a) (by omega) (by omega)).symm)

theorem Uval_double {ζ : F} (hζ128 : ζ ^ 128 = -1) {b : ℕ} (hb : 1 ≤ b ∧ b ≤ 63) :
    Uval ζ (2 * b) = Uval ζ b * Uval ζ (128 - b) := by
  have e1 : 1 - ζ ^ (2 * b) = (1 - ζ ^ b) * (1 - ζ ^ (256 - (128 - b))) := by
    have h1 : 256 - (128 - b) = 128 + b := by omega
    rw [h1, pow_add, hζ128, show 2 * b = b + b by omega, pow_add]; ring
  have e2 : 1 - ζ ^ (256 - 2 * b) = (1 - ζ ^ (256 - b)) * (1 - ζ ^ (128 - b)) := by
    have ha : 256 - b = 128 + (128 - b) := by omega
    have hb2 : 256 - 2 * b = (128 - b) + (128 - b) := by omega
    rw [ha, hb2, pow_add, pow_add, hζ128]; ring
  simp only [Uval, e1, e2]; ring

/-- Product of `U_a` over leaves strictly below `node` at height `k`, raised to `u`. -/
def leafU (ζ : F) : ℕ → ℕ → ℕ → F
  | 0, node, u => Uval ζ node ^ u
  | k + 1, node, u => leafU ζ k (node / 2) u * leafU ζ k (128 - node / 2) u

/-- Product of `U_a^{x_a}` over all pairs strictly below `node`. -/
def prodU (ζ : F) : {k : ℕ} → ℕ → Sel k → F
  | 0, _, () => 1
  | _ + 1, node, (pL, pR, sL, sR) =>
    Uval ζ (node / 2) ^ pL.card * Uval ζ (128 - node / 2) ^ pR.card *
      prodU ζ (node / 2) sL * prodU ζ (128 - node / 2) sR

/-- Product of `U_{128 - a}^{x_a}` over all pairs strictly below `node`. -/
def prodUNeg (ζ : F) : {k : ℕ} → ℕ → Sel k → F
  | 0, _, () => 1
  | _ + 1, node, (pL, pR, sL, sR) =>
    Uval ζ (128 - node / 2) ^ pL.card * Uval ζ (node / 2) ^ pR.card *
      prodUNeg ζ (node / 2) sL * prodUNeg ζ (128 - node / 2) sR

/-- Ratio `∏_{internal v = 2b} (U_{128 - b} / U_b)^{d_v}` determined solely by `d`. -/
def ratioD (ζ : F) : {k : ℕ} → ℕ → DVec k → F
  | 0, _, () => 1
  | _ + 1, node, (d, dL, dR) =>
    (Uval ζ (128 - node / 2) / Uval ζ (node / 2)) ^ ((d.val : ℤ) - 2) *
      ratioD ζ (node / 2) dL * ratioD ζ (128 - node / 2) dR

/-- All internal nodes satisfy `node = 2 * (node / 2)` and `1 ≤ node / 2 ≤ 63`. -/
def validDoubling : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, node =>
    let b := node / 2
    (node == 2 * b) && (1 ≤ b) && (b ≤ 63) &&
      validDoubling k b && validDoubling k (128 - b)

theorem tree_doubling_ok : validDoubling 6 64 = true := by decide +kernel

theorem prodU_mul_node {ζ : F} (hζ128 : ζ ^ 128 = -1) :
    ∀ {k} (node : ℕ) (s : Sel k) {u t : ℕ},
      validDoubling k node = true →
      hasPSum s u → u ≤ t →
      Uval ζ node ^ (t - u) * prodU ζ node s = leafU ζ k node t
  | 0, _, (), u, t, _, hu, _ => by
    have h0 : u = 0 := hu; subst h0; simp [prodU, leafU]
  | k + 1, node, (pL, pR, sL, sR), u, t, hvd, ⟨uL, uR, hL, hR, huL, huR⟩, hut => by
    have hvd' := hvd
    simp only [validDoubling, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvd'
    obtain ⟨⟨⟨⟨heq, hb1⟩, hb2⟩, vdL⟩, vdR⟩ := hvd'
    have hdbl : Uval ζ node = Uval ζ (node / 2) * Uval ζ (128 - node / 2) := by
      conv_lhs => rw [heq]
      exact Uval_double hζ128 ⟨hb1, hb2⟩
    have huL' : uL + pL.card = u := huL
    have huR' : uR + pR.card = u := huR
    have iL := prodU_mul_node hζ128 (node / 2) sL (t := t) vdL hL (by omega)
    have iR := prodU_mul_node hζ128 (128 - node / 2) sR (t := t) vdR hR (by omega)
    have eL : t - u + pL.card = t - uL := by omega
    have eR : t - u + pR.card = t - uR := by omega
    simp only [prodU, leafU, hdbl, mul_pow]
    calc Uval ζ (node / 2) ^ (t - u) * Uval ζ (128 - node / 2) ^ (t - u) *
          (Uval ζ (node / 2) ^ pL.card * Uval ζ (128 - node / 2) ^ pR.card *
            prodU ζ (node / 2) sL * prodU ζ (128 - node / 2) sR)
      _ = (Uval ζ (node / 2) ^ (t - u + pL.card) * prodU ζ (node / 2) sL) *
          (Uval ζ (128 - node / 2) ^ (t - u + pR.card) * prodU ζ (128 - node / 2) sR) := by
            rw [pow_add, pow_add]; ring
      _ = leafU ζ k (node / 2) t * leafU ζ k (128 - node / 2) t := by rw [eL, eR, iL, iR]

theorem prodUNeg_eq_ratio {ζ : F} (hord : ∀ k, 0 < k → k < 256 → ζ ^ k ≠ 1) :
    ∀ {k} (node : ℕ) (s : Sel k),
      (∀ a ∈ childNodes k node, 1 ≤ a ∧ a ≤ 127) →
      prodUNeg ζ node s = prodU ζ node s * ratioD ζ node (selD s)
  | 0, _, (), _ => by simp [prodUNeg, prodU, selD, ratioD]
  | k + 1, node, (pL, pR, sL, sR), hb => by
    have hbl : 1 ≤ node / 2 ∧ node / 2 ≤ 127 := hb _ (by simp [childNodes])
    have hbr : 1 ≤ 128 - node / 2 ∧ 128 - node / 2 ≤ 127 := hb _ (by simp [childNodes])
    have hbL : ∀ a ∈ childNodes k (node / 2), 1 ≤ a ∧ a ≤ 127 :=
      fun a ha => hb a (by simp [childNodes, ha])
    have hbR : ∀ a ∈ childNodes k (128 - node / 2), 1 ≤ a ∧ a ≤ 127 :=
      fun a ha => hb a (by simp [childNodes, ha])
    have hUL := Uval_ne_zero hord hbl
    have hUR := Uval_ne_zero hord hbr
    have hstep : Uval ζ (128 - node / 2) ^ pL.card * Uval ζ (node / 2) ^ pR.card =
        Uval ζ (node / 2) ^ pL.card * Uval ζ (128 - node / 2) ^ pR.card *
          (Uval ζ (128 - node / 2) / Uval ζ (node / 2)) ^ (((nodeDiff pL pR).val : ℤ) - 2) := by
      have hexp : ((nodeDiff pL pR).val : ℤ) - 2 = (pL.card : ℤ) - (pR.card : ℤ) := by
        have hL : pL.card ≤ 2 := (card_le_univ pL).trans_eq (by decide)
        change ((pL.card + 2 - pR.card : ℕ) : ℤ) - 2 = (pL.card : ℤ) - (pR.card : ℤ)
        have hR : pR.card ≤ 2 := (card_le_univ pR).trans_eq (by decide)
        omega
      rw [hexp, zpow_sub₀ (div_ne_zero hUR hUL), div_zpow, div_zpow]
      simp only [zpow_natCast]
      field_simp [hUL, hUR]
    simp only [prodUNeg, prodU, ratioD, selD]
    rw [prodUNeg_eq_ratio hord (node / 2) sL hbL,
      prodUNeg_eq_ratio hord (128 - node / 2) sR hbR, hstep]
    ring

/-! ## 4. Three-point locator evaluation and `256` / `2` cardinality bounds -/

theorem eval_zero_full {ζ : F} (fs : FullSel) :
    ∏ j ∈ fullSites fs, (0 - ζ ^ j.val) =
      (-1) ^ (fullSites fs).card * ζ ^ (∑ j ∈ fullSites fs, j.val) := by
  calc ∏ j ∈ fullSites fs, (0 - ζ ^ j.val)
      = ∏ j ∈ fullSites fs, ((-1 : F) * ζ ^ j.val) := prod_congr rfl fun _ _ => by ring
    _ = (-1) ^ (fullSites fs).card * ζ ^ (∑ j ∈ fullSites fs, j.val) := by
        rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]

private theorem sq_one_factor {ζ : F} (hζ256 : ζ ^ 256 = 1) {a : ℕ} (ha : 1 ≤ a ∧ a ≤ 127)
    {j : Fin 256} (hj : j.val = a ∨ j.val = 256 - a) :
    (1 - ζ ^ j.val) ^ 2 = -ζ ^ j.val * Uval ζ a := by
  have hmul : ζ ^ j.val * ζ ^ (256 - j.val) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt j.isLt), hζ256]
  have hU : Uval ζ a = (1 - ζ ^ j.val) * (1 - ζ ^ (256 - j.val)) := by
    rcases hj with h | h
    · simp only [Uval, h]
    · simp only [Uval, h, show 256 - (256 - a) = a by omega, mul_comm]
  rw [hU]
  linear_combination (ζ ^ j.val - 1) * hmul

private theorem sq_neg_factor {ζ : F} (hζ128 : ζ ^ 128 = -1) {a : ℕ} (ha : 1 ≤ a ∧ a ≤ 127)
    {j : Fin 256} (hj : j.val = a ∨ j.val = 256 - a) :
    (-1 - ζ ^ j.val) ^ 2 = ζ ^ j.val * Uval ζ (128 - a) := by
  have hζ256 : ζ ^ 256 = 1 := by
    rw [show (256 : ℕ) = 128 + 128 by rfl, pow_add, hζ128]; ring
  have hmul : ζ ^ j.val * ζ ^ (256 - j.val) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt j.isLt), hζ256]
  have hU : Uval ζ (128 - a) = (1 + ζ ^ j.val) * (1 + ζ ^ (256 - j.val)) := by
    have e1 : ζ ^ (128 - a) = -ζ ^ (256 - a) := by
      have : 256 - a = 128 + (128 - a) := by omega
      rw [this, pow_add, hζ128]; ring
    have e2 : ζ ^ (256 - (128 - a)) = -ζ ^ a := by
      have : 256 - (128 - a) = 128 + a := by omega
      rw [this, pow_add, hζ128]; ring
    simp only [Uval, e1, e2, sub_neg_eq_add]
    rcases hj with h | h
    · rw [h, mul_comm]
    · rw [h, show 256 - (256 - a) = a by omega]
  rw [hU]
  calc (-1 - ζ ^ j.val) ^ 2
      = 1 + 2 * ζ ^ j.val + (ζ ^ j.val) ^ 2 := by ring
    _ = ζ ^ j.val * ζ ^ (256 - j.val) + 2 * ζ ^ j.val + (ζ ^ j.val) ^ 2 := by rw [hmul]
    _ = ζ ^ j.val * ((1 + ζ ^ j.val) * (1 + ζ ^ (256 - j.val))) := by
        have : ζ ^ j.val * (ζ ^ j.val * ζ ^ (256 - j.val)) = ζ ^ j.val := by rw [hmul, mul_one]
        linear_combination -this

private theorem prod_sq_pairSet_one {ζ : F} (hζ256 : ζ ^ 256 = 1) {a : ℕ}
    (ha : 1 ≤ a ∧ a ≤ 127) (p : Finset Bool) :
    (∏ j ∈ pairSet a p, (1 - ζ ^ j.val)) ^ 2 =
      (-1) ^ p.card * ζ ^ (∑ j ∈ pairSet a p, j.val) * Uval ζ a ^ p.card := by
  rw [← prod_pow]
  have h : ∏ j ∈ pairSet a p, (1 - ζ ^ j.val) ^ 2 =
      ∏ j ∈ pairSet a p, ((-1 : F) * ζ ^ j.val * Uval ζ a) := by
    refine prod_congr rfl fun j hj => ?_
    rw [sq_one_factor hζ256 ha (mem_pairSet_bounds ha hj)]; ring
  rw [h, prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_pairSet ha,
    prod_pow_eq_pow_sum]

private theorem prod_sq_pairSet_neg {ζ : F} (hζ128 : ζ ^ 128 = -1) {a : ℕ}
    (ha : 1 ≤ a ∧ a ≤ 127) (p : Finset Bool) :
    (∏ j ∈ pairSet a p, (-1 - ζ ^ j.val)) ^ 2 =
      ζ ^ (∑ j ∈ pairSet a p, j.val) * Uval ζ (128 - a) ^ p.card := by
  rw [← prod_pow]
  have h : ∏ j ∈ pairSet a p, (-1 - ζ ^ j.val) ^ 2 =
      ∏ j ∈ pairSet a p, (ζ ^ j.val * Uval ζ (128 - a)) :=
    prod_congr rfl fun j hj => sq_neg_factor hζ128 ha (mem_pairSet_bounds ha hj)
  rw [h, prod_mul_distrib, prod_const, card_pairSet ha, prod_pow_eq_pow_sum]

private theorem prod_sq_sitesAt_one {ζ : F} (hζ256 : ζ ^ 256 = 1) :
    ∀ {k} (node : ℕ) (s : Sel k),
      (childNodes k node).Nodup →
      (∀ a ∈ childNodes k node, 1 ≤ a ∧ a ≤ 127) →
      (∏ j ∈ sitesAt node s, (1 - ζ ^ j.val)) ^ 2 =
        (-1) ^ selSize s * ζ ^ (∑ j ∈ sitesAt node s, j.val) * prodU ζ node s
  | 0, _, (), _, _ => by simp [sitesAt, selSize, prodU]
  | k + 1, node, (pL, pR, sL, sR), hnd, hb => by
    obtain ⟨d1, d2, d3⟩ := child_disj hnd hb
    obtain ⟨hndL, hndR⟩ := child_nodup_sub hnd
    have hbl : 1 ≤ node / 2 ∧ node / 2 ≤ 127 := hb _ (by simp [childNodes])
    have hbr : 1 ≤ 128 - node / 2 ∧ 128 - node / 2 ≤ 127 := hb _ (by simp [childNodes])
    have hbL : ∀ a ∈ childNodes k (node / 2), 1 ≤ a ∧ a ≤ 127 :=
      fun a ha => hb a (by simp [childNodes, ha])
    have hbR : ∀ a ∈ childNodes k (128 - node / 2), 1 ≤ a ∧ a ≤ 127 :=
      fun a ha => hb a (by simp [childNodes, ha])
    simp only [sitesAt, selSize, prodU]
    rw [prod_union d3, prod_union d2, prod_union d1, mul_pow, mul_pow, mul_pow,
      sum_union d3, sum_union d2, sum_union d1,
      prod_sq_pairSet_one hζ256 hbl, prod_sq_pairSet_one hζ256 hbr,
      prod_sq_sitesAt_one hζ256 (node / 2) sL hndL hbL,
      prod_sq_sitesAt_one hζ256 (128 - node / 2) sR hndR hbR]
    simp only [pow_add]; ring

private theorem prod_sq_sitesAt_neg {ζ : F} (hζ128 : ζ ^ 128 = -1) :
    ∀ {k} (node : ℕ) (s : Sel k),
      (childNodes k node).Nodup →
      (∀ a ∈ childNodes k node, 1 ≤ a ∧ a ≤ 127) →
      (∏ j ∈ sitesAt node s, (-1 - ζ ^ j.val)) ^ 2 =
        ζ ^ (∑ j ∈ sitesAt node s, j.val) * prodUNeg ζ node s
  | 0, _, (), _, _ => by simp [sitesAt, prodUNeg]
  | k + 1, node, (pL, pR, sL, sR), hnd, hb => by
    obtain ⟨d1, d2, d3⟩ := child_disj hnd hb
    obtain ⟨hndL, hndR⟩ := child_nodup_sub hnd
    have hbl : 1 ≤ node / 2 ∧ node / 2 ≤ 127 := hb _ (by simp [childNodes])
    have hbr : 1 ≤ 128 - node / 2 ∧ 128 - node / 2 ≤ 127 := hb _ (by simp [childNodes])
    have hbL : ∀ a ∈ childNodes k (node / 2), 1 ≤ a ∧ a ≤ 127 :=
      fun a ha => hb a (by simp [childNodes, ha])
    have hbR : ∀ a ∈ childNodes k (128 - node / 2), 1 ≤ a ∧ a ≤ 127 :=
      fun a ha => hb a (by simp [childNodes, ha])
    simp only [sitesAt, prodUNeg]
    rw [prod_union d3, prod_union d2, prod_union d1, mul_pow, mul_pow, mul_pow,
      sum_union d3, sum_union d2, sum_union d1,
      prod_sq_pairSet_neg hζ128 hbl, prod_sq_pairSet_neg hζ128 hbr,
      show 128 - (128 - node / 2) = node / 2 by omega,
      prod_sq_sitesAt_neg hζ128 (node / 2) sL hndL hbL,
      prod_sq_sitesAt_neg hζ128 (128 - node / 2) sR hndR hbR]
    simp only [pow_add]; ring

theorem eval_one_sq_full {ζ : F} (hζ128 : ζ ^ 128 = -1) (fs : FullSel) {u : ℕ}
    (hp : hasPSum fs.2 u) (ht : u + fs.1.card = 7) (hsz : fs.1.card + selSize fs.2 = 130) :
    (∏ j ∈ fullSites fs, (1 - ζ ^ j.val)) ^ 2 =
      ζ ^ ((∑ j ∈ fullSites fs, j.val) % 256) * leafU ζ 6 64 7 := by
  have hζ256 : ζ ^ 256 = 1 := by
    rw [show (256 : ℕ) = 128 + 128 by rfl, pow_add, hζ128]; ring
  obtain ⟨h64, hndC, hbC⟩ := root_nodup_and_bounds
  have hb64 : 1 ≤ 64 ∧ 64 ≤ 127 := by decide
  have d0 : Disjoint (pairSet 64 fs.1) (sitesAt 64 fs.2) :=
    Finset.disjoint_left.mpr fun j h1 h2 => h64 (repOf_pairSet hb64 h1 ▸ repOf_sitesAt 64 hbC h2)
  have hpow : ζ ^ (∑ j ∈ fullSites fs, j.val) = ζ ^ ((∑ j ∈ fullSites fs, j.val) % 256) := by
    conv_lhs => rw [← Nat.mod_add_div (∑ j ∈ fullSites fs, j.val) 256, pow_add, pow_mul, hζ256,
      one_pow, mul_one]
  have h130 : ((-1 : F) ^ fs.1.card) * ((-1 : F) ^ selSize fs.2) = 1 := by
    rw [← pow_add, hsz]; norm_num
  have hroot : Uval ζ 64 ^ fs.1.card * prodU ζ 64 fs.2 = leafU ζ 6 64 7 := by
    rw [show fs.1.card = 7 - u by omega]
    exact prodU_mul_node hζ128 64 fs.2 tree_doubling_ok hp (by omega)
  rw [← hpow, fullSites, prod_union d0, mul_pow, prod_sq_pairSet_one hζ256 hb64,
    prod_sq_sitesAt_one hζ256 64 fs.2 hndC hbC, sum_union d0, pow_add]
  calc (-1) ^ fs.1.card * ζ ^ (∑ j ∈ pairSet 64 fs.1, j.val) * Uval ζ 64 ^ fs.1.card *
        ((-1) ^ selSize fs.2 * ζ ^ (∑ j ∈ sitesAt 64 fs.2, j.val) * prodU ζ 64 fs.2)
    _ = ((-1) ^ fs.1.card * (-1) ^ selSize fs.2) *
        (ζ ^ (∑ j ∈ pairSet 64 fs.1, j.val) * ζ ^ (∑ j ∈ sitesAt 64 fs.2, j.val)) *
        (Uval ζ 64 ^ fs.1.card * prodU ζ 64 fs.2) := by ring
    _ = ζ ^ (∑ j ∈ pairSet 64 fs.1, j.val) * ζ ^ (∑ j ∈ sitesAt 64 fs.2, j.val) *
        leafU ζ 6 64 7 := by rw [h130, one_mul, hroot]

theorem eval_neg_sq_full {ζ : F} (hζ128 : ζ ^ 128 = -1)
    (hord : ∀ k, 0 < k → k < 256 → ζ ^ k ≠ 1) (fs : FullSel)
    (hsz : fs.1.card + selSize fs.2 = 130) :
    (∏ j ∈ fullSites fs, (-1 - ζ ^ j.val)) ^ 2 =
      (∏ j ∈ fullSites fs, (1 - ζ ^ j.val)) ^ 2 * ratioD ζ 64 (selD fs.2) := by
  have hζ256 : ζ ^ 256 = 1 := by
    rw [show (256 : ℕ) = 128 + 128 by rfl, pow_add, hζ128]; ring
  obtain ⟨h64, hndC, hbC⟩ := root_nodup_and_bounds
  have hb64 : 1 ≤ 64 ∧ 64 ≤ 127 := by decide
  have d0 : Disjoint (pairSet 64 fs.1) (sitesAt 64 fs.2) :=
    Finset.disjoint_left.mpr fun j h1 h2 => h64 (repOf_pairSet hb64 h1 ▸ repOf_sitesAt 64 hbC h2)
  have h130 : ((-1 : F) ^ fs.1.card) * ((-1 : F) ^ selSize fs.2) = 1 := by
    rw [← pow_add, hsz]; norm_num
  rw [fullSites, prod_union d0, prod_union d0, mul_pow, mul_pow,
    prod_sq_pairSet_neg hζ128 hb64, prod_sq_sitesAt_neg hζ128 64 fs.2 hndC hbC,
    prod_sq_pairSet_one hζ256 hb64, prod_sq_sitesAt_one hζ256 64 fs.2 hndC hbC,
    prodUNeg_eq_ratio hord 64 fs.2 hbC, show (128 : ℕ) - 64 = 64 by rfl]
  calc ζ ^ (∑ j ∈ pairSet 64 fs.1, j.val) * Uval ζ 64 ^ fs.1.card *
        (ζ ^ (∑ j ∈ sitesAt 64 fs.2, j.val) * (prodU ζ 64 fs.2 * ratioD ζ 64 (selD fs.2)))
    _ = ((-1) ^ fs.1.card * (-1) ^ selSize fs.2) *
        (ζ ^ (∑ j ∈ pairSet 64 fs.1, j.val) * Uval ζ 64 ^ fs.1.card *
          (ζ ^ (∑ j ∈ sitesAt 64 fs.2, j.val) * prodU ζ 64 fs.2) *
          ratioD ζ 64 (selD fs.2)) := by rw [h130, one_mul]; ring
    _ = _ := by ring

/-- At most two square roots of `t` in a field. -/
noncomputable def sqRoots [DecidableEq F] (t : F) : Finset F :=
  by classical exact if h : ∃ y : F, y ^ 2 = t then {h.choose, -h.choose} else ∅

theorem card_sqRoots_le [DecidableEq F] (t : F) : (sqRoots t).card ≤ 2 := by
  unfold sqRoots
  split_ifs
  · exact (card_insert_le _ _).trans (by simp)
  · simp

theorem mem_sqRoots_of_sq_eq [DecidableEq F] {y t : F} (h : y ^ 2 = t) : y ∈ sqRoots t := by
  unfold sqRoots
  have he : ∃ z : F, z ^ 2 = t := ⟨y, h⟩
  rw [dite_eq_left he]
  have hsq : y ^ 2 = he.choose ^ 2 := h.trans he.choose_spec.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp

#print axioms fullSites_inj
#print axioms fullSites_shape
#print axioms fullSites_sum_even
#print axioms eval_zero_full
#print axioms eval_one_sq_full
#print axioms eval_neg_sq_full

end ProximityGap.PolePaletteTree
