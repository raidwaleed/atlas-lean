/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplification.Compile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Decoding the cloud labels

Count losses on the two directed endpoints of each original constraint separately. Each
incorrectly decoded copy is charged to equality disagreements within its own cloud. The
remaining missed constraints inject into failed matching ports.
-/

@[expose] public section
noncomputable section

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal.Cloud

open Finset MathlibExt.Combinatorics

variable {S : Seed} {I : CSPInstance}

abbrev Dart (S : Seed) (I : CSPInstance) := Site S I × Fin (arity S)
abbrev State (S : Seed) (I : CSPInstance) := Site S I → Fin I.2.1

open Classical in
def bad (b : State S I) := univ.filter fun p : Dart S I =>
  ¬testRel p (b p.1) (b ((graph S I).rot p).1)

private theorem hit {b : State S I} {p : Dart S I} (h : p ∉ bad b) :
    testRel p (b p.1) (b ((graph S I).rot p).1) := by
  simpa [bad] using h

private theorem at_local {b : State S I} {x : Site S I} {i : Port S}
    (hq : I.2.1 ≤ 3) (h : (x, tag S (.inr (.inl i))) ∉ bad b) :
    b x = b (localTurn x i).1 := by
  have := hit h
  simpa [testRel, graph, RotationMap.relabel, wires, overlay, localWires, emit,
    diag_iff hq] using this

private theorem at_match {b : State S I} {x : Site S I}
    (h : (x, tag S (.inr (.inr false))) ∉ bad b) :
    ((b x).val, (b (mate x)).val) ∈ rel S I x := by
  simpa [testRel, graph, RotationMap.relabel, wires, overlay, localWires, emit] using hit h

private theorem row_get (I : CSPInstance) (j : Fin I.2.2.length) :
    row I j = I.2.2.get j := List.getD_eq_getElem _ _ j.isLt

theorem row_mem (I : CSPInstance) (j : Fin I.2.2.length) : row I j ∈ I.2.2 := by
  rw [row_get]; exact List.get_mem _ _

private theorem bad_size (b : State S I) (hq : I.2.1 ≤ 3) :
    (((prep S I).2.2.filter (fun r => @decide _ (Classical.propDecidable
      (cspConstraintSat (prep S I) b r)))).length + (bad b).card) = (prep S I).2.2.length := by
  classical
  have h := as_lists S I hq
  have he (p : Dart S I) : cspConstraintSat (prep S I) b (Regular.portRow (tests S I) p) ↔
      testRel p (b p.1) (b ((graph S I).rot p).1) := by
    obtain ⟨hu, hv, hrel⟩ := h.2 p
    change (Regular.portRow (tests S I) p).2.1 = ((graph S I).rot p).1.val at hv
    change cspConstraintSat (prep S I) b (Regular.portRow (tests S I) p) ↔
      (system S I hq).constraint p (b p.1) (b ((graph S I).rot p).1)
    rw [← hrel]
    simp [cspConstraintSat, hu, hv, prep]
  change ((tests S I).filter _).length + _ = (tests S I).length
  rw [Regular.count_enum h.1, test_count]
  simp only [decide_eq_true_eq, he, bad]
  rw [Finset.card_filter_add_card_filter_not, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

private theorem positive_tests (S : Seed) (I : CSPInstance) : 0 < (prep S I).2.2.length := by
  change 0 < (tests S I).length
  rw [test_count, arity_eq]
  exact Nat.mul_pos (global_length S I).2.2 (by omega)

theorem prep_gap (b : State S I) (hq : I.2.1 ≤ 3) (δ : ℚ) :
    cspVal (prep S I) b ≤ 1 - δ ↔ δ * (prep S I).2.2.length ≤ (bad b).card := by
  have h := bad_size b hq
  have hp := positive_tests S I
  unfold cspVal
  rw [ite_eq_right (List.length_pos_iff.mp hp), div_le_iff₀ (by positivity)]
  have hh := congrArg (Nat.cast : ℕ → ℚ) h
  rw [Nat.cast_add] at hh
  constructor <;> intro hh' <;> linarith

private theorem embed_eq {v : ℕ} {hv : v ∈ active I} {x y : Copy S I v}
    (h : embed hv x = embed hv y) : x = y := by
  have he := congrArg (fun i : Site S I => address S I i) h
  simp only [address_embed, Prod.mk.injEq, true_and] at he
  exact Fin.ext he

private theorem local_count (b : State S I) (hq : I.2.1 ≤ 3) {v : ℕ} (hv : v ∈ active I) :
    ∃ s, (univ.filter fun i : Copy S I v => b (embed hv i) ≠ s).card ≤
      10 * ((bad b).filter fun p => (address S I p.1).1 = v).card := by
  let := (show NeZero (localNet S I v).length from ⟨(local_length S I v).2.2.ne'⟩)
  let := (show Nonempty (Fin I.2.1) from ⟨b (embed hv 0)⟩)
  have hNet : (localGraph S I v).IsNDLambdaGraph (2 / 5) := (net_spec S _).1
  obtain ⟨s, hs⟩ := cloud_round _ hNet S.degree_pos (fun i => b (embed hv i))
  refine ⟨s, hs.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply Finset.card_le_card_of_injOn (fun p => (embed hv p.1, tag S (.inr (.inl p.2))))
  · intro p hp
    refine mem_filter.mpr ⟨?_, by simp [address_embed]⟩
    by_contra h
    have he := at_local hq (b := b) (i := p.2) (x := embed hv p.1) h
    rw [localTurn_embed] at he
    exact (mem_filter.mp hp).2 he
  · intro p _ q _ he
    apply Prod.ext (embed_eq (hv := hv) (congrArg Prod.fst he))
    exact Sum.inl.inj (Sum.inr.inj ((tag S).injective (congrArg Prod.snd he)))

private def occ (j : Fin I.2.2.length) (b : Bool) : Occ := (j.val, b)

private theorem occ_side (j : Fin I.2.2.length) (b : Bool) : occ (I := I) j b ∈ sides I :=
  side_iff.mpr j.isLt

private def site (S : Seed) (I : CSPInstance) (j : Fin I.2.2.length) (b : Bool) :=
  position S (occ_side (I := I) j b)

private theorem site_inj (S : Seed) (I : CSPInstance) (b : Bool) :
    Function.Injective (fun j => site S I j b) := by
  intro j k h
  exact Fin.ext (congrArg Prod.fst (position_inj (S := S) (occ_side (I := I) j b)
    (occ_side (I := I) k b) h))

private theorem charge_side (b : State S I) (s : ℕ → Fin I.2.1)
    (hs : ∀ v, ∀ hv : v ∈ active I, (univ.filter fun i : Copy S I v => b (embed hv i) ≠ s v).card ≤
      10 * ((bad b).filter fun p => (address S I p.1).1 = v).card) (c : Bool) :
    (univ.filter fun j => b (site S I j c) ≠ s (owner I (j.val, c))).card ≤ 10 * (bad b).card := by
  let B := univ.filter fun j => b (site S I j c) ≠ s (owner I (j.val, c))
  let f (j : Fin I.2.2.length) := owner I (j.val, c)
  have key (v : ℕ) (hv : v ∈ active I) : (B.filter fun j => f j = v).card ≤
      10 * ((bad b).filter fun p => (address S I p.1).1 = v).card := by
    apply le_trans _ (hs v hv)
    let := (show NeZero (localNet S I v).length from ⟨(local_length S I v).2.2.ne'⟩)
    let g (j : Fin I.2.2.length) : Copy S I v := if h : f j = v then
      Fin.cast (congrArg (fun u => (localNet S I u).length) h) (rank S (occ_side (I := I) j c))
      else 0
    have hpos (j : Fin I.2.2.length) (hj : f j = v) : embed hv (g j) = site S I j c := by
      subst v
      simp only [g, dite_true]
      rfl
    apply Finset.card_le_card_of_injOn g
    · intro j hj
      obtain ⟨hb, hf⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hpos j hf, ← hf]
      exact (mem_filter.mp hb).2
    · intro j hj k hk he
      apply site_inj S I c
      change site S I j c = site S I k c
      rw [← hpos j (mem_filter.mp hj).2, ← hpos k (mem_filter.mp hk).2, he]
  have hmap : ∀ j ∈ B, f j ∈ (active I).toFinset := fun j _ =>
    List.mem_toFinset.mpr (owner_mem (occ_side (I := I) j c))
  have he := Finset.sum_card_fiberwise_eq_card_filter B (active I).toFinset f
  rw [Finset.filter_true_of_mem hmap] at he
  change B.card ≤ _
  rw [← he]
  refine le_trans (Finset.sum_le_sum (fun v hv => key v (List.mem_toFinset.mp hv))) ?_
  rw [← Finset.mul_sum, Finset.sum_card_fiberwise_eq_card_filter (bad b) (active I).toFinset
    (fun p => (address S I p.1).1)]
  exact Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)

open Classical in
private def losses (a : Fin I.1 → Fin I.2.1) := univ.filter fun j : Fin I.2.2.length =>
  ¬cspConstraintSat I a (row I j)

private theorem loss_bound (a : Fin I.1 → Fin I.2.1) (hm : 0 < I.2.2.length) {δ : ℚ}
    (h : cspVal I a ≤ 1 - δ) : δ * I.2.2.length ≤ ((losses (I := I) a).card : ℚ) := by
  classical
  have he : I.2.2 = (List.finRange I.2.2.length).map (fun j : Fin I.2.2.length => row I j) := by
    have hx := List.ofFn_get I.2.2
    rw [List.ofFn_eq_map] at hx
    simpa only [row_get] using hx.symm
  let p (r : Edge) := decide (cspConstraintSat I a r)
  have hcount : (I.2.2.filter p).length =
      (univ.filter fun j : Fin I.2.2.length => cspConstraintSat I a (row I j)).card := by
    conv_lhs => rw [he, List.filter_map, List.length_map,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1
    ext j
    simp [p]
  have hc : (I.2.2.filter p).length + (losses (I := I) a).card = I.2.2.length := by
    rw [hcount, losses, Finset.card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have heq := congrArg (Nat.cast : ℕ → ℚ) hc
  rw [Nat.cast_add] at heq
  rw [cspVal, ite_eq_right (List.length_pos_iff.mp hm), div_le_iff₀ (by positivity)] at h
  change ((I.2.2.filter p).length : ℚ) ≤ _ at h
  linarith

private theorem round_count (b : State S I) (hq : I.2.1 ≤ 3) (hp : 0 < I.2.1)
    (hv : ∀ r ∈ I.2.2, r.1 < I.1 ∧ r.2.1 < I.1) :
    ∃ a : Fin I.1 → Fin I.2.1, (losses (I := I) a).card ≤ 21 * (bad b).card := by
  classical
  have hx (v : ℕ) : ∃ s : Fin I.2.1, ∀ h : v ∈ active I,
      (univ.filter fun i : Copy S I v => b (embed h i) ≠ s).card ≤
      10 * ((bad b).filter fun p => (address S I p.1).1 = v).card := by
    by_cases h : v ∈ active I
    · obtain ⟨s, hs⟩ := local_count b hq h
      exact ⟨s, fun _ => hs⟩
    exact ⟨⟨0, hp⟩, fun hh => (h hh).elim⟩
  choose s hs using hx
  let a (v : Fin I.1) := s v.val
  let wrong (c : Bool) := univ.filter fun j => b (site S I j c) ≠ s (owner I (j.val, c))
  let miss := univ.filter fun j => (site S I j false, tag S (.inr (.inr false))) ∈ bad b
  have hmiss : miss.card ≤ (bad b).card := by
    apply Finset.card_le_card_of_injOn (fun j => (site S I j false, tag S (.inr (.inr false))))
    · exact fun _ hj => (mem_filter.mp hj).2
    · exact fun _ _ _ _ he => site_inj S I false (congrArg Prod.fst he)
  have hsub : losses (I := I) a ⊆ miss ∪ wrong false ∪ wrong true := by
    intro j hj
    by_contra hn
    simp only [miss, wrong, mem_union, mem_filter, mem_univ, true_and, not_or,
      not_not] at hn
    obtain ⟨⟨ht, hu⟩, hw⟩ := hn
    have hx := at_match ht
    have h1 : mate (site S I j false) = site S I j true :=
      mate_position S (occ_side (I := I) j false)
    have h2 : rel S I (site S I j false) = (row I j).2.2 := by
      rw [site, rel, read_position, ite_eq_left (used_position S _)]
      rfl
    rw [h1, h2, hu, hw] at hx
    obtain ⟨hu', hw'⟩ := hv _ (row_mem I j)
    exact (mem_filter.mp hj).2 ⟨hu', hw', hx⟩
  refine ⟨a, (card_le_card hsub).trans ?_⟩
  have h1 : (wrong false).card ≤ 10 * (bad b).card := charge_side b s hs false
  have h2 : (wrong true).card ≤ 10 * (bad b).card := charge_side b s hs true
  have h3 := Finset.card_union_le miss (wrong false)
  have h4 := Finset.card_union_le (miss ∪ wrong false) (wrong true)
  omega

def loss (S : Seed) := 21 * (overhead S * arity S)

theorem loss_pos (S : Seed) : 0 < loss S := by
  have hb := S.base_ge
  unfold loss overhead
  rw [arity_eq]
  positivity

-- Rounding one cloud at a time retains at least the input gap divided by `loss S`.
theorem sound (S : Seed) (I : CSPInstance) (hq : I.2.1 ≤ 3) (hp : 0 < I.2.1)
    (hv : ∀ r ∈ I.2.2, r.1 < I.1 ∧ r.2.1 < I.1) (hm : 0 < I.2.2.length)
    {δ : ℚ} (hδ : 0 < δ) (h : ∀ a, cspVal I a ≤ 1 - δ) :
    ∀ b, cspVal (prep S I) b ≤ 1 - δ / loss S := by
  intro b
  change State S I at b
  obtain ⟨a, ha⟩ := round_count b hq hp hv
  have hu := loss_bound (I := I) a hm (h a)
  have hlo : δ * I.2.2.length ≤ 21 * ((bad b).card : ℚ) := hu.trans (by exact_mod_cast ha)
  have hc : ((prep S I).2.2.length : ℚ) ≤ (overhead S * (arity S : ℚ)) * I.2.2.length := by
    change ((tests S I).length : ℚ) ≤ _
    rw [test_count]
    exact_mod_cast (Nat.mul_le_mul_right (arity S) (network_bound S hm)).trans_eq
      (by rw [Nat.mul_right_comm])
  apply (prep_gap b hq _).mpr
  have hh : 0 < (loss S : ℚ) := by exact_mod_cast loss_pos S
  rw [div_mul_eq_mul_div, div_le_iff₀ hh]
  calc
    _ ≤ δ * (overhead S * (arity S : ℚ) * I.2.2.length) := mul_le_mul_of_nonneg_left hc hδ.le
    _ = overhead S * (arity S : ℚ) * (δ * I.2.2.length) := by ring
    _ ≤ overhead S * (arity S : ℚ) * (21 * (bad b).card) :=
      mul_le_mul_of_nonneg_left hlo (by positivity)
    _ = _ := by unfold loss; push_cast; ring

end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal.Cloud
