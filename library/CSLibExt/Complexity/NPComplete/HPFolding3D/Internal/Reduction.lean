/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Encode
import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Pack
import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Unpack
import Mathlib.Tactic

/-!
# The folding instance of a 3-PARTITION instance

A 3-PARTITION instance whose numbers respect the given bound has a solution exactly when its folding
instance has one.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

open HPFolding Finset

private theorem feasible_iff_packs {d : Data} (hv : Valid d) :
    HPFoldingFeasible 3 d.problem ↔ Packs d := by
  rw [feasible_iff_traces]
  exact ⟨fun ⟨_, h⟩ => unpack hv h, pack hv⟩

/- The empty string has a folding, without contacts. -/
theorem empty_feasible_iff (k : ℕ) : HPFoldingFeasible 3 ([], k) ↔ k = 0 := by
  have h (f : Fin ([] : List Bool).length → StatMech.Lattice.Site 3) : (contacts 3 [] f).card = 0 :=
    card_eq_zero.mpr (eq_empty_of_forall_notMem fun q => q.1.elim0)
  constructor
  · rintro ⟨f, -, hk⟩
    have := h f
    dsimp only at hk
    omega
  · rintro rfl
    exact ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, Nat.zero_le _⟩

private theorem length_filter (n t : ℕ) (g : ℕ → ℕ) :
    ((List.range n).filter fun j => g j == t).length = ((range n).filter (g · = t)).card := by
  rw [← List.countP_eq_length_filter, card_filter]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, sum_range_succ]
    simp

private theorem sum_getD (l : List ℕ) : ∑ i ∈ range l.length, l.getD i 0 = l.sum := by
  rw [sum_range, ← Fin.sum_univ_getElem]
  exact sum_congr rfl fun i _ => List.getD_eq_getElem _ _ i.2

/- A full bin has exactly three items. -/
private theorem packs_iff {l : List ℕ} {b : ℕ} (u : List Bool) (hb : b ≤ u.length)
    (hl : ∀ a ∈ l, a ≤ u.length) :
    Packs (data (u, (l, b))) ↔ ThreePartition.ThreePartitionFeasible (l, b) := by
  have hn : (data (u, (l, b))).items.length = l.length := by simp [data]
  have bin (g : ℕ → ℕ) (k : ℕ) :
      ∑ i ∈ (range l.length).filter (g · = k), (data (u, (l, b))).items.getD i 0 =
        (data (u, (l, b))).target ↔ ((List.range l.length).filter fun j => g j == k).length = 3 ∧
          (∑ i ∈ range l.length, if g i = k then l.getD i 0 else 0) = b := by
    rw [length_filter, ← sum_filter]
    have h₁ : ∑ i ∈ (range l.length).filter (g · = k), (data (u, (l, b))).items.getD i 0 =
        ∑ i ∈ (range l.length).filter (g · = k), l.getD i 0 +
          ((range l.length).filter (g · = k)).card * (4 * u.length + 1) := by
      rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.mp (mem_filter.mp hi).1
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by rwa [hn])]
      simp only [data, List.getElem_map]
      rw [min_eq_left (hl _ (List.getElem_mem hi))]
    have h₂ : ∑ i ∈ (range l.length).filter (g · = k), l.getD i 0 ≤
        ((range l.length).filter (g · = k)).card * u.length := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun i hi => ?_
      have hi := mem_range.mp (mem_filter.mp hi).1
      rw [List.getD_eq_getElem _ _ hi]
      exact hl _ (List.getElem_mem hi)
    have h₃ : (data (u, (l, b))).target = b + 3 * (4 * u.length + 1) := by
      simp only [data, min_eq_left hb]
    rw [h₁, h₃]
    generalize ∑ i ∈ (range l.length).filter (g · = k), l.getD i 0 = s at *
    generalize ((range l.length).filter (g · = k)).card = c at *
    constructor
    · intro h
      have hc : c = 3 := by
        rcases Nat.lt_or_ge c 4 with hc | hc
        · interval_cases c <;> omega
        · have := Nat.mul_le_mul_right (4 * u.length + 1) hc
          omega
      subst hc
      exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  constructor
  · rintro ⟨g, hg, hb⟩
    rw [hn] at hg hb
    have hget (j : ℕ) (hj : j < l.length) : ((List.range l.length).map g).getD j 0 = g j := by
      rw [List.getD_eq_getElem _ _ (by simpa using hj)]
      simp
    refine ⟨(List.range l.length).map g, by simp, fun j hj => ?_, fun k hk => ?_⟩
    · rw [hget j hj]
      exact hg j hj
    · obtain ⟨h₁, h₂⟩ := (bin g k).mp (hb k hk)
      constructor
      · rw [← h₁]
        congr 1
        refine List.filter_congr fun j hj => ?_
        rw [hget j (List.mem_range.mp hj)]
      · rw [← h₂]
        refine sum_congr rfl fun j hj => ?_
        rw [hget j (mem_range.mp hj)]
  · rintro ⟨g, -, hg, hb⟩
    exact ⟨fun j => g.getD j 0, by rwa [hn], fun k hk => by rw [hn]; exact (bin _ k).mpr (hb k hk)⟩

/- The reduction is correct. -/
theorem build_spec {l : List ℕ} {b : ℕ} (u : List Bool) (hb : b ≤ u.length)
    (hl : ∀ a ∈ l, a ≤ u.length) :
    ThreePartition.WellFormed (l, b) ∧ ThreePartition.ThreePartitionFeasible (l, b) ↔
      HPFoldingFeasible 3 (build (u, (l, b))) := by
  unfold build ThreePartition.WellFormed
  split_ifs with h₀ h₁ <;> dsimp only at *
  · rw [empty_feasible_iff, List.length_eq_zero_iff] at *
    subst h₀
    exact iff_of_true ⟨rfl, [], rfl, by simp, by simp⟩ rfl
  · have hv : Valid (data (u, (l, b))) := by
      refine ⟨by simp only [data]; omega, fun a ha => ?_, by simp only [data]; omega, ?_⟩
      · obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha
        omega
      · simp only [data]
        rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, min_eq_left hb,
          List.map_congr_left (f := (min · u.length)) (g := id) fun a ha => min_eq_left (hl a ha),
          List.map_id, h₁.2]
        have : l.length = 3 * (l.length / 3) := by omega
        conv_lhs => rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
        ring
    rw [feasible_iff_packs hv, packs_iff u hb hl]
    exact and_iff_right h₁.1
  · rw [empty_feasible_iff]
    refine iff_of_false (fun ⟨h₂, g, hg, hlt, hs⟩ => h₁ ⟨h₂, ?_⟩) one_ne_zero
    -- The bins of a solution contain all items.
    rw [← sum_getD, ← smul_eq_mul, ← card_range (l.length / 3), ← sum_const,
      ← sum_congr rfl fun k hk => (hs k (mem_range.mp hk)).2, sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr (hlt j (mem_range.mp hj)))]

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal
