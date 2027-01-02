/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Score
public import CSLibExt.Complexity.NPComplete.HPFoldingDefs
public import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Cube
import Mathlib.Tactic

/-!
# Foldings whose hydrophobic residues fill a cube

The contacts of a folding and the pairs of hydrophobic residues that are consecutive in the string
together are the adjacent pairs of hydrophobic sites. If there are `m ^ 3` hydrophobic residues,
there are `3 * m ^ 3 - 3 * m ^ 2` or more such pairs exactly when these residues fill a cube.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

open HPFolding StatMech.Lattice Finset
open HPFolding.Strips (bonds)

/- The sites of the hydrophobic residues. -/
private def hsites (w : List Bool) (f : Fin w.length → Site 3) : Finset (Site 3) :=
  (univ.filter fun i => w.get i = true).image f

private theorem sum_steps (u v w : ℤ) : (if u.natAbs + v.natAbs + w.natAbs = 1 then 1 else 0 : ℕ) =
    ((if u = 1 ∧ v = 0 ∧ w = 0 then 1 else 0) + if u = -1 ∧ v = 0 ∧ w = 0 then 1 else 0) +
    ((if u = 0 ∧ v = 1 ∧ w = 0 then 1 else 0) + if u = 0 ∧ v = -1 ∧ w = 0 then 1 else 0) +
    ((if u = 0 ∧ v = 0 ∧ w = 1 then 1 else 0) + if u = 0 ∧ v = 0 ∧ w = -1 then 1 else 0) := by
  by_cases h : u.natAbs + v.natAbs + w.natAbs = 1
  · have : (u.natAbs = 1 ∧ v = 0 ∧ w = 0) ∨ (u = 0 ∧ v.natAbs = 1 ∧ w = 0) ∨
        (u = 0 ∧ v = 0 ∧ w.natAbs = 1) := by omega
    rcases this with ⟨e, rfl, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, rfl, e⟩ <;>
      rcases Int.natAbs_eq_iff.mp e with rfl | rfl <;> decide
  · have no (p : Prop) [Decidable p] (hp : p → u.natAbs + v.natAbs + w.natAbs = 1) :
        (if p then 1 else 0 : ℕ) = 0 := ite_eq_right fun k => h (hp k)
    rw [ite_eq_right h, no, no, no, no, no, no] <;> rintro ⟨rfl, rfl, rfl⟩ <;> rfl

private theorem adj_eq_sum (x y : Site 3) [Decidable ((hypercubicLattice 3).Adj x y)] :
    (if (hypercubicLattice 3).Adj x y then 1 else 0 : ℕ) =
      ∑ a, ((if y = next a x then 1 else 0) + if x = next a y then 1 else 0) := by
  have h (x y : Site 3) : (y = next 0 x ↔ y 0 = x 0 + 1 ∧ y 1 = x 1 ∧ y 2 = x 2) ∧
      (y = next 1 x ↔ y 0 = x 0 ∧ y 1 = x 1 + 1 ∧ y 2 = x 2) ∧
      (y = next 2 x ↔ y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 + 1) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [funext_iff, Fin.forall_fin_succ, next]
  have e := sum_steps (y 0 - x 0) (y 1 - x 1) (y 2 - x 2)
  simp only [(hypercubicLattice 3).adj_comm x y, hypercubicLattice_adj, Fin.sum_univ_three] at e ⊢
  simp only [e, (h x y).1, (h x y).2.1, (h x y).2.2, (h y x).1, (h y x).2.1, (h y x).2.2]
  congr! 4 <;> omega

/- The contacts and the bonds, i.e., the pairs of consecutive hydrophobic residues, together are the
adjacent pairs of hydrophobic sites. -/
private theorem contacts_add_bonds {w : List Bool} {f : Fin w.length → Site 3}
    (hf : IsFolding 3 w f) :
    (contacts 3 w f).card + bonds w = ∑ a, (pairs (hsites w f) a).card := by
  classical
  let H (i : Fin w.length) : Prop := w.get i = true
  have hpairs (a : Fin 3) : (pairs (hsites w f) a).card =
      ∑ q : Fin w.length × Fin w.length,
        if H q.1 ∧ H q.2 ∧ f q.2 = next a (f q.1) then 1 else 0 := by
    rw [← card_filter]
    refine (card_bij (fun q _ => f q.1) ?_ ?_ ?_).symm
    · intro q hq
      obtain ⟨h₁, h₂, h⟩ := (mem_filter.mp hq).2
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h₁⟩),
        h ▸ mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h₂⟩)⟩
    · intro q hq r hr h
      have h₁ := (mem_filter.mp hq).2.2.2
      have h₂ := (mem_filter.mp hr).2.2.2
      exact Prod.ext (hf.1 h) (hf.1 (h₁.trans ((congrArg _ h).trans h₂.symm)))
    · intro x hx
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h₁
      obtain ⟨j, hj, h⟩ := mem_image.mp h₂
      exact ⟨(i, j), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2, (mem_filter.mp hj).2, h⟩,
        rfl⟩
  have hbonds : bonds w = ∑ q : Fin w.length × Fin w.length,
      if q.1.1 + 1 = q.2.1 ∧ H q.1 ∧ H q.2 then 1 else 0 := by
    rw [Fintype.sum_prod_type, bonds, card_filter, sum_range]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.1 + 1 < w.length
    · rw [sum_eq_single ⟨i.1 + 1, hi⟩ (fun j _ hj => ite_eq_right fun h => hj (Fin.ext h.1.symm))
        (by simp)]
      simp [H, hi, List.getD]
    · rw [sum_eq_zero fun j _ => ite_eq_right fun h => by
        have := j.2; have := h.1; dsimp only at *; omega]
      simp [List.getD, List.getElem?_eq_none (not_lt.mp hi)]
  have hall : (contacts 3 w f).card + bonds w = ∑ q : Fin w.length × Fin w.length,
      if q.1 < q.2 ∧ H q.1 ∧ H q.2 then
        (if (hypercubicLattice 3).Adj (f q.1) (f q.2) then 1 else 0) else 0 := by
    rw [hbonds, contacts, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    have key : q.1.1 + 1 = q.2.1 → (hypercubicLattice 3).Adj (f q.1) (f q.2) :=
      fun h => hf.2 _ _ h.symm
    by_cases h : H q.1 ∧ H q.2
    · have h₁ : w.get q.1 = true := h.1
      have h₂ : w.get q.2 = true := h.2
      simp only [h₁, h₂, h, Fin.lt_def, and_true, true_and]
      rcases lt_trichotomy (q.1.1 + 1) q.2.1 with h | h | h
      · simp [h, h.ne, (Nat.lt_succ_self _).trans h]
      · rw [ite_eq_left (key h)]
        simp [h, show q.1.1 < q.2.1 by omega]
      · simp [not_lt.mpr h.le, h.ne', show ¬q.1.1 < q.2.1 by omega]
    · have h' : ¬(w.get q.1 = true ∧ w.get q.2 = true) := h
      rw [ite_eq_right fun k => h' ⟨k.2.1, k.2.2.1⟩, ite_eq_right fun k => h k.2,
        ite_eq_right fun k => h k.2]
  let L (i j : Fin w.length) : ℕ := if i < j ∧ H i ∧ H j then 1 else 0
  let Q (i j : Fin w.length) : ℕ := ∑ a, if f j = next a (f i) then 1 else 0
  have h₁ : (contacts 3 w f).card + bonds w =
      ∑ q : Fin w.length × Fin w.length, (L q.1 q.2 * Q q.1 q.2 + L q.1 q.2 * Q q.2 q.1) := by
    rw [hall]
    refine sum_congr rfl fun q _ => ?_
    rw [adj_eq_sum, sum_add_distrib, ← mul_add]
    simp only [L, ite_mul, one_mul, zero_mul]
    rfl
  have h₂ : ∑ a, (pairs (hsites w f) a).card =
      ∑ q : Fin w.length × Fin w.length, (L q.1 q.2 * Q q.1 q.2 + L q.2 q.1 * Q q.1 q.2) := by
    simp only [hpairs]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    by_cases h : H q.1 ∧ H q.2
    · rcases lt_trichotomy q.1 q.2 with hlt | heq | hlt
      · simp [L, Q, h, hlt, hlt.not_gt]
      · have hn (a : Fin 3) (x : Site 3) : x ≠ next a x := fun h => by
          have := congrFun h a
          simp [next] at this
        simp [L, heq, hn]
      · simp [L, Q, h, hlt, hlt.not_gt]
    · have h' : ¬(H q.2 ∧ H q.1) := fun k => h k.symm
      have hz (a : Fin 3) : ¬(H q.1 ∧ H q.2 ∧ f q.2 = next a (f q.1)) := fun k => h ⟨k.1, k.2.1⟩
      simp [L, h, h', hz]
  rw [h₁, h₂, sum_add_distrib, sum_add_distrib]
  exact congrArg _ (Equiv.sum_comp (Equiv.prodComm _ _) fun q : Fin w.length × Fin w.length =>
    L q.2 q.1 * Q q.1 q.2)

/- For a string with `m ^ 3` hydrophobic residues, let `k` be `3 * m ^ 3 - 3 * m ^ 2` minus the
number of its bonds. A folding has at least `k` contacts exactly when these residues fill a cube. -/
theorem le_contacts_iff {w : List Bool} {f : Fin w.length → Site 3} (hf : IsFolding 3 w f) {m k : ℕ}
    (hm : (univ.filter fun i => w.get i = true).card = m ^ 3)
    (hk : k + bonds w + 3 * m ^ 2 = 3 * m ^ 3) :
    k ≤ (contacts 3 w f).card ↔ ∃ o, ∀ i, w.get i = true ↔ InCube o m (f i) := by
  have hc := contacts_add_bonds hf
  have hcard : (hsites w f).card = m ^ 3 := by rw [hsites, card_image_of_injective _ hf.1, hm]
  have hmem (i) : f i ∈ hsites w f ↔ w.get i = true := by
    simp only [hsites, mem_image, hf.1.eq_iff, mem_filter, mem_univ, true_and, exists_eq_right]
  constructor
  · intro h
    obtain ⟨o, ho⟩ := cube_of_pairs hcard (by omega)
    exact ⟨o, fun i => (hmem i).symm.trans (ho _)⟩
  · rintro ⟨o, ho⟩
    -- The hydrophobic sites are all sites of the cube, and all but `m ^ 2` of them have a next one.
    let e (v : Fin 3 → ℕ) : Site 3 := fun i => o i + v i
    have he : Function.Injective e := fun v w h => funext fun i => by
      have := congrFun h i
      simp only [e] at this
      omega
    have hbox (g : Fin 3 → ℕ) :
        ((Fintype.piFinset fun i => range (g i)).image e).card = ∏ i, g i := by
      rw [card_image_of_injective _ he, Fintype.card_piFinset]
      simp
    have hin (x : Site 3) : InCube o m x → x ∈ hsites w f := by
      intro hx
      have hsub : hsites w f ⊆ (Fintype.piFinset fun _ => range m).image e := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
        have := (ho i).mp (mem_filter.mp hi).2
        refine mem_image.mpr
          ⟨fun j => (f i j - o j).toNat, Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
        · have := this j
          exact mem_range.mpr (by omega)
        · funext j
          have := this j
          simp only [e]
          omega
      rw [eq_of_subset_of_card_le hsub (by rw [hbox, hcard]; simp)]
      refine mem_image.mpr ⟨fun j => (x j - o j).toNat, Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
      · have := hx j
        exact mem_range.mpr (by omega)
      · funext j
        have := hx j
        simp only [e]
        omega
    have hp (a : Fin 3) : (m - 1) * m ^ 2 ≤ (pairs (hsites w f) a).card := by
      have h := hbox (Function.update (fun _ => m) a (m - 1))
      rw [prod_update_of_mem (mem_univ a), prod_const, card_sdiff_of_subset (by simp)] at h
      simp only [card_univ, Fintype.card_fin, card_singleton] at h
      rw [← h]
      refine card_le_card fun x hx => ?_
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      have hv := fun j => mem_range.mp (Fintype.mem_piFinset.mp hv j)
      have hva := hv a
      rw [Function.update_self] at hva
      have hvj (j) (hj : j ≠ a) := by have := hv j; rwa [Function.update_of_ne hj] at this
      refine mem_filter.mpr ⟨hin _ fun j => ?_, hin _ fun j => ?_⟩
      · by_cases hj : j = a
        · subst hj; simp only [e]; omega
        · have := hvj j hj; simp only [e]; omega
      · by_cases hj : j = a
        · subst hj; simp only [e, next, Function.update_self]; omega
        · have := hvj j hj; simp only [e, next, Function.update_of_ne hj]; omega
    have hs := sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin 3))) => hp a
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← hc] at hs
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · omega
    · have : (m - 1) * m ^ 2 + m ^ 2 = m ^ 3 := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]; ring
      omega

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal
