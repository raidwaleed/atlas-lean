/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AdmissibleFactors

/-! # Projections for one factor and for distinct factors -/

open MathlibExt

variable {A G : Type*} [Group A] [Group G] [MulDistribMulAction A G]

/-- The one-factor decomposition works for any group, with any action by automorphisms. -/
example (a : A) (x : G) :
    let e := (MulEquiv.piUnique fun _ : Fin 1 => (⊤ : Subgroup G)).trans Subgroup.topEquiv
    (e.symm (a • x) 0).val = a • (e.symm x 0).val := by
  intro e
  have he (j : Fin 1) (y : (⊤ : Subgroup G)) : e (Pi.mulSingle j y) = y := by
    change ((Pi.mulSingle j y : Fin 1 → (⊤ : Subgroup G)) default).val = _
    rw [Subsingleton.elim default j, Pi.mulSingle_eq_same]
  have h : (⊤ : Subgroup G).IsAdmissible A := fun _ _ => by simp
  exact (normal_admissible_coordinate_projections 1 le_rfl (fun _ => ⊤) e he
    (fun _ => h) 0).2.2.1 a x

/-- Conjugating an element of a different factor cannot create an `i`-coordinate. -/
example {n : ℕ} (H : Fin n → Subgroup G) (e : (∀ j, H j) ≃* G)
    (he : ∀ j (x : H j), e (Pi.mulSingle j x) = x) (hH : ∀ j, (H j).IsAdmissible A)
    (i j : Fin n) (hij : i ≠ j) (x : H j) (g : G) :
    (e.symm (g * x.val * g⁻¹) i).val = 1 := by
  have h := (normal_admissible_coordinate_projections n (Nat.zero_lt_of_lt i.isLt)
    H e he hH i).2.2.2 g x
  have hx : e.symm x.val = Pi.mulSingle j x := by rw [← he j x, e.symm_apply_apply]
  refine h.trans ?_
  simp [hx, Pi.mulSingle_eq_of_ne hij]

/-! # Fitting's lemma for groups with operators -/

section Fitting

variable [Finite G] [Nontrivial G]
  (hind : ∀ B C : Subgroup G, B.IsAdmissible A → C.IsAdmissible A → B.IsComplement' C →
    (∀ x ∈ B, ∀ y ∈ C, Commute x y) → B = ⊥ ∨ C = ⊥)

include hind

/-- The trivial endomorphism is nilpotent at exponent one, so it cannot be bijective. -/
example : ¬ Function.Bijective (1 : G →* G) := by
  have h := fitting_admissible_indecomposable (1 : G →* G) hind
    (fun _ _ => by simp) (fun _ _ => by simp)
  exact fun hb => h.2 ⟨hb, 1, one_pos, fun _ => rfl⟩

/-- In the non-nilpotent case, the inverse automorphism also commutes with the operators. -/
example (f : G →* G) (ha : ∀ (a : A) x, f (a • x) = a • f x)
    (hc : ∀ g x, f (g * x * g⁻¹) = g * f x * g⁻¹)
    (hn : ¬ ∃ n : ℕ, 0 < n ∧ ∀ x, f^[n] x = 1) :
    ∃ e : G ≃* G, (∀ x, e x = f x) ∧ ∀ (a : A) x, e.symm (a • x) = a • e.symm x := by
  have hb := (fitting_admissible_indecomposable f hind ha hc).1.resolve_right hn
  let e := MulEquiv.ofBijective f hb
  refine ⟨e, fun _ => rfl, fun a x => e.injective ?_⟩
  rw [e.apply_symm_apply, show e (a • e.symm x) = a • e (e.symm x) from ha _ _, e.apply_symm_apply]

end Fitting
