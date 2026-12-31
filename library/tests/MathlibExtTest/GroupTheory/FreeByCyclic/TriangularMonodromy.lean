/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeByCyclic.TriangularMonodromy

/-!
# Tests for conjugacy separability from a triangular cover

The automorphism `a ↦ b⁻¹`, `b ↦ c a⁻¹`, `c ↦ c` is triangular after squaring:
`a ↦ a c⁻¹`, `b ↦ c b`, `c ↦ c`. Thus both signs and both sides occur.
-/

namespace MathlibExtTest.GroupTheory.FreeByCyclic

open MathlibExt.GroupTheory.KourovkaNotebookShared

private def forward : Option Bool → FreeGroup (Option Bool)
  | none => FreeGroup.of none
  | some false => (FreeGroup.of (some true))⁻¹
  | some true => FreeGroup.of none * (FreeGroup.of (some false))⁻¹

private def backward : Option Bool → FreeGroup (Option Bool)
  | none => FreeGroup.of none
  | some false => (FreeGroup.of (some true))⁻¹ * FreeGroup.of none
  | some true => (FreeGroup.of (some false))⁻¹

private noncomputable def swapShear : MulAut (FreeGroup (Option Bool)) :=
  let f := FreeGroup.lift forward
  let g := FreeGroup.lift backward
  have h : g.comp f = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro (_ | (_ | _)) <;> simp [f, g, forward, backward]
  have h' : f.comp g = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro (_ | (_ | _)) <;> simp [f, g, forward, backward]
  MulEquiv.ofBijective f ⟨Function.LeftInverse.injective (g := g) (DFunLike.congr_fun h),
    Function.RightInverse.surjective (g := g) (DFunLike.congr_fun h')⟩

example : IsConjugacySeparable
    (FreeGroup (Option Bool) ⋊[zpowersHom _ swapShear] Multiplicative ℤ) := by
  let r : Option Bool → ℕ := fun i => if i.isSome then 1 else 0
  refine FreeGroup.isConjugacySeparable_semidirectProduct_of_triangular swapShear
    (d := 2) (by decide) r (swapShear ^ 2) ?_ (MonoidHom.id _) Function.injective_id (fun _ => rfl)
  intro s H
  change ∃ u ∈ H, ∃ v ∈ H, FreeGroup.lift forward (FreeGroup.lift forward (FreeGroup.of s)) = _
  cases s with
  | none => exact ⟨1, H.one_mem, 1, H.one_mem, by simp [forward]⟩
  | some b =>
    have hc : FreeGroup.of none ∈ H := Subgroup.subset_closure ⟨none, Nat.zero_lt_one, rfl⟩
    cases b
    · exact ⟨1, H.one_mem, _, H.inv_mem hc, by simp [forward]⟩
    · exact ⟨_, hc, 1, H.one_mem, by simp [forward]⟩

-- Neither free basis needs to be nonempty.
example : IsConjugacySeparable
    (FreeGroup Empty ⋊[zpowersHom _ (1 : MulAut (FreeGroup Empty))] Multiplicative ℤ) := by
  exact FreeGroup.isConjugacySeparable_semidirectProduct_of_triangular 1 Nat.one_pos
    (fun _ : Empty => 0) 1 (fun s => nomatch s) (MonoidHom.id _) Function.injective_id (by simp)

end MathlibExtTest.GroupTheory.FreeByCyclic
