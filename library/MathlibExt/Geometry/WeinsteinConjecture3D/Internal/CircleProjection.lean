/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleIsolation
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic

/-!
# A negative projection for a transverse Hessian

Adding a positive square of the equation of the slice leaves its values on the slice unchanged.
One of two different weights makes the new form nonsingular. A maximal negative subspace then
has a positive orthogonal complement.
-/

@[expose] public section

open Module Set

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem negative_projection (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ v w, B v w = B w v)
    (hk : ∀ v, B v = 0 → v = 0) :
    ∃ (N : Submodule ℝ E) (p : E →L[ℝ] N), (∀ v : N, p v = v) ∧
      (∀ v ∈ N, v ≠ 0 → B v v < 0) ∧
      ∀ v, p v = 0 → v ≠ 0 → 0 < B v v := by
  let S := {N : Submodule ℝ E | ∀ v ∈ N, v ≠ 0 → B v v < 0}
  have hne : S.Nonempty := ⟨⊥, fun v hv hn => (hn (by simpa using hv)).elim⟩
  have hfin : ((fun N : Submodule ℝ E => finrank ℝ N) '' S).Finite :=
    (Set.finite_Iic (finrank ℝ E)).subset (by rintro _ ⟨N, _, rfl⟩; exact N.finrank_le)
  obtain ⟨N, hN, hmax'⟩ := hfin.exists_maximalFor' (fun N : Submodule ℝ E => finrank ℝ N) S hne
  have hmax (M : Submodule ℝ E) (hM : M ∈ S) : finrank ℝ M ≤ finrank ℝ N := le_of_not_gt
    fun h => h.not_ge (hmax' hM h.le)
  let F : LinearMap.BilinForm ℝ E := B.toLinearMap₁₂
  let M := F.orthogonal N
  have horth (x) (hx : x ∈ M) (y) (hy : y ∈ N) : B y x = 0 := hx y hy
  have hr : F.IsRefl := fun x y h => (hs y x).trans h
  have hcompl : IsCompl N M := by
    apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hr).mpr
    exact Submodule.disjoint_def.mpr fun x hx hy => by
      by_contra hn
      exact (hN x hx hn).ne (horth x hy x hx)
  have hnn (x) (hx : x ∈ M) : 0 ≤ B x x := by
    by_contra! hneg
    have hn : x ∉ N := fun h => hneg.ne (horth _ hx _ h)
    let T := N ⊔ Submodule.span ℝ {x}
    have hgt : N < T := lt_of_le_not_ge le_sup_left fun h => hn
      (h (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))))
    apply (Submodule.finrank_lt_finrank_of_lt hgt).not_ge
    apply hmax T
    intro v hv hv0
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have he : B (y + r • x) (y + r • x) = B y y + r ^ 2 * B x x := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs x y,
        horth x hx y hy]
      ring
    rw [he]
    rcases eq_or_ne y 0 with rfl | hy0
    · have hr : r ≠ 0 := fun h => hv0 (by simp [h])
      simpa using mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hr) hneg
    · exact add_neg_of_neg_of_nonpos (hN _ hy hy0)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le)
  refine ⟨N, (N.projectionOnto M hcompl).toContinuousLinearMap,
    N.projectionOnto_apply_left hcompl, hN, ?_⟩
  intro x hx hn
  have hxm : x ∈ M := (N.projectionOnto_apply_eq_zero_iff hcompl).mp hx
  refine (hnn _ hxm).lt_of_ne ?_
  intro h0
  apply hn
  apply hk
  ext w
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
    (show w ∈ N ⊔ M by rw [hcompl.sup_eq_top]; trivial)
  have hz : B x v = 0 := by
    by_contra h
    let t := -(B v v + 1) / (2 * B x v)
    have ht : t * (2 * B x v) = -(B v v + 1) := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero h)
    have ha := hnn _ (M.add_mem hv (M.smul_mem t hxm))
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h0.symm, hs v x] at ha
    linarith
  rw [map_add, hz, hs x u, horth x hxm u hu, add_zero]
  rfl

/- Let the kernel of a symmetric form `B` meet the kernel of the functional `L` only in zero. Then
for some `a > 0` there are a subspace `N`, on which `B v v + a (L v)²` is negative definite, and a
projection onto `N`, on whose kernel it is positive definite. -/
theorem transverse_projection (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ v w, B v w = B w v)
    (L : E →L[ℝ] ℝ) (hk : ∀ v, B v = 0 → L v = 0 → v = 0) :
    ∃ (a : ℝ) (N : Submodule ℝ E) (p : E →L[ℝ] N), 0 < a ∧ (∀ v : N, p v = v) ∧
      (∀ v ∈ N, v ≠ 0 → B v v + a * L v ^ 2 < 0) ∧
      ∀ v, p v = 0 → v ≠ 0 → 0 < B v v + a * L v ^ 2 := by
  let A (a : ℝ) := B + a • (L.smulRight L)
  have ha (a : ℝ) (x y : E) : A a x y = B x y + a * (L x * L y) := rfl
  have hsym (a : ℝ) (x y : E) : A a x y = A a y x := by
    rw [ha, ha, hs, mul_comm (L x)]
  have hzero (a : ℝ) (x) (hx : A a x = 0) (hn : x ≠ 0) : L x ≠ 0 := by
    intro h
    apply hn
    refine hk x ?_ h
    ext y
    have hh : A a x y = 0 := by rw [hx]; rfl
    simpa [ha, h] using hh
  have he : ∃ a > (0 : ℝ), ∀ x, A a x = 0 → x = 0 := by
    by_cases h : ∀ x, A 1 x = 0 → x = 0
    · exact ⟨1, one_pos, h⟩
    push Not at h
    obtain ⟨x, hx, hn⟩ := h
    refine ⟨2, by norm_num, fun y hy => ?_⟩
    by_contra hny
    have h₁ : A 1 x y = 0 := by rw [hx]; rfl
    have h₂ : A 2 y x = 0 := by rw [hy]; rfl
    rw [ha] at h₁ h₂
    rw [hs y x, mul_comm (L y)] at h₂
    exact mul_ne_zero (hzero _ _ hx hn) (hzero _ _ hy hny) (by linarith)
  obtain ⟨a, hap, hker⟩ := he
  obtain ⟨N, p, hp, hneg, hpos⟩ := negative_projection (A a) (hsym a) hker
  refine ⟨a, N, p, hap, hp, ?_, ?_⟩
  · intro v hv hv0
    rw [sq]; exact hneg v hv hv0
  · intro v hv hv0
    rw [sq]; exact hpos v hv hv0

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
