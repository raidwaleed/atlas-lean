/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.LinearProgrammingValueDifferentiabilityComplete
import Mathlib.Analysis.Calculus.FDeriv.Linear

namespace MathlibExtTest.Geometry.LinearProgrammingValueDifferentiabilityComplete

open scoped Matrix
open WantedExt.Geometry.LinearProgrammingValueDifferentiabilityWanted

/-- Positive nonzero test for `lp_optimal_dual_eq_gradient_and_unique`:
for `A = ![![1]]`, `b = ![2]`, `c = ![3]`, the value function is `v(d) = 3 * d 0` on `d 0 ≥ 0`,
differentiable at `b = ![2]` with gradient `![3]`, and the unique optimal dual vector is `![3]`. -/
example :
    let A : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]
    let b : Fin 1 → ℝ := ![2]
    let c : Fin 1 → ℝ := ![3]
    let OptimalDual (y : Fin 1 → ℝ) : Prop :=
      0 ≤ y ∧ c ≤ Aᵀ.mulVec y ∧
        ∀ z : Fin 1 → ℝ, 0 ≤ z → c ≤ Aᵀ.mulVec z → b ⬝ᵥ y ≤ b ⬝ᵥ z
    OptimalDual ![3] ∧ ∀ y, OptimalDual y → y = ![3] := by
  intro A b c OptimalDual
  let V (d : Fin 1 → ℝ) : EReal :=
    ⨆ x : {x : Fin 1 → ℝ // 0 ≤ x ∧ A.mulVec x ≤ d}, (↑(c ⬝ᵥ x.val) : EReal)
  let v (d : EuclideanSpace ℝ (Fin 1)) : ℝ := (V (WithLp.ofLp d)).toReal
  have hV_nonneg : ∀ d : Fin 1 → ℝ, 0 ≤ d 0 → V d = ↑(3 * d 0) := by
    intro d hd
    apply le_antisymm
    · refine iSup_le fun ⟨x, hx0, hAx⟩ => ?_
      rw [EReal.coe_le_coe_iff]
      have h1 : x 0 ≤ d 0 := by simpa [A, Matrix.mulVec, dotProduct] using hAx 0
      have h2 : c ⬝ᵥ x = 3 * x 0 := by simp [c, dotProduct]
      linarith
    · refine le_iSup_of_le ⟨d, fun i => by fin_cases i; exact hd, fun i => ?_⟩ ?_
      · fin_cases i; simp [A, Matrix.mulVec, dotProduct]
      · simp [c, dotProduct]
  have hfinite : b ∈ interior {d : Fin 1 → ℝ | V d ≠ ⊥ ∧ V d ≠ ⊤} := by
    have hsub : {d : Fin 1 → ℝ | (0 : ℝ) < d 0} ⊆ {d : Fin 1 → ℝ | V d ≠ ⊥ ∧ V d ≠ ⊤} := by
      intro d hd
      have hEq := hV_nonneg d (le_of_lt hd)
      change V d ≠ ⊥ ∧ V d ≠ ⊤
      rw [hEq]
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
    have hopen : IsOpen {d : Fin 1 → ℝ | (0 : ℝ) < d 0} :=
      isOpen_lt continuous_const (continuous_apply 0)
    exact interior_maximal hsub hopen (by simp [b])
  have hgrad_eq : HasGradientAt v (WithLp.toLp 2 ![3]) (WithLp.toLp 2 b) := by
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun d => inner ℝ (WithLp.toLp 2 ![3]) d
    have hf : HasGradientAt f (WithLp.toLp 2 ![3]) (WithLp.toLp 2 b) :=
      (innerSL ℝ (WithLp.toLp 2 ![3])).hasFDerivAt
    have heq : v =ᶠ[nhds (WithLp.toLp 2 b)] f := by
      have hopen : IsOpen {d : EuclideanSpace ℝ (Fin 1) | (0 : ℝ) < d.ofLp 0} :=
        isOpen_lt continuous_const ((continuous_apply 0).comp
          (EuclideanSpace.equiv (Fin 1) ℝ).continuous)
      filter_upwards [hopen.mem_nhds (by simp [b] : (0 : ℝ) < (WithLp.toLp 2 b).ofLp 0)] with d hd
      have hVd := hV_nonneg (WithLp.ofLp d) (le_of_lt hd)
      simp only [v, hVd, EReal.toReal_coe, f, EuclideanSpace.inner_eq_star_dotProduct,
        Fin.sum_univ_one, dotProduct, star_trivial, Matrix.cons_val_zero]
      ring
    exact hf.congr_of_eventuallyEq heq
  have hres := lp_optimal_dual_eq_gradient_and_unique A b c hfinite hgrad_eq.differentiableAt
  obtain ⟨y₀, hy₀, huniq⟩ := hres.2
  have hy₀_eq : y₀ = ![3] := by
    rw [hres.1 y₀ hy₀, hgrad_eq.gradient]
  subst hy₀_eq
  exact ⟨hy₀, huniq⟩

/-- Negative boundary test: dropping ONLY `hdiff` at the kink `b = ![1, 1]` of
`max x` subject to `x ≥ 0`, `x ≤ d 0`, `x ≤ d 1` (`m = 2, n = 1`, `A = ![![1], ![1]]`, `c = ![1]`):
`b` lies in the interior of the finite domain `{d | 0 ≤ d 0 ∧ 0 ≤ d 1}`, yet BOTH `![1, 0]` and
`![0, 1]` are distinct optimal dual vectors, refuting `∃! y, OptimalDual y`. -/
example :
    let A : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![1]]
    let b : Fin 2 → ℝ := ![1, 1]
    let c : Fin 1 → ℝ := ![1]
    let V (d : Fin 2 → ℝ) : EReal :=
      ⨆ x : {x : Fin 1 → ℝ // 0 ≤ x ∧ A.mulVec x ≤ d}, (↑(c ⬝ᵥ x.val) : EReal)
    let OptimalDual (y : Fin 2 → ℝ) : Prop :=
      0 ≤ y ∧ c ≤ Aᵀ.mulVec y ∧
        ∀ z : Fin 2 → ℝ, 0 ≤ z → c ≤ Aᵀ.mulVec z → b ⬝ᵥ y ≤ b ⬝ᵥ z
    b ∈ interior {d : Fin 2 → ℝ | V d ≠ ⊥ ∧ V d ≠ ⊤} ∧ ¬ ∃! y, OptimalDual y := by
  intro A b c V OptimalDual
  have hV_nonneg : ∀ d : Fin 2 → ℝ, 0 ≤ d 0 → 0 ≤ d 1 → V d = ↑(min (d 0) (d 1)) := by
    intro d hd0 hd1
    apply le_antisymm
    · refine iSup_le fun ⟨x, _, hAx⟩ => ?_
      rw [EReal.coe_le_coe_iff]
      have h0 : x 0 ≤ d 0 := by simpa [A, Matrix.mulVec, dotProduct] using hAx 0
      have h1 : x 0 ≤ d 1 := by simpa [A, Matrix.mulVec, dotProduct] using hAx 1
      have h2 : c ⬝ᵥ x = x 0 := by simp [c, dotProduct]
      rw [h2]
      exact le_min h0 h1
    · refine le_iSup_of_le ⟨![min (d 0) (d 1)], fun i => ?_, fun i => ?_⟩ ?_
      · fin_cases i; exact le_min hd0 hd1
      · fin_cases i
        · simp [A, Matrix.mulVec, dotProduct]
        · simp [A, Matrix.mulVec, dotProduct]
      · simp [c, dotProduct]
  refine ⟨?_, ?_⟩
  · have hsub : {d : Fin 2 → ℝ | (0 : ℝ) < d 0 ∧ (0 : ℝ) < d 1} ⊆
        {d : Fin 2 → ℝ | V d ≠ ⊥ ∧ V d ≠ ⊤} := by
      intro d ⟨hd0, hd1⟩
      simp [hV_nonneg d (le_of_lt hd0) (le_of_lt hd1)]
    have hopen : IsOpen {d : Fin 2 → ℝ | (0 : ℝ) < d 0 ∧ (0 : ℝ) < d 1} :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt continuous_const (continuous_apply 1))
    exact interior_maximal hsub hopen (by simp [b])
  · have hmul : ∀ z : Fin 2 → ℝ, (Aᵀ.mulVec z) 0 = z 0 + z 1 := fun z => by
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change (1 : ℝ) * z 0 + 1 * z 1 = z 0 + z 1
      ring
    have hopt1 : OptimalDual ![1, 0] := by
      refine ⟨fun i => by fin_cases i <;> norm_num, fun j => ?_, fun z _ hzA => ?_⟩
      · fin_cases j
        have := hmul ![1, 0]
        change (1 : ℝ) ≤ (Aᵀ.mulVec ![1, 0]) 0
        rw [this]; norm_num
      · have h0 := hzA 0
        rw [hmul z] at h0
        change (1 : ℝ) ≤ z 0 + z 1 at h0
        simp only [b, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, one_mul]
        linarith
    have hopt2 : OptimalDual ![0, 1] := by
      refine ⟨fun i => by fin_cases i <;> norm_num, fun j => ?_, fun z _ hzA => ?_⟩
      · fin_cases j
        have := hmul ![0, 1]
        change (1 : ℝ) ≤ (Aᵀ.mulVec ![0, 1]) 0
        rw [this]; norm_num
      · have h0 := hzA 0
        rw [hmul z] at h0
        change (1 : ℝ) ≤ z 0 + z 1 at h0
        simp only [b, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, one_mul]
        linarith
    rintro ⟨y, _, huniq⟩
    have h1 : (![1, 0] : Fin 2 → ℝ) = ![0, 1] := (huniq _ hopt1).trans (huniq _ hopt2).symm
    have h0 := congrFun h1 0
    norm_num at h0

end MathlibExtTest.Geometry.LinearProgrammingValueDifferentiabilityComplete
