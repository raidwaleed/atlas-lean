/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.Convex.LinearProgrammingValueSensitivity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.Analysis.Convex.LinearProgrammingWeakDuality

public section

namespace WantedExt.Geometry.LinearProgrammingValueDifferentiabilityWanted

open scoped Matrix

set_option linter.unusedVariables false in
/-- **Differentiability of the LP value function and shadow prices.** Let `V(d)` be the
extended-real supremum of `cᵀx` over `x ≥ 0` and `Ax ≤ d`. If `b` is in the interior of
the set where `V` is finite and the real value function is differentiable at `b`, every
optimal dual vector equals its Euclidean gradient, and an optimal dual vector exists uniquely.
Dual feasibility means `y ≥ 0` and `Aᵀy ≥ c`; dual optimality minimizes `bᵀy`.

The finite-domain condition excludes both infinities before using `EReal.toReal`.
`WithLp.toLp 2` identifies coordinate vectors with Euclidean space, and `WithLp.ofLp`
returns the gradient's coordinates. The value is the same supremum as in
`MathlibExt.Analysis.Convex.LPDuality.lp_value_le_add_optimal_dual_dot`.

Source: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
2004, §5.6.3, formula (5.58), in LP maximization form.
https://web.stanford.edu/~boyd/cvxbook/ -/
theorem lp_optimal_dual_eq_gradient_and_unique {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) :
    let V (d : Fin m → ℝ) : EReal :=
      ⨆ x : {x : Fin n → ℝ // 0 ≤ x ∧ A.mulVec x ≤ d}, (↑(c ⬝ᵥ x.val) : EReal)
    let v (d : EuclideanSpace ℝ (Fin m)) : ℝ := (V (WithLp.ofLp d)).toReal
    let OptimalDual (y : Fin m → ℝ) : Prop :=
      0 ≤ y ∧ c ≤ Aᵀ.mulVec y ∧
        ∀ z : Fin m → ℝ, 0 ≤ z → c ≤ Aᵀ.mulVec z → b ⬝ᵥ y ≤ b ⬝ᵥ z
    ∀ (hfinite : b ∈ interior {d : Fin m → ℝ | V d ≠ ⊥ ∧ V d ≠ ⊤})
      (hdiff : DifferentiableAt ℝ v (WithLp.toLp 2 b)),
      (∀ y : Fin m → ℝ, OptimalDual y →
        y = WithLp.ofLp (gradient v (WithLp.toLp 2 b))) ∧
      ∃! y : Fin m → ℝ, OptimalDual y := by
  intro V v OptimalDual hfinite hdiff
  have hb_fin : V b ≠ ⊥ ∧ V b ≠ ⊤ := interior_subset hfinite
  have hfeas : ∃ x : Fin n → ℝ, 0 ≤ x ∧ A.mulVec x ≤ b := by
    by_contra hnone
    push Not at hnone
    have hempty : IsEmpty {x : Fin n → ℝ // 0 ≤ x ∧ A.mulVec x ≤ b} :=
      ⟨fun ⟨x, hx1, hx2⟩ => hnone x hx1 hx2⟩
    have hbot : V b = ⊥ := by
      simp only [V, iSup_of_empty]
    exact hb_fin.1 hbot
  have hbdd : ∃ M : ℝ, ∀ x : Fin n → ℝ, 0 ≤ x → A.mulVec x ≤ b → c ⬝ᵥ x ≤ M := by
    refine ⟨(V b).toReal, fun x hx1 hx2 => ?_⟩
    have hle : (↑(c ⬝ᵥ x) : EReal) ≤ V b := le_iSup_of_le ⟨x, hx1, hx2⟩ le_rfl
    have hcoe : V b = ↑((V b).toReal) := (EReal.coe_toReal hb_fin.2 hb_fin.1).symm
    rw [hcoe, EReal.coe_le_coe_iff] at hle
    exact hle
  -- Existence of an optimal dual vector from strong LP duality
  have hexists : ∃ y₀ : Fin m → ℝ, OptimalDual y₀ := by
    obtain ⟨xopt, y₀, hxopt, hAxopt, hy₀, hAty₀, hstrong⟩ :=
      MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality A b c hfeas hbdd
    refine ⟨y₀, hy₀, hAty₀, fun z hz hzA => ?_⟩
    rw [← hstrong]
    exact MathlibExt.Analysis.Convex.LPWeakDuality.weak_linear_programming_duality A b c
      hxopt hAxopt hz hzA
  -- Every optimal dual equals the Euclidean gradient of v at b
  have hgrad : ∀ y : Fin m → ℝ, OptimalDual y →
      y = WithLp.ofLp (gradient v (WithLp.toLp 2 b)) := by
    rintro y ⟨hy, hyA, hy_opt⟩
    have hsup : ∀ b' : Fin m → ℝ, V b' ≤ V b + (↑(y ⬝ᵥ (b' - b)) : EReal) :=
      MathlibExt.Analysis.Convex.LPDuality.lp_value_le_add_optimal_dual_dot A b c y
        hfeas hbdd hy hyA hy_opt
    let bE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 b
    let yE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 y
    let g : EuclideanSpace ℝ (Fin m) → ℝ := fun d => v d - inner ℝ yE (d - bE)
    have hmax : IsLocalMax g bE := by
      have hnhds : {d : Fin m → ℝ | V d ≠ ⊥ ∧ V d ≠ ⊤} ∈ nhds b :=
        mem_interior_iff_mem_nhds.mp hfinite
      have hcont : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ)) :=
        (EuclideanSpace.equiv (Fin m) ℝ).continuous
      have hnhdsE : (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ)) ⁻¹'
          {d : Fin m → ℝ | V d ≠ ⊥ ∧ V d ≠ ⊤} ∈ nhds bE :=
        hcont.continuousAt.preimage_mem_nhds hnhds
      filter_upwards [hnhdsE] with d hd
      have hleE := hsup (WithLp.ofLp d)
      have hd_coe : V (WithLp.ofLp d) = ↑(v d) := (EReal.coe_toReal hd.2 hd.1).symm
      have hb_coe : V b = ↑(v bE) := (EReal.coe_toReal hb_fin.2 hb_fin.1).symm
      rw [hd_coe, hb_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hleE
      have hinner : inner ℝ yE (d - bE) = y ⬝ᵥ (WithLp.ofLp d - b) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [yE, bE, star_trivial, dotProduct_comm]
        rfl
      simp only [g, sub_self, inner_zero_right, sub_zero, hinner]
      linarith
    have hderiv_v : HasFDerivAt v (innerSL ℝ (gradient v bE)) bE := hdiff.hasGradientAt
    have hderiv_lin : HasFDerivAt (fun d : EuclideanSpace ℝ (Fin m) => inner ℝ yE (d - bE))
        (innerSL ℝ yE) bE := by
      have h1 : HasFDerivAt (fun d : EuclideanSpace ℝ (Fin m) =>
          inner ℝ yE d - inner ℝ yE bE) (innerSL ℝ yE) bE :=
        ((innerSL ℝ yE).hasFDerivAt (x := bE)).sub_const (inner ℝ yE bE)
      have heq : (fun d : EuclideanSpace ℝ (Fin m) => inner ℝ yE (d - bE)) =
          fun d => inner ℝ yE d - inner ℝ yE bE := funext fun d => inner_sub_right _ _ _
      rwa [heq]
    have hderiv_g : HasFDerivAt g (innerSL ℝ (gradient v bE) - innerSL ℝ yE) bE :=
      hderiv_v.sub hderiv_lin
    have hzero : innerSL ℝ (gradient v bE) - innerSL ℝ yE = 0 :=
      hmax.hasFDerivAt_eq_zero hderiv_g
    have heq_sl : innerSL ℝ (gradient v bE) = innerSL ℝ yE := sub_eq_zero.mp hzero
    funext i
    have hi := congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ =>
      L (EuclideanSpace.single i (1 : ℝ))) heq_sl
    simp only [innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul,
      RCLike.conj_to_real] at hi
    exact hi.symm
  obtain ⟨y₀, hy₀⟩ := hexists
  exact ⟨hgrad, y₀, hy₀, fun y hy => (hgrad y hy).trans (hgrad y₀ hy₀).symm⟩

end WantedExt.Geometry.LinearProgrammingValueDifferentiabilityWanted
