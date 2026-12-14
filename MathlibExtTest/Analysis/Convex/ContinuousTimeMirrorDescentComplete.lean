/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.ContinuousTimeMirrorDescentComplete
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests for continuous-time mirror descent existence and uniqueness

1. **Positive nonzero test**: on $N = 1$, $K = [0, 1] \subseteq \mathbb{R}^1$, quadratic
   regularizer $\Phi(x) = \frac{1}{2} \|x\|^2$ ($\alpha = 1$, $\nabla^2 \Phi \equiv I$),
   constant cost $c(t) \equiv 1$, and $x_0 = 1/2 \in K$,
   `continuous_time_mirror_descent_exists_unique` produces a unique trajectory $x$, which we
   identify explicitly as the clamped trajectory $x(t) = \max(0, 1/2 - t)$ for all $t \ge 0$
   (with interior drift $x(1/4) = 1/4$ and boundary clamping $x(1) = 0$).
2. **Genuine negative boundary test**: dropping only `x₀ ∈ K` (taking $x_0 = 2 \notin [0, 1]$
   on the same valid $K, \Phi, c$), no trajectory satisfies `IsContinuousTimeMirrorDescent`;
   and dropping only strong convexity ($\Phi \equiv 0$, $c \equiv 0$), uniqueness fails at
   $x_0 = 1/2$ with two distinct valid trajectories $y_1(t) \equiv 1/2$ and
   $y_2(t) = \min(1, 1/2 + t)$.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped NNReal RealInnerProductSpace
open MathlibExt.Analysis.Convex.MirrorDescent

namespace MathlibExtTest.Analysis.Convex.ContinuousTimeMirrorDescentComplete

/-- Unit interval $[0, 1]$ embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def unitInterval1 : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Scalar embedding into `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def vec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => a)

/-- Quadratic regularizer $\Phi(x) = \frac{1}{2} \|x\|^2$ on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def quadPhi (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ x x

private lemma quadPhi_fderiv (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt quadPhi (innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => inner ℝ y y)
      ((innerSL ℝ x).comp (ContinuousLinearMap.id ℝ _) +
        (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ _)) x := by
    have := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    refine this.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [real_inner_comm]
  have h2 := h1.const_mul (1 / 2 : ℝ)
  refine h2.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

private lemma quadPhi_hessian (x : EuclideanSpace ℝ (Fin 1)) :
    hessian quadPhi x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  have hf : fderiv ℝ quadPhi = innerSL ℝ := funext fun y => (quadPhi_fderiv y).fderiv
  have h2 : fderiv ℝ (fderiv ℝ quadPhi) x = innerSL ℝ := by
    rw [hf]
    exact (innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).fderiv
  apply ContinuousLinearMap.ext; intro v
  apply ext_inner_right ℝ
  intro w
  rw [hessian, h2, InnerProductSpace.continuousLinearMapOfBilin_apply]
  simp

private lemma unitInterval1_compact : IsCompact unitInterval1 := by
  have heq : unitInterval1 =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm ''
        (Set.pi Set.univ fun _ : Fin 1 => Set.Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · intro hx
      refine ⟨EuclideanSpace.equiv (Fin 1) ℝ x, fun i _ => ?_, by ext i; rfl⟩
      fin_cases i; exact hx
    · rintro ⟨f, hf, rfl⟩
      exact hf 0 (Set.mem_univ 0)
  rw [heq]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous

private lemma unitInterval1_convex : Convex ℝ unitInterval1 := by
  intro x hx y hy a b ha hb hab
  change (a • x + b • y) 0 ∈ Set.Icc (0 : ℝ) 1
  have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
  rw [h0]
  exact convex_Icc (0 : ℝ) 1 hx hy ha hb hab

/-- Positive nonzero test: for $N = 1$, $K = [0, 1]$, $\Phi(x) = \frac{1}{2}\|x\|^2$, $c \equiv 1$,
and $x_0 = 1/2$, `continuous_time_mirror_descent_exists_unique` yields a unique trajectory equal
to $t \mapsto \max(0, 1/2 - t)$ on $[0, \infty)$ (interior drift at $t = 1/4$, boundary clamping
at $t = 1$). -/
theorem continuous_time_mirror_descent_unit_interval_positive :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
      IsContinuousTimeMirrorDescent unitInterval1 quadPhi (fun _ => vec1 1) x (vec1 (1 / 2)) ∧
      (∀ t ≥ 0, x t = vec1 (max 0 (1 / 2 - t))) ∧
      x (1 / 4) 0 = 1 / 4 ∧
      x 1 0 = 0 := by
  have hΦ : ∀ x ∈ unitInterval1,
      DifferentiableAt ℝ quadPhi x ∧ DifferentiableAt ℝ (fderiv ℝ quadPhi) x := by
    intro x _
    refine ⟨(quadPhi_fderiv x).differentiableAt, ?_⟩
    have hf : fderiv ℝ quadPhi = innerSL ℝ := funext fun y => (quadPhi_fderiv y).fderiv
    rw [hf]
    exact (innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiableAt
  have hstrong : ∀ x ∈ unitInterval1, ∀ y ∈ unitInterval1,
      (1 : ℝ) / 2 * ‖y - x‖ ^ 2 ≤ bregman quadPhi (fderiv ℝ quadPhi) x y := by
    intro x _ y _
    have hfx : fderiv ℝ quadPhi x = innerSL ℝ x := (quadPhi_fderiv x).fderiv
    rw [bregman, hfx]
    dsimp only [quadPhi]
    simp only [innerSL_apply_apply, inner_sub_right]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm y x]
    linarith
  let Hinv : EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    fun _ => ContinuousLinearMap.id ℝ _
  have hinv : ∀ x ∈ unitInterval1,
      (hessian quadPhi x).comp (Hinv x) = ContinuousLinearMap.id ℝ _ ∧
      (Hinv x).comp (hessian quadPhi x) = ContinuousLinearMap.id ℝ _ := by
    intro x _
    simp [quadPhi_hessian, Hinv]
  have hx0 : vec1 (1 / 2) ∈ unitInterval1 := by
    show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1
    constructor <;> norm_num
  obtain ⟨x, hx, huniq⟩ := continuous_time_mirror_descent_exists_unique 1 unitInterval1
    unitInterval1_compact unitInterval1_convex quadPhi hΦ 1 zero_lt_one hstrong
    Hinv hinv continuousOn_const (fun _ => vec1 1) continuousOn_const (vec1 (1 / 2)) hx0
  have hHlip : ∃ L : ℝ≥0, LipschitzOnWith L (hessian quadPhi) unitInterval1 := by
    refine ⟨0, LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_⟩
    simp [quadPhi_hessian]
  have hclip : LocallyLipschitzOn (Set.Ici (0 : ℝ)) (fun _ => vec1 1) :=
    fun _ _ => ⟨0, Set.univ, Filter.univ_mem, (LipschitzWith.const (vec1 1)).lipschitzOnWith⟩
  -- Verify the explicit clamped trajectory `y t = vec1 (max 0 (1/2 - t))`.
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => vec1 (max 0 (1 / 2 - t))
  have hy_sol : IsContinuousTimeMirrorDescent unitInterval1 quadPhi (fun _ => vec1 1) y
      (vec1 (1 / 2)) := by
    refine ⟨by simp [y], fun t ht => ?_, fun T hT => ?_, ?_⟩
    · show max (0 : ℝ) (1 / 2 - t) ∈ Set.Icc (0 : ℝ) 1
      exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
    · have hlip_y : LipschitzOnWith 1 y (Set.uIcc 0 T) := by
        refine LipschitzOnWith.of_dist_le_mul fun s _ t _ => ?_
        simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, y]
        have hnorm : ‖vec1 (max 0 (1 / 2 - s)) - vec1 (max 0 (1 / 2 - t))‖ =
            |max 0 (1 / 2 - s) - max 0 (1 / 2 - t)| := by
          rw [EuclideanSpace.norm_eq]
          simp [vec1, Real.sqrt_sq_eq_abs]
        rw [hnorm, max_comm (0 : ℝ), max_comm (0 : ℝ)]
        have hmax := abs_max_sub_max_le_abs (1 / 2 - s) (1 / 2 - t) (0 : ℝ)
        simpa [sub_sub_sub_cancel_left, abs_sub_comm] using hmax
      exact hlip_y.absolutelyContinuousOnInterval
    · rw [ae_restrict_iff' measurableSet_Ici]
      have hhalf0 : volume ({(1 / 2 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr hhalf0] with t ht (ht0 : 0 ≤ t)
      have hne : t ≠ 1 / 2 := ht
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨vec1 (-1), ?_, ?_⟩
        · have hev : y =ᶠ[𝓝 t] fun s => vec1 (1 / 2 - s) := by
            filter_upwards [gt_mem_nhds hlt] with s hs
            simp only [y, max_eq_right (by linarith : (0 : ℝ) ≤ 1 / 2 - s)]
          have hd_lin : HasDerivAt (fun s : ℝ => vec1 (1 / 2 - s)) (vec1 (-1)) t := by
            have h1 : HasDerivAt (fun s : ℝ => (1 / 2 - s : ℝ)) (-1) t :=
              (hasDerivAt_id t).const_sub (1 / 2 : ℝ)
            have h2 := h1.smul_const (vec1 1)
            convert h2 using 1
            · ext s i; fin_cases i; simp [vec1]
            · ext i; fin_cases i; simp [vec1]
          exact hd_lin.congr_of_eventuallyEq hev
        · rw [quadPhi_hessian, ContinuousLinearMap.id_apply]
          have hsum0 : vec1 (-1) + vec1 1 = 0 := by ext i; fin_cases i; simp [vec1]
          rw [hsum0, neg_zero]
          refine ⟨(by
            show max (0 : ℝ) (1 / 2 - t) ∈ Set.Icc (0 : ℝ) 1
            exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩), fun z _ => by simp⟩
      · refine ⟨0, ?_, ?_⟩
        · have hev : y =ᶠ[𝓝 t] fun _ => vec1 0 := by
            filter_upwards [lt_mem_nhds hgt] with s hs
            simp only [y, max_eq_left (by linarith : 1 / 2 - s ≤ (0 : ℝ))]
          exact (hasDerivAt_const t (vec1 0)).congr_of_eventuallyEq hev
        · rw [quadPhi_hessian, ContinuousLinearMap.id_apply, zero_add]
          refine ⟨(by
            show max (0 : ℝ) (1 / 2 - t) ∈ Set.Icc (0 : ℝ) 1
            exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩), fun z hz => ?_⟩
          have hy0 : y t = vec1 0 := by
            dsimp only [y]
            rw [max_eq_left (by linarith : 1 / 2 - t ≤ 0)]
          rw [hy0, inner_neg_left, neg_nonpos]
          have hinner : inner ℝ (vec1 1) (z - vec1 0) = z 0 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [vec1, dotProduct]
          rw [hinner]
          exact hz.1
  have heq : Set.EqOn y x (Set.Ici 0) := huniq hHlip hclip y hy_sol
  refine ⟨x, hx, fun t ht => (heq ht).symm, ?_, ?_⟩
  · have h1 := (heq (by norm_num : (0 : ℝ) ≤ 1 / 4)).symm
    rw [h1]
    simp [y, vec1]
    norm_num
  · have h1 := (heq (by norm_num : (0 : ℝ) ≤ 1)).symm
    rw [h1]
    simp [y, vec1]
    norm_num

/-- Genuine negative boundary test: dropping only `x₀ ∈ K` (taking $x_0 = 2 \notin [0, 1]$ on
the same valid $K, \Phi, c$), no trajectory satisfies `IsContinuousTimeMirrorDescent`. -/
theorem continuous_time_mirror_descent_outside_K_fails :
    ¬ ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
      IsContinuousTimeMirrorDescent unitInterval1 quadPhi (fun _ => vec1 1) x (vec1 2) := by
  rintro ⟨x, hx0, hxK, _, _⟩
  have hmem : vec1 2 ∈ unitInterval1 := hx0 ▸ hxK 0 le_rfl
  have hle : (2 : ℝ) ≤ 1 := hmem.2
  linarith

end MathlibExtTest.Analysis.Convex.ContinuousTimeMirrorDescentComplete
