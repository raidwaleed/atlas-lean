/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.DeficitTest
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A cubic weight on a disk

The cube of the positive part of the difference of squared radii gives a
twice continuously differentiable weight supported on a disk. Its Laplacian
controls the gradient term up to an explicit multiple of the weight.
-/

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

/-- Cubic disk weight of radius `d` when `d` is positive. -/
@[expose] public noncomputable def diskWeight (d : ℝ) (x : E) : ℝ :=
  max (d ^ 2 - ‖x‖ ^ 2) 0 ^ 3

private lemma cube_deriv (s : ℝ) :
    HasDerivAt (fun z : ℝ ↦ max z 0 ^ 3) (3 * max s 0 ^ 2) s := by
  have h := flat_join_deriv (b := 0) (G := fun z ↦ z ^ 3) (G' := fun z ↦ 3 * z ^ 2)
    (by norm_num) (by norm_num) (fun z _ ↦ by simpa using (hasDerivAt_id' z).fun_pow 3) s
  have he : (fun z : ℝ ↦ max z 0 ^ 3) = fun z ↦ if z ≤ 0 then 0 else z ^ 3 := by
    ext z
    split_ifs with hz
    · simp [max_eq_right hz]
    · simp [max_eq_left (le_of_not_ge hz)]
  rw [he]
  convert h using 1
  split_ifs with hz
  · simp [max_eq_right hz]
  · simp [max_eq_left (le_of_not_ge hz)]

private lemma cube_slope_deriv (s : ℝ) :
    HasDerivAt (fun z : ℝ ↦ 3 * max z 0 ^ 2) (6 * max s 0) s := by
  have h := flat_join_deriv (b := 0) (G := fun z ↦ 3 * z ^ 2) (G' := fun z ↦ 6 * z)
    (by norm_num) (by norm_num) (fun z _ ↦ by
      convert ((hasDerivAt_id' z).fun_pow 2).const_mul 3 using 1
      norm_num
      ring) s
  have he : (fun z : ℝ ↦ 3 * max z 0 ^ 2) = fun z ↦ if z ≤ 0 then 0 else 3 * z ^ 2 := by
    ext z
    split_ifs with hz
    · simp [max_eq_right hz]
    · simp [max_eq_left (le_of_not_ge hz)]
  rw [he]
  convert h using 1
  split_ifs with hz
  · simp [max_eq_right hz]
  · simp [max_eq_left (le_of_not_ge hz)]

variable {d L : ℝ}

/-- The cubic disk weight has two continuous derivatives on the whole plane. -/
public lemma diskWeight_smooth (d : ℝ) : ContDiff ℝ 2 (diskWeight d) :=
  (scalar_contDiff_two cube_deriv cube_slope_deriv (by fun_prop)).comp
    (contDiff_const.sub (contDiff_norm_sq ℝ))

/-- The disk weight is nonnegative everywhere. -/
public lemma diskWeight_nonneg (d : ℝ) (x : E) : 0 ≤ diskWeight d x :=
  pow_nonneg (le_max_right _ _) _

/-- The disk weight is strictly positive at every point of the open disk. -/
public lemma diskWeight_pos {x : E} (hx : x ∈ Metric.ball (0 : E) d) :
    0 < diskWeight d x := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact pow_pos (lt_max_of_lt_left (sub_pos.mpr
    (pow_lt_pow_left₀ hx (norm_nonneg _) (by decide)))) _

/-- For nonnegative radius the weight vanishes off the closed disk. -/
public lemma diskWeight_support (hd : 0 ≤ d) (x : E) (hx : x ∉ Metric.closedBall (0 : E) d) :
    diskWeight d x = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  simp [diskWeight, max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hd hx.le 2))]

private lemma diskWeight_derivatives (d : ℝ) (x : E) :
    let l := max (d ^ 2 - ‖x‖ ^ 2) 0
    ‖gradient (diskWeight d) x‖ = 6 * ‖x‖ * l ^ 2 ∧
      Δ (diskWeight d) x = 24 * ‖x‖ ^ 2 * l - 12 * l ^ 2 := by
  let f := fun y : E ↦ d ^ 2 - ‖y‖ ^ 2
  have hf : ContDiff ℝ 2 f := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hg : HasGradientAt f (-((2 : ℝ) • x)) x := by
    have h : HasGradientAt (fun y : E ↦ d ^ 2) 0 x := hasGradientAt_const _ _
    simpa only [zero_sub, real_inner_self_eq_norm_sq] using h.sub (hasGradientAt_inner_self x)
  have hl : Δ f x = -4 := by
    have h := (contDiffAt_const (c := d ^ 2)).laplacian_sub
      ((contDiff_norm_sq ℝ).contDiffAt (x := x))
    change Δ f x = _ at h
    rw [h, MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple.laplacian_norm_sq]
    simp
    norm_num
  have hd := (HasDerivAt.comp_hasGradientAt hg (cube_deriv _)).gradient
  have he := plane_laplacian_comp (H := fun z : ℝ ↦ max z 0 ^ 3)
    (H' := fun z ↦ 3 * max z 0 ^ 2) (H'' := fun z ↦ 6 * max z 0)
    hf (diskWeight_smooth d) (fun _ ↦ cube_deriv _) (fun _ ↦ cube_slope_deriv _) x
  unfold diskWeight
  constructor
  · erw [hd, norm_smul, Real.norm_of_nonneg (by positivity), norm_neg, norm_smul]
    norm_num [f]
    ring
  · erw [he, hl, hg.gradient, norm_neg, norm_smul]
    norm_num [f]
    ring

private lemma disk_polynomial (hd : 0 < d) (L y : ℝ) :
    let l := max (d ^ 2 - y ^ 2) 0
    0 ≤ 24 * y ^ 2 * l - 12 * l ^ 2 - L * (6 * y * l ^ 2) +
      (30 / d ^ 2 + 6 * L ^ 2) * l ^ 3 := by
  intro l
  rcases le_total (d ^ 2 - y ^ 2) 0 with h | h
  · simp [l, max_eq_right h]
  have he : l = d ^ 2 - y ^ 2 := max_eq_left h
  have hp : 0 ≤ l := le_max_right _ _
  have hc : 0 ≤ 18 * y ^ 2 - 12 * l + 30 / d ^ 2 * l ^ 2 := by
    rw [show y ^ 2 = d ^ 2 - l by linarith only [he]]
    field_simp
    linarith only [sq_nonneg (d ^ 2 - 2 * l), sq_nonneg (d ^ 2)]
  linarith only [mul_nonneg hp hc, mul_nonneg hp (sq_nonneg (y - L * l)),
    mul_nonneg hp (sq_nonneg (y + L * l))]

/-- For positive radius and any real coefficient the Laplacian minus the
coefficient times the gradient norm is bounded below by the negative of
`30 / d² + 6 L²` times the disk weight. -/
public lemma diskWeight_inequality (hd : 0 < d) (L : ℝ) (x : E) :
    0 ≤ Δ (diskWeight d) x - L * ‖gradient (diskWeight d) x‖ +
      (30 / d ^ 2 + 6 * L ^ 2) * diskWeight d x := by
  obtain ⟨hg, hl⟩ := diskWeight_derivatives d x
  rw [hl, hg]
  exact disk_polynomial hd L ‖x‖

/-- Every nonnegative twice continuously differentiable function on the plane
satisfies the profile bounds on a compact set with some nonnegative constant at
least as large as a prescribed lower bound. -/
public lemma exists_profile {D : Set E} (hD : IsCompact D) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hp : ∀ x, 0 ≤ f x) (L : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧ L ≤ N ∧ Profile D N f := by
  obtain ⟨A, ha⟩ := hD.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B, hb⟩ := hD.exists_bound_of_continuousOn (plane_gradient hf).continuous.continuousOn
  obtain ⟨C, hc⟩ := hD.exists_bound_of_continuousOn (continuous_plane_laplacian hf).continuousOn
  let N := max (max 0 L) (max A (max B C))
  have h : max (max 0 L) (max A (max B C)) ≤ N := le_rfl
  simp only [max_le_iff] at h
  exact ⟨N, h.1.1, h.1.2, hf, hp, fun x hx ↦
    ⟨((le_abs_self _).trans (ha x hx)).trans h.2.1, (hb x hx).trans h.2.2.1,
      (hc x hx).trans h.2.2.2⟩⟩

end FluxLimitedChemotaxis
