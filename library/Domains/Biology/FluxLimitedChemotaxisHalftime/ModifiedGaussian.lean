/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.DeficitTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A compactly supported kernel for bounded drift

At positive age `a` and speed `v`, narrow the planar Gaussian and attenuate
its height. When `v √a ≤ 1`, the age derivative is at most the spatial
Laplacian plus the directional derivative along any velocity of norm at
most `v`. The twice continuously differentiable deficit cutoff preserves
this inequality and bounds the support independently of age at fixed speed.
-/

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

/-- Half of the maximal kernel age used at speed `v > 0`. -/
@[expose] public noncomputable def halfAge (v : ℝ) : ℝ := 1 / (2 * v ^ 2)

/-- Modified planar Gaussian at speed `v`, age `a` and displacement `z`. -/
@[expose] public noncomputable def modifiedGaussian (v a : ℝ) (z : E) : ℝ :=
  Real.exp (-4 * (v * √a) - (1 + v * √a) * ‖z‖ ^ 2 / (4 * a)) / (4 * Real.pi * a)

/-- Coefficient of the lower bound for the modified Gaussian on the later age interval. -/
@[expose] public noncomputable def kernelFloor : ℝ :=
  Real.exp (-4 - 129 ^ 2) / (4 * Real.pi)

/-- Compact kernel obtained by smoothing the positive part of the modified Gaussian
at threshold `kernelFloor * v² / 2`. -/
@[expose] public noncomputable def mixingKernel (v a : ℝ) (z : E) : ℝ :=
  deficit (kernelFloor * v ^ 2 / 2) (modifiedGaussian v a z)

variable {v a : ℝ}

/-- The lower bound coefficient is positive. -/
public lemma kernelFloor_pos : 0 < kernelFloor := by
  unfold kernelFloor
  positivity

/-- A positive speed gives a positive half age. -/
public lemma halfAge_pos (hv : 0 < v) : 0 < halfAge v := by
  unfold halfAge
  positivity

/-- At positive speeds and ages through twice the half age, `v √a` belongs to `[0,1]`. -/
public lemma speed_sqrt_mem (hv : 0 < v) (ha : 0 < a) (ht : a ≤ 2 * halfAge v) :
    v * √a ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  have h : a * v ^ 2 ≤ 1 := by
    unfold halfAge at ht
    field_simp at ht
    linarith
  have hs : (v * √a) ^ 2 ≤ 1 := by rw [mul_pow, Real.sq_sqrt ha.le, mul_comm]; exact h
  nlinarith

/-- The modified Gaussian is positive at positive ages. -/
public lemma modifiedGaussian_pos (v : ℝ) (ha : 0 < a) (z : E) :
    0 < modifiedGaussian v a z := by
  unfold modifiedGaussian
  positivity

private lemma smooth_gaussian (v a : ℝ) : ContDiff ℝ 2 (modifiedGaussian v a) := by
  have h : ContDiff ℝ 2 (fun z : E ↦ ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  unfold modifiedGaussian
  fun_prop (disch := positivity)

private lemma age_deriv (v : ℝ) (ha : 0 < a) (z : E) :
    HasDerivAt (fun s ↦ modifiedGaussian v s z)
      (modifiedGaussian v a z / a *
        (-1 - 2 * (v * √a) + (1 + v * √a / 2) * ‖z‖ ^ 2 / (4 * a))) a := by
  have hp := Real.sqrt_pos.mpr ha
  have hi := hasDerivAt_id' a
  have hw : HasDerivAt (fun t ↦ v * √t) (v * √a / (2 * a)) a := by
    convert (hi.sqrt ha.ne').const_mul v using 1
    field_simp
    rw [Real.sq_sqrt ha.le]
  have hn := (((hw.const_add 1).mul_const (‖z‖ ^ 2)).fun_div (hi.const_mul 4)
    (by positivity))
  have he := ((hw.const_mul (-4)).fun_sub hn).exp
  unfold modifiedGaussian
  convert he.fun_div (hi.const_mul (4 * Real.pi)) (by positivity) using 1
  field_simp
  ring

private lemma gaussian_spatial (hv : 0 < v) (ha : 0 < a) (z : E) :
    let p := 1 + v * √a
    let J := modifiedGaussian v a z
    ‖gradient (modifiedGaussian v a) z‖ = J * p * ‖z‖ / (2 * a) ∧
    Δ (modifiedGaussian v a) z = J / a * (-p + p ^ 2 * ‖z‖ ^ 2 / (4 * a)) := by
  intro p J
  let F (s : ℝ) := Real.exp (-4 * (v * √a) - p * s / (4 * a)) / (4 * Real.pi * a)
  let c := -p / (4 * a)
  have hd (s : ℝ) : HasDerivAt F (c * F s) s := by
    have h := (((hasDerivAt_id' s).const_mul p).div_const (4 * a)).const_sub (-4 * (v * √a))
    unfold F c
    convert h.exp.div_const (4 * Real.pi * a) using 1
    ring
  have hd' (s : ℝ) : HasDerivAt (fun y ↦ c * F y) (c * (c * F s)) s := (hd s).const_mul c
  have h : HasGradientAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • z) z := by
    simpa only [real_inner_self_eq_norm_sq] using hasGradientAt_inner_self z
  have hg := HasDerivAt.comp_hasGradientAt h (hd _)
  have hl := plane_laplacian_comp (H := F) (H' := fun y ↦ c * F y)
    (H'' := fun y ↦ c * (c * F y)) (contDiff_norm_sq ℝ) (smooth_gaussian v a)
    (fun _ ↦ hd _) (fun _ ↦ hd' _) z
  have hc : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (by unfold p; positivity)) (by positivity)
  have hp : 0 < F (‖z‖ ^ 2) := modifiedGaussian_pos v ha z
  change ‖gradient (fun y : E ↦ F (‖y‖ ^ 2)) z‖ = F (‖z‖ ^ 2) * p * ‖z‖ / (2 * a) ∧
    Δ (fun y : E ↦ F (‖y‖ ^ 2)) z = F (‖z‖ ^ 2) / a * (-p + p ^ 2 * ‖z‖ ^ 2 / (4 * a))
  constructor
  · rw [hg.gradient, norm_smul, Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hc hp.le),
      norm_smul]
    norm_num [c]
    ring
  rw [hl, MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple.laplacian_norm_sq,
    h.gradient, norm_smul]
  norm_num [c]
  ring

private lemma dimensionless (w r : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    -1 - 2 * w + (1 + w / 2) * r ^ 2 / 4 ≤
      -(1 + w) + (1 + w) ^ 2 * r ^ 2 / 4 - w * (1 + w) * r / 2 := by
  have h : 0 ≤ 1 - r + 3 * r ^ 2 / 8 := by linarith only [sq_nonneg (3 * r - 4)]
  linarith only [mul_nonneg hw.1 h, mul_nonneg (sq_nonneg w) (sq_nonneg r),
    mul_nonneg (mul_nonneg hw.1 (sub_nonneg.mpr hw.2)) hr]

private lemma gaussian_drift (hv : 0 < v) (ha : 0 < a) (ht : a ≤ 2 * halfAge v)
    (z V : E) (hV : ‖V‖ ≤ v) :
    deriv (fun s ↦ modifiedGaussian v s z) a ≤
      Δ (modifiedGaussian v a) z + inner ℝ (gradient (modifiedGaussian v a) z) V := by
  have hi := (abs_real_inner_le_norm (gradient (modifiedGaussian v a) z) V).trans
    (mul_le_mul_of_nonneg_left hV (norm_nonneg _))
  obtain ⟨hg, hl⟩ := gaussian_spatial hv ha z
  rw [hg] at hi
  rw [(age_deriv v ha z).deriv, hl]
  have h := dimensionless (v * √a) (‖z‖ / √a) (speed_sqrt_mem hv ha ht) (by positivity)
  have hs : v * √a * (1 + v * √a) * (‖z‖ / √a) = v * (1 + v * √a) * ‖z‖ := by
    have := Real.sqrt_pos.mpr ha
    field_simp
  rw [div_pow, Real.sq_sqrt ha.le, hs] at h
  have hd := mul_le_mul_of_nonneg_left h (div_pos (modifiedGaussian_pos v ha z) ha).le
  have hlower := (abs_le.mp hi).1
  simp only [div_eq_mul_inv, mul_inv_rev] at hd hlower ⊢
  linarith only [hd, hlower]

private lemma threshold_pos (hv : 0 < v) : 0 < kernelFloor * v ^ 2 / 2 :=
  half_pos (mul_pos kernelFloor_pos (by positivity))

/-- Joint twice continuous differentiability of the compact kernel at any
positive age and positive speed, in the age and displacement variables. -/
public lemma mixingKernel_smooth (hv : 0 < v) (z : ℝ × E) (hz : 0 < z.1) :
    ContDiffAt ℝ 2 (Function.uncurry (mixingKernel v)) z := by
  apply (deficit_smooth (threshold_pos hv)).contDiffAt.comp z
    (f := Function.uncurry (modifiedGaussian v))
  have h₁ : ContDiffAt ℝ 2 (fun y : ℝ × E ↦ √y.1) z :=
    contDiffAt_fst.sqrt hz.ne'
  have h₂ : ContDiffAt ℝ 2 (fun y : ℝ × E ↦ ‖y.2‖ ^ 2) z := contDiffAt_snd.norm_sq ℝ
  change ContDiffAt ℝ 2 (fun y : ℝ × E ↦ modifiedGaussian v y.1 y.2) z
  unfold modifiedGaussian
  fun_prop (disch := positivity)

/-- The age derivative of the compact kernel is bounded above by its Laplacian
plus drift of norm at most `v` for positive speed and positive ages through
twice the half age. -/
public lemma mixingKernel_drift (hv : 0 < v) (ha : 0 < a) (ht : a ≤ 2 * halfAge v)
    (z V : E) (hV : ‖V‖ ≤ v) :
    deriv (fun s ↦ mixingKernel v s z) a ≤
      Δ (mixingKernel v a) z + inner ℝ (gradient (mixingKernel v a) z) V := by
  have hb := threshold_pos hv
  have hd := (deficit_deriv hb _).comp a (age_deriv v ha z)
  apply le_trans _ (deficit_drift hb (smooth_gaussian v a) z V)
  change deriv (deficit _ ∘ fun s ↦ modifiedGaussian v s z) a ≤ _
  rw [hd.deriv, ← (age_deriv v ha z).deriv]
  exact mul_le_mul_of_nonneg_left (gaussian_drift hv ha ht z V hV) (deficitSlope_mem hb _).1

/-- For positive speed and age, the compact kernel is between zero and the
modified Gaussian. -/
public lemma mixingKernel_bounds (hv : 0 < v) (ha : 0 < a) (z : E) :
    mixingKernel v a z ∈ Icc (0 : ℝ) (modifiedGaussian v a z) := by
  obtain ⟨h₀, h₁, _⟩ := deficit_bounds (threshold_pos hv) (modifiedGaussian v a z)
  exact ⟨h₀, h₁.trans (max_eq_left (modifiedGaussian_pos v ha z).le).le⟩

private lemma gaussian_decay (hv : 0 < v) (ha : 0 < a) (z : E) :
    modifiedGaussian v a z * ‖z‖ ^ 2 ≤ 1 := by
  let r := ‖z‖ ^ 2 / (4 * a)
  let w := v * √a
  have hr : 0 ≤ r := by unfold r; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have h : Real.exp (-4 * w - (1 + w) * r) ≤ Real.exp (-r) :=
    Real.exp_le_exp.mpr (by linarith only [hw, mul_nonneg hw hr])
  have hπ : Real.exp (-1) ≤ Real.pi := by
    linarith only [Real.two_le_pi, Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
  have he := ((mul_le_mul_of_nonneg_left h hr).trans
    (Real.mul_exp_neg_le_exp_neg_one r)).trans hπ
  calc
    _ = r * Real.exp (-4 * w - (1 + w) * r) / Real.pi := by
      unfold r w modifiedGaussian
      rw [mul_div_assoc]
      ring
    _ ≤ 1 := (div_le_one Real.pi_pos).mpr he

/-- For positive speed and age the kernel vanishes whenever the squared
displacement is at least the reciprocal of the threshold. -/
public lemma mixingKernel_zero (hv : 0 < v) (ha : 0 < a) {z : E}
    (hz : 1 ≤ kernelFloor * v ^ 2 / 2 * ‖z‖ ^ 2) : mixingKernel v a z = 0 := by
  have hp : 0 < ‖z‖ ^ 2 := by
    by_contra! h
    linarith only [hz, mul_nonpos_of_nonneg_of_nonpos (threshold_pos hv).le h]
  exact ite_eq_left (le_of_mul_le_mul_right ((gaussian_decay hv ha z).trans hz) hp)

private lemma gaussian_floor (hv : 0 < v) (ha : halfAge v ≤ a) (ht : a ≤ 2 * halfAge v)
    {z : E} (hz : ‖z‖ ≤ 129 / v) : kernelFloor * v ^ 2 ≤ modifiedGaussian v a z := by
  have hp := (halfAge_pos hv).trans_le ha
  have hw := speed_sqrt_mem hv hp ht
  have h1 : 1 ≤ 2 * a * v ^ 2 := by
    unfold halfAge at ha
    field_simp at ha
    linarith
  have h2 : a * v ^ 2 ≤ 1 := by
    unfold halfAge at ht
    field_simp at ht
    linarith
  have h3 : ‖z‖ ^ 2 ≤ 129 ^ 2 * (2 * a) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans
    rw [div_pow]
    field_simp
    linarith only [h1]
  have h4 : (1 + v * √a) * ‖z‖ ^ 2 / (4 * a) ≤ 129 ^ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 4 * a)]
    linarith only [h3, mul_le_mul_of_nonneg_right hw.2 (sq_nonneg ‖z‖)]
  have h5 : -4 - (129 : ℝ) ^ 2 ≤ -4 * (v * √a) - (1 + v * √a) * ‖z‖ ^ 2 / (4 * a) := by
    linarith only [hw.2, h4]
  unfold modifiedGaussian kernelFloor
  apply le_trans _ (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h5) (by positivity))
  field_simp
  linarith only [h2]

/-- On the later half of the age range at positive speed, the compact kernel is
at least `kernelFloor * v² / 8` within distance `129 / v` of the origin. -/
public lemma mixingKernel_floor (hv : 0 < v) (ha : halfAge v ≤ a) (ht : a ≤ 2 * halfAge v)
    {z : E} (hz : ‖z‖ ≤ 129 / v) : kernelFloor * v ^ 2 / 8 ≤ mixingKernel v a z := by
  have h := gaussian_floor hv ha ht hz
  have hp := modifiedGaussian_pos v ((halfAge_pos hv).trans_le ha) z
  have hq : kernelFloor * v ^ 2 / 2 < modifiedGaussian v a z := by linarith
  rw [mixingKernel, deficit, ite_eq_right hq.not_ge]
  apply le_trans (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 8))
  rw [le_div_iff₀ (by positivity : 0 < modifiedGaussian v a z ^ 2)]
  apply le_trans _ (pow_le_pow_left₀ (by positivity : 0 ≤ modifiedGaussian v a z / 2)
    (by linarith) 3)
  exact le_of_eq (by ring)

end FluxLimitedChemotaxis
