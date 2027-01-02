/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.AdjointComparison
public import Domains.Biology.FluxLimitedChemotaxisHalftime.DiskWeight
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform local mass from the disk test

An exponential time factor compensates for drift, reaction and the truncation
error in the spatial disk test. Comparison of the bounded tests followed by
a limit at each endpoint gives a bound on the mass on smaller compact sets
throughout the time piece.
-/

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

variable {D K : Set E} {a b L N A d : ℝ} {ζ : E → ℝ}
  {u q : ℝ → E → ℝ} {V : ℝ → E → E}

/-- The coefficient bound for an evolution may be increased. -/
public lemma Evolution.enlarge (hu : Evolution D a b L u V q) (h : L ≤ N) :
    Evolution D a b N u V q := by
  refine ⟨hu.time, hu.space, hu.nonneg, ?_, hu.rate⟩
  intro t ht
  have c := hu.coeff t ht
  exact ⟨c.drift, c.reaction, fun x hx ↦ (c.speed x hx).trans h, fun x hx ↦ (c.loss x hx).trans h,
    c.trace.trans (mul_le_mul_of_nonneg_left h measureReal_nonneg)⟩

private lemma exp_weight (a b : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L) (hζ : Profile D L ζ)
    (hs : ∀ x ∉ D, ζ x = 0) :
    TestWeight D a b (Real.exp (A * b) * (1 + L)) ζ
      (fun t x ↦ Real.exp (A * t) * ζ x) (fun t x ↦ Real.exp (A * t) * A * ζ x) := by
  constructor
  · intro x
    fun_prop
  · exact fun _ _ ↦ contDiff_const.mul hζ.smooth
  · exact fun _ _ x hx ↦ by simp [hs x hx]
  · intro t ht x hx
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hA)
    have hp := hζ.nonneg x
    exact ⟨mul_nonneg (Real.exp_pos _).le hp, mul_le_mul he
      ((hζ.bound x hx).1.trans (le_add_of_nonneg_left zero_le_one)) hp (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_right (he.trans
        (le_mul_of_one_le_right (Real.exp_pos _).le (le_add_of_nonneg_right hL))) hp⟩
  · intro s _ x
    simpa using (((hasDerivAt_id' s).const_mul A).exp.mul_const (ζ x))
  · intro t _ x _
    have := hζ.nonneg x
    exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  · exact fun _ _ ↦ continuous_const.mul hζ.smooth.continuous

private lemma balance {G z w c i l g : ℝ} (hL : 0 ≤ L) (hg : 0 ≤ g)
    (hG : 0 ≤ G) (hz : 0 ≤ z) (hz' : z ≤ G) (hw : 0 ≤ w) (hc : c ≤ L)
    (hi : -(L * g) ≤ i) (h : 0 ≤ l - L * g + (A - L - L ^ 2) * w) :
    0 ≤ G * (A * w + l) + z * (i - c * w) - (G - z) * L ^ 2 * w := by
  have h₁ := mul_nonneg hG h
  have h₂ := mul_le_mul_of_nonneg_left hi hz
  have h₃ := mul_le_mul_of_nonneg_right hc (mul_nonneg hz hw)
  have h₄ := mul_nonneg (sub_nonneg.mpr hz') (add_nonneg (mul_nonneg hL hg) (mul_nonneg hL hw))
  have h₅ := mul_nonneg (mul_nonneg hz (sq_nonneg L)) hw
  linarith only [h₁, h₂, h₃, h₄, h₅]

private lemma exp_cap_comparison (hD : IsCompact D) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hζ : Profile D L ζ) (hs : ∀ x ∉ D, ζ x = 0) (hu : Evolution D a b L u V q)
    (h : ∀ x ∈ D, 0 ≤ Δ ζ x - L * ‖gradient ζ x‖ + (A - L - L ^ 2) * ζ x)
    {r : ℝ} (hr : 0 < r) :
    MonotoneOn (fun t ↦ ∫ x in D, capDensity r (u t x) * (Real.exp (A * t) * ζ x))
      (Icc a b) := by
  have hw := exp_weight a b hA hL hζ hs
  suffices MonotoneOn (fun t ↦ ∫ x in D, capDensity r (u t x) * (Real.exp (A * t) * ζ x) + 0)
      (Icc a b) by simpa using this
  apply cap_comparison (p := fun _ ↦ 0) (p' := fun _ ↦ 0) (e := fun _ _ ↦ 0)
    hD hL (by positivity : 0 ≤ Real.exp (A * b) * (1 + L)) hr hζ hs hu hw
    continuousOn_const (fun t _ ↦ hasDerivAt_const t 0) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ continuous_const) (by simp)
  intro t ht x hx
  have hc := hu.coeff t ht
  have hp := hu.nonneg t (Ioo_subset_Icc_self ht) x
  obtain ⟨hg, _, hd, _, hz⟩ := cap_bounds hr.le hp
  have hi := (abs_real_inner_le_norm (gradient ζ x) (V t x)).trans
    (mul_le_mul_of_nonneg_left (hc.speed x hx) (norm_nonneg _))
  rw [mul_comm _ L] at hi
  have hb := balance hL (norm_nonneg _) hg (mul_nonneg hp hd) hz (hζ.nonneg x)
    ((le_abs_self _).trans (hc.loss x hx)) (abs_le.mp hi).1 (h x hx)
  have he : Δ (fun y ↦ Real.exp (A * t) * ζ y) x = Real.exp (A * t) * Δ ζ x :=
    InnerProductSpace.laplacian_smul (Real.exp (A * t)) hζ.smooth.contDiffAt
  rw [he, gradient_const_mul _ (hζ.smooth.differentiable (by norm_num) x), real_inner_smul_left]
  linarith only [mul_nonneg (Real.exp_pos (A * t)).le hb]

/-- For a compact set, a nonnegative exponent and bound, a supported profile,
and an evolution with that bound on a time interval, the weighted mass with
exponential time factor is nondecreasing if the displayed spatial inequality
holds on the set. No time integrability of the original density is assumed. -/
public theorem exp_mass_monotone (hD : IsCompact D) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hζ : Profile D L ζ) (hs : ∀ x ∉ D, ζ x = 0) (hu : Evolution D a b L u V q)
    (h : ∀ x ∈ D, 0 ≤ Δ ζ x - L * ‖gradient ζ x‖ + (A - L - L ^ 2) * ζ x) :
    MonotoneOn (fun t ↦ ∫ x in D, u t x * (Real.exp (A * t) * ζ x)) (Icc a b) := by
  intro s hs' t ht hst
  have hl (v) (hv : v ∈ Icc a b) := cap_integral_limit hD (hu.space v hv).continuous
    (hu.nonneg v hv) (continuous_const.mul hζ.smooth.continuous (f := fun _ ↦ Real.exp (A * v)))
  apply le_of_tendsto_of_tendsto (hl s hs') (hl t ht)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact exp_cap_comparison hD hA hL hζ hs hu h hr hs' ht hst

/-- Uniform mass bound on any compact subset of the open disk of positive radius
`d` for an evolution on the closed disk throughout the time interval. -/
public theorem local_mass_bound (hd : 0 < d) (hK : IsCompact K)
    (hsub : K ⊆ Metric.ball (0 : E) d)
    (hu : Evolution (Metric.closedBall 0 d) a b L u V q) :
    ∃ B : ℝ, ∀ s ∈ Icc a b, (∫ x in K, u s x) ≤ B := by
  let D := Metric.closedBall (0 : E) d
  have hD : IsCompact D := isCompact_closedBall _ _
  obtain ⟨N, hN, hL, hp⟩ := exists_profile hD (diskWeight_smooth d) (diskWeight_nonneg d) L
  let A := 30 / d ^ 2 + 6 * N ^ 2 + N + N ^ 2
  have hA : 0 ≤ A := by unfold A; positivity
  have hi := exp_mass_monotone hD hA hN hp (diskWeight_support hd.le) (hu.enlarge hL)
    (fun x _ ↦ by
      rw [show A - N - N ^ 2 = 30 / d ^ 2 + 6 * N ^ 2 by unfold A; ring]
      exact diskWeight_inequality hd N x)
  obtain ⟨c, hc, hmin⟩ := hK.exists_forall_le' (diskWeight_smooth d).continuous.continuousOn
    (fun x hx ↦ diskWeight_pos (hsub hx))
  let w t x := Real.exp (A * t) * diskWeight d x
  refine ⟨(∫ x in D, u b x * w b x) / (Real.exp (A * a) * c), ?_⟩
  intro t ht
  rw [le_div_iff₀ (by positivity : 0 < Real.exp (A * a) * c), ← integral_mul_const]
  have hf := (hu.space t ht).continuous
  have hg : Continuous (fun x ↦ u t x * w t x) :=
    hf.mul (continuous_const.mul (diskWeight_smooth d).continuous)
  apply le_trans _ (hi ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2)
  apply le_trans _ (setIntegral_mono_set (hg.continuousOn.integrableOn_compact hD)
    (Eventually.of_forall (fun x ↦ mul_nonneg (hu.nonneg t ht x)
      (mul_nonneg (Real.exp_pos _).le (diskWeight_nonneg _ _))))
    (Eventually.of_forall (fun _ hx ↦ Metric.ball_subset_closedBall (hsub hx))))
  apply setIntegral_mono_on ((hf.mul continuous_const).continuousOn.integrableOn_compact hK)
    (hg.continuousOn.integrableOn_compact hK) hK.measurableSet
  intro x hx
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1 hA)) (hmin x hx) hc.le
    (Real.exp_pos _).le) (hu.nonneg t ht x)

end FluxLimitedChemotaxis
