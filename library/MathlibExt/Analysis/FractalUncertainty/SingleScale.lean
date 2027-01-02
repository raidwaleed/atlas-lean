/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.Multiscale
public import MathlibExt.Analysis.FractalUncertainty.WindowBounds
import MathlibExt.Analysis.FractalUncertainty.SpectralObservation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform loss of mass from damping windows

First compare three quantities at each frequency center: the local spectral mass, the cost
of the full input, and the cost of its restriction to the physical holes. Only these three
quantities are integrated in the center. No joint regularity of the windows is required.
-/

open MeasureTheory FourierTransform Real Metric Set Filter

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p D b c H A ε L : ℝ} {P : E → ℝ}
  {S V W : Set E} {F G : E → ℂ}

/-- Uniform damping data at porosity `p` and radius factor `D`. The lower-bound radius
`0 < b ≤ 1`, decay rate `c > 0`, and continuous bounded square-integrable majorant are
common to all sets of radius `D*H` with `p`-line holes at lengths strictly between `1`
and `H`, for every `H > 1`. -/
public abbrev UniformDamping (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (p D : ℝ) : Prop :=
  ∃ (b c L : ℝ) (P : E → ℝ), 0 < b ∧ b ≤ 1 ∧ 0 < c ∧ Continuous P ∧ (∀ ξ, |P ξ| ≤ L) ∧
    Integrable (fun ξ ↦ P ξ ^ 2) ∧ ∀ H : ℝ, 1 < H → ∀ Z : Set E, (∀ z ∈ Z, ‖z‖ ≤ D * H) →
    (∀ l ∈ Ioo (1 : ℝ) H, ∀ x y : E, dist x y = l →
      ∃ z ∈ segment ℝ x y, closedBall z (p * l) ∩ Z = ∅) →
    ∃ m : E → ℂ, DampingWindow p b c P Z m

local notation "L²" => Lp ℂ 2 (volume : Measure E)

private lemma observed_window {Z : Set E} {m : E → ℂ} (hw : DampingWindow p b c P Z m)
    (hP : Continuous P) (hl : ∀ ξ, |P ξ| ≤ L) (hF : Spectrum F) (hG : MemLp G 2)
    (he : W.indicator (𝓕⁻ F) =ᵐ[volume] (𝓕⁻ (hG.toLp G) : L²))
    (hmargin : ∀ x ∈ V, ∀ z, dist x z ≤ p / 2 → z ∈ W) (a : E) :
    mass volume (V.indicator (𝓕⁻ (fun ξ ↦ m ξ * F (ξ + a)))) ≤ windowCost P G a := by
  let g := 𝓕⁻ (fun ξ ↦ m ξ * G (ξ + a))
  obtain ⟨hg, hb⟩ := hw.unrestricted hP hl hG a
  have eq : V.indicator (𝓕⁻ (fun ξ ↦ m ξ * F (ξ + a))) = V.indicator g := by
    refine indicator_congr fun x hx ↦ local_window hw.continuous hw.integrable hw.mem hw.short
      hF.mem hG (inverse_ae hF.integrable hF.mem) he a x ?_
    exact fun y hy ↦ (indicator_of_mem (hmargin x hx y hy) _).symm
  rw [eq]
  exact (mass_indicator_le hg V).trans hb

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma translated_holes (hs : ∀ l ∈ Ioo (1 : ℝ) H, ∀ x y : E, dist x y = l →
    ∃ z ∈ segment ℝ x y, closedBall z (p * l) ∩ S = ∅) (a : E) :
    ∀ l ∈ Ioo (1 : ℝ) H, ∀ x y : E, dist x y = l →
      ∃ z ∈ segment ℝ x y, closedBall z (p * l) ∩ {ξ | ξ + a ∈ S} = ∅ := by
  intro l h x y hxy
  obtain ⟨w, hw, hd⟩ := hs l h (a + x) (a + y) (by rwa [dist_add_left])
  rw [← segment_translate_image] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  refine ⟨z, hz, eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro ξ ⟨hξ, hS⟩
  have hw : a + ξ ∈ closedBall (a + z) (p * l) ∩ S :=
    ⟨by simpa only [mem_closedBall, dist_add_left] using hξ, by rw [add_comm]; exact hS⟩
  rw [hd] at hw
  exact hw

private lemma integrated_loss (hF : MemLp F 2) (hG : MemLp G 2)
    (hP : Integrable (fun ξ ↦ P ξ ^ 2)) {C : ℝ}
    (h : ∀ a, ballTotal volume b (fun ξ ↦ ‖F ξ‖ ^ 2) a ≤
      16 * (ε * windowCost P F a + C * windowCost P G a)) :
    volume.real (closedBall (0 : E) b) * mass volume F ≤
      16 * (ε * ((∫ ξ, P ξ ^ 2) * mass volume F) + C * ((∫ ξ, P ξ ^ 2) * mass volume G)) := by
  obtain ⟨i, e⟩ := integral_ballTotal hF.norm.integrable_sq b
  obtain ⟨iF, eF⟩ := integral_windowCost hP hF
  obtain ⟨iG, eG⟩ := integral_windowCost hP hG
  have hi := integral_mono i (((iF.const_mul ε).add (iG.const_mul C)).const_mul 16) h
  simp only [Pi.add_apply] at hi
  rw [e, integral_const_mul, integral_add (iF.const_mul _) (iG.const_mul _),
    integral_const_mul, integral_const_mul, eF, eG] at hi
  exact hi

private lemma absorb_cost {u v e m C : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 ≤ e)
    (hm : 0 < m) (hC : 0 < C) (hε : ε = m / (32 * (e + 1)))
    (h : m * u ≤ 16 * (ε * (e * u) + C * (e * v))) :
    min 1 (ε / C) * u ≤ v := by
  have ha : 32 * ε * (e + 1) = m := by rw [hε]; field_simp
  have he' : 0 < ε := by rw [hε]; positivity
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hu).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  apply le_of_mul_le_mul_left _ (show 0 < 16 * (e + 1) by positivity)
  rw [← ha] at h
  linarith [mul_nonneg he'.le hu, mul_nonneg hC.le hv]

/-- For `0 < p ≤ 1`, uniform damping at radius factor `2*D+1` yields a single loss
`0 < κ ≤ 1` at radius factor `D`, for every resolution and every pair of measurable
observation sets with the holes and margin in `UniformLoss`. -/
public theorem uniformLoss_of_damping (hp : 0 < p) (hp' : p ≤ 1)
    (hw : UniformDamping E p (2 * D + 1)) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ UniformLoss E p D κ := by
  obtain ⟨b, c, L, P, hb, hb', hc, hP, hl, hi, hd⟩ := hw
  obtain ⟨A, hA, ha⟩ := exists_jetWeight_bound hc
  let e := ∫ ξ, P ξ ^ 2
  let m := volume.real (closedBall (0 : E) b)
  have he : 0 ≤ e := integral_nonneg fun _ ↦ sq_nonneg _
  have hm : 0 < m := ENNReal.toReal_pos (measure_closedBall_pos volume _ hb).ne'
    measure_closedBall_lt_top.ne
  let ε := m / (32 * (e + 1))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨C, hC, hobs⟩ := spectral_observation E hA hp hp' hε
  refine ⟨min 1 (ε / C), by positivity, min_le_left _ _, ?_⟩
  intro H hH S hS hs V W hV hW holes margin F hF hsub
  let g := W.indicator (𝓕⁻ F)
  have hg : MemLp g 2 := hF.inverse_mem.indicator hW.nullMeasurableSet
  let G : L² := 𝓕 (hg.toLp g)
  have heq : g =ᵐ[volume] (𝓕⁻ ((Lp.memLp G).toLp G) : L²) := by
    rw [Lp.toLp_coeFn, show G = 𝓕 (hg.toLp g) from rfl, fourierInv_fourier_eq]
    exact hg.coeFn_toLp.symm
  have hmass : mass volume G = mass volume g := by
    rw [mass_Lp, ← norm_toLp_sq hg, show G = 𝓕 (hg.toLp g) from rfl, Lp.norm_fourier_eq]
  rw [hF.mass_inverse, ← hmass]
  refine absorb_cost (mass_nonneg _ _) (mass_nonneg _ _) he hm hC rfl
    (integrated_loss hF.mem (Lp.memLp G) hi ?_)
  intro a
  by_cases hR : ‖a‖ ≤ D * H + b
  · let Z := {ξ | ξ + a ∈ S}
    have hZ (ξ) (hξ : ξ ∈ Z) : ‖ξ‖ ≤ (2 * D + 1) * H := by
      have hz := hS (ξ + a) hξ
      linarith [norm_sub_le (ξ + a) a, show ‖ξ + a - a‖ = ‖ξ‖ by simp]
    obtain ⟨w, hw⟩ := hd H hH Z hZ (translated_holes hs a)
    have hf : Spectrum (fun ξ ↦ F (ξ + a)) :=
      ⟨hF.compact.comp_homeomorph (Homeomorph.addRight a),
        hF.mem.comp_measurePreserving (measurePreserving_add_right volume a)⟩
    have hcost : 0 ≤ windowCost P F a := integral_nonneg fun _ ↦ by positivity
    have h1 := hobs V hV holes _ _ hcost (hf.mul_continuous hw.continuous)
      (hw.moments hc hP hl hF.mem a (fun _ h ↦ hsub h) ha)
    have h2 := observed_window hw hP hl hF (Lp.memLp G) heq margin a
    exact (hw.retained hF.mem hl a).trans (mul_le_mul_of_nonneg_left
      (h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hC.le))) (by norm_num))
  have hzero : ballTotal volume b (fun ξ ↦ ‖F ξ‖ ^ 2) a = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro ξ hξ
    have hz : F ξ = 0 := by
      by_contra h
      have hdist := mem_closedBall.mp hξ
      rw [dist_comm, dist_eq_norm] at hdist
      exact hR (by linarith [hS ξ (hsub h), norm_add_le (a - ξ) ξ,
        show ‖a - ξ + ξ‖ = ‖a‖ by simp])
    simp [hz]
  rw [hzero]
  have hcost (f : E → ℂ) : 0 ≤ windowCost P f a := integral_nonneg fun _ ↦ by positivity
  have := hcost F
  have := hcost G
  positivity

end FractalUncertainty
