/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.FieldBounds
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# Integrated reaction

The time equation at one point gives the total loss of stationary density
there. Separate continuity provides product measurability, so integration
in space also bounds the time integral of the spatial reaction rate.
-/

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

variable {χ v β ε σ θ δ T : ℝ} {Ψ : ℝ → ℝ} {u f c : ℝ → E → ℝ}

private lemma measurable_slices (h₁ : ∀ t, 0 ≤ t → Continuous (u t))
    (h₂ : ∀ t, 0 ≤ t → ∀ x, DifferentiableWithinAt ℝ (fun s ↦ u s x) (Ici 0) t)
    (T : ℝ) (D : Set E) :
    AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict D)) := by
  have he : (fun t : ℝ ↦ max t 0) =ᵐ[volume.restrict (Ioc 0 T)] id :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ max_eq_left ht.1.le
  have hm : Measurable (Function.uncurry fun t x ↦ u (max t 0) x) := by
    refine (measurable_uncurry_of_continuous_of_measurable (u := fun x t ↦ u (max t 0) x)
      (fun t ↦ h₁ _ (le_max_right _ _)) ?_).comp measurable_swap
    intro x
    have h : ContinuousOn (fun s ↦ u s x) (Ici 0) := fun t ht ↦
      (h₂ t ht x).continuousWithinAt
    exact (h.comp_continuous (f := fun t ↦ max t 0) (by fun_prop)
      (fun _ ↦ le_max_right _ _)).measurable
  apply hm.aestronglyMeasurable.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp he] with p hp
  exact congrArg (fun t ↦ u t p.2) hp

/-- On the product of `(0,T]` and a spatial set, a solution has almost
everywhere strongly measurable mobile density. -/
public lemma IsChemotaxisSolution.mobile_measurable (h : IsChemotaxisSolution ε σ Ψ u f c)
    (T : ℝ) (D : Set E) :
    AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict D)) :=
  measurable_slices (fun _ ht ↦ (h.2.2.1 _ ht).continuous) h.2.2.2.2.2.1 T D

/-- For a solution and `T ≥ 0`, the time integral of the reaction at each
point exists and equals the drop of the stationary density there. -/
public lemma IsChemotaxisSolution.reaction_point (h : IsChemotaxisSolution ε σ Ψ u f c)
    (ht : 0 ≤ T) (x : E) :
    IntegrableOn (fun s ↦ u s x * (ε * f s x)) (Ioc 0 T) ∧
    (∫ s in Ioc 0 T, u s x * (ε * f s x)) = f 0 x - f T x := by
  have hs : Icc 0 T ⊆ Ici (0 : ℝ) := fun _ h ↦ h.1
  have hu : ContinuousOn (fun s ↦ u s x) (Icc 0 T) :=
    fun t ht ↦ (h.2.2.2.2.2.1 _ ht.1 x).continuousWithinAt.mono hs
  have hf : ContinuousOn (fun s ↦ f s x) (Icc 0 T) :=
    fun t ht ↦ (h.2.2.2.2.2.2.1 _ ht.1 x).continuousWithinAt.mono hs
  have hc : ContinuousOn (fun s ↦ u s x * (ε * f s x)) (Icc 0 T) :=
    hu.mul (continuousOn_const.mul hf)
  refine ⟨hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  rw [← intervalIntegral.integral_of_le ht, ← neg_sub_neg (f T x) (f 0 x)]
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hf.neg _
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht]))
  intro t h₀
  have hr := (h.2.2.2.2.2.2.1 _ h₀.1.le x).hasDerivWithinAt.neg
  rw [h.2.2.2.2.2.2.2.2.1 _ h₀.1.le x, show -(-ε * u t x * f t x) =
    u t x * (ε * f t x) by ring] at hr
  exact hr.mono (fun _ hs ↦ h₀.1.le.trans (le_of_lt hs))

/-- For a solution with stationary initial data and nonnegative `ε, θ, T`,
the spatial reaction integral over any fixed set is time integrable on
`(0,T]` and its integral is at most `2πθ`. -/
public theorem IsChemotaxisSolution.reaction_bound (h : IsChemotaxisSolution ε σ Ψ u f c)
    (he : 0 ≤ ε) (hθ : 0 ≤ θ) (hf : IsInitialRho2 f θ δ) (ht : 0 ≤ T) (D : Set E) :
    IntegrableOn (fun s ↦ ∫ x in D, u s x * (ε * f s x)) (Ioc 0 T) ∧
    (∫ s in Ioc 0 T, ∫ x in D, u s x * (ε * f s x)) ≤ 2 * Real.pi * θ := by
  let R := fun s x ↦ u s x * (ε * f s x)
  have h₀ := h.source_integrable he hθ hf 0 le_rfl
  have hT := h.source_integrable he hθ hf T ht
  have hr (s : ℝ) (hs : 0 ≤ s) (x : E) : 0 ≤ R s x :=
    mul_nonneg (h.1 _ hs x) (mul_nonneg he (h.2.1 _ hs x))
  have hi : Integrable (Function.uncurry R)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict D)) := by
    have hm := measurable_slices (fun _ hs ↦ (h.2.2.2.1 _ hs).continuous) h.2.2.2.2.2.2.1 T D
    apply (integrable_prod_iff' ((h.mobile_measurable T D).mul
      (aestronglyMeasurable_const.mul hm))).mpr
    refine ⟨Eventually.of_forall fun x ↦ (h.reaction_point ht x).1, ?_⟩
    apply (h₀.sub hT).integrableOn.congr
    apply Eventually.of_forall
    intro x
    change f 0 x - f T x = ∫ s in Ioc 0 T, ‖R s x‖
    rw [← (h.reaction_point ht x).2]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      (Real.norm_of_nonneg (hr s hs.1.le x)).symm)
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  apply le_trans _ (setIntegral_le_integral (s := D) h₀ (Eventually.of_forall (h.2.1 0 le_rfl))
    |>.trans ?_)
  · apply integral_mono hi.integral_prod_right h₀.integrableOn
    intro x
    exact (h.reaction_point ht x).2.le.trans (sub_le_self _ (h.2.1 T ht x))
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * Real.pi * θ)).mp
  rw [ofReal_integral_eq_lintegral_ofReal h₀ (Eventually.of_forall (h.2.1 0 le_rfl))]
  exact hf.2.2.2.2

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
