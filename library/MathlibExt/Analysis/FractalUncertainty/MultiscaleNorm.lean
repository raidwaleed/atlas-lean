/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.Multiscale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The multiscale estimate in `L²`

Recover the operator norm estimate from the bound on masses of inverse Fourier integrals.
The cube is allowed to be zero dimensional.
-/

open MeasureTheory FourierTransform Set Metric Real

namespace FractalUncertainty

variable {d : ℕ} {p ν κ : ℝ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp ℂ 2 (volume : Measure V)

private lemma cube_norm {r : ℝ} (hr : 0 ≤ r) {x : V} (hx : ∀ i, x i ∈ Icc (-r) r) :
    ‖x‖ ≤ √(d : ℝ) * r := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    mul_pow, sq_sqrt (Nat.cast_nonneg d)]
  refine (Finset.sum_le_card_nsmul _ _ (r ^ 2) (fun i _ ↦ ?_)).trans_eq (by simp)
  exact sq_le_sq.mpr ((abs_le.mpr (hx i)).trans (le_abs_self _))

private lemma ae_mass {α : Type} [MeasurableSpace α] {μ : Measure α} {f g : α → ℂ}
    (h : f =ᵐ[μ] g) : mass μ f = mass μ g := by
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- Suppose `0 < p,κ ≤ 1`, `2p ≤ ν`, and `UniformLoss` holds with loss `κ` and radius
factor `√d + 1`. For every `h > 0`, take measurable `X ⊆ [-1,1]^d` with `ν`-ball holes on
`(h,1)` and measurable `Y ⊆ [-1/h,1/h]^d` with `ν`-line holes on `(1,1/h)`. If the Fourier
transform of an `L²` input vanishes a.e. off `Y`, its norm on `X` is at most `C h^β` times
its total norm, with positive `C,β` independent of `h`, the sets and the input. -/
public theorem multiscale_norm (hl : UniformLoss V p (√(d : ℝ) + 1) κ) (hp : 0 < p)
    (hp' : p ≤ 1) (hpν : 2 * p ≤ ν) (hk : 0 < κ) (hk' : κ ≤ 1) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ (h : ℝ) (X Y : Set V),
      MeasurableSet X → MeasurableSet Y → 0 < h →
      (∀ x ∈ X, ∀ i, x i ∈ Icc (-1 : ℝ) 1) →
      (∀ y, ∀ r ∈ Ioo h 1, ∃ x ∈ closedBall y (r / 2), closedBall x (ν * r) ∩ X = ∅) →
      (∀ y ∈ Y, ∀ i, y i ∈ Icc (-h⁻¹) h⁻¹) →
      (∀ l ∈ Ioo (1 : ℝ) h⁻¹, ∀ a b : V, dist a b = l →
        ∃ z ∈ segment ℝ a b, closedBall z (ν * l) ∩ Y = ∅) →
      ∀ f : L², (𝓕 f : L²) =ᵐ[volume.restrict Yᶜ] 0 →
        (eLpNorm (X.indicator f) 2).toReal ≤ C * h ^ β * ‖f‖ := by
  obtain ⟨b, hb, h⟩ := multiscale_mass hl hp hp' hpν hk hk'
  refine ⟨b / 2, 2 ^ (b / 2), half_pos hb, by positivity, ?_⟩
  intro t X Y hX hY ht hx hpX hy hpY f hf
  have hxb : Bornology.IsBounded X := by
    refine (isBounded_closedBall (x := (0 : V)) (r := √(d : ℝ) * 1)).subset ?_
    intro x hxx
    exact mem_closedBall_zero_iff.mpr (cube_norm zero_le_one (hx x hxx))
  have hyr (y : V) (hyy : y ∈ Y) : ‖y‖ ≤ √(d : ℝ) / t := by
    rw [div_eq_mul_inv]
    exact cube_norm (by positivity) (hy y hyy)
  have hyb : Bornology.IsBounded Y := by
    refine (isBounded_closedBall (x := (0 : V)) (r := √(d : ℝ) / t)).subset ?_
    exact fun y hyy ↦ mem_closedBall_zero_iff.mpr (hyr y hyy)
  obtain ⟨F, hF, hs, he⟩ := exists_spectrum f hY hyb hf
  have h₀ := h t ht X Y hX hxb hpX hyr hpY F hF hs
  have hi := (Lp.memLp f).indicator hX.nullMeasurableSet
  have he' : X.indicator (𝓕⁻ F) =ᵐ[volume] X.indicator f := he.indicator
  rw [ae_mass he', ae_mass he, mass_Lp, ← norm_toLp_sq hi, Lp.norm_toLp] at h₀
  apply (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mp
  rw [← mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.le, mul_pow,
    ← rpow_mul_natCast (by positivity : 0 ≤ 2 * t), Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
  exact h₀

end FractalUncertainty
