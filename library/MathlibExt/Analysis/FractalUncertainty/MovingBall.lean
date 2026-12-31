/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.SquareMass
public import MathlibExt.Analysis.FractalUncertainty.LogPropagation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Propagation of square mass on moving balls

Pair translates of the function with its translate at the final point of a segment.
Cauchy--Schwarz controls all derivatives of the pairing by local square masses. The value
at the endpoint is itself a square mass, so the common square root cancels.
-/

open MeasureTheory Real Metric Filter Set
open scoped ComplexConjugate Topology

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private noncomputable def pathPair (μ : Measure E) (r : ℝ) (c v : E) (g u : E → ℂ) (t : ℝ) : ℂ :=
  ∫ z in closedBall (0 : E) r, conj (g (c + v + z)) * u (c + t • v + z) ∂μ

private lemma pathPair_deriv {g u w : E → ℂ} (hg : Continuous g) (hu : Continuous u)
    (hw : Continuous w) (c v : E) (r t : ℝ)
    (hd : ∀ y : E, ∀ s : ℝ, HasDerivAt (fun a : ℝ ↦ u (y + a • v)) (w (y + s • v)) s) :
    HasDerivAt (pathPair μ r c v g u) (pathPair μ r c v g w t) t := by
  let K := closedBall (0 : E) r
  let J := closedBall t 1
  let F := fun (s : ℝ) (z : E) ↦ conj (g (c + v + z)) * u (c + s • v + z)
  let G := fun (s : ℝ) (z : E) ↦ conj (g (c + v + z)) * w (c + s • v + z)
  have hF (s : ℝ) : Continuous (F s) := by unfold F; fun_prop
  have hG : Continuous (Function.uncurry G) := by unfold Function.uncurry G; fun_prop
  have hK : IsCompact K := isCompact_closedBall _ _
  have hJ : IsCompact J := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := (hJ.prod hK).exists_bound_of_continuousOn hG.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict K)
    (F := F) (F' := G) (bound := fun _ ↦ M) (s := J) (closedBall_mem_nhds t one_pos)
    (Eventually.of_forall fun s ↦ (hF s).aestronglyMeasurable)
    ((hF t).continuousOn.integrableOn_compact hK) ?_ ?_ (integrableOn_const hK.measure_lt_top.ne)
    (Eventually.of_forall fun z s _ ↦ ?_)).2
  · exact (show Continuous (G t) by unfold G; fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact fun s hs ↦ hM (s, z) ⟨hs, hz⟩
  simpa only [F, G, add_right_comm c z] using
    (hd (c + z) s).const_mul (conj (g (c + v + z)))

/-- Fix `A,δ > 0` and `0 < r ≤ 1`. There are `N` and `C > 0` for every ball radius `ρ`,
segment `c + t • v`, and continuous family of successive directional derivatives through
order `N+1`. Suppose on each such ball for `0 ≤ t ≤ 1` the order-`j` mass is at most
`B * jetWeight A j ^ 2` through that order, and the order-zero mass is at most `D` for
`0 ≤ t ≤ r`, with `B,D ≥ 0`. The endpoint mass is at most `2δ² B + C D`. -/
public theorem moving_ball_propagation (μ : Measure E) [μ.IsAddHaarMeasure]
    {A δ r : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (ρ : ℝ) (c v : E) (u : ℕ → E → ℂ) (B D : ℝ),
      0 ≤ B → 0 ≤ D → (∀ j, Continuous (u j)) →
      (∀ j ≤ N, ∀ y : E, ∀ t : ℝ, HasDerivAt (fun a : ℝ ↦ u j (y + a • v))
        (u (j + 1) (y + t • v)) t) →
      (∀ j ≤ N + 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ballTotal μ ρ (fun z ↦ ‖u j z‖ ^ 2) (c + t • v) ≤ B * jetWeight A j ^ 2) →
      (∀ t ∈ Icc (0 : ℝ) r, ballTotal μ ρ (fun z ↦ ‖u 0 z‖ ^ 2) (c + t • v) ≤ D) →
      ballTotal μ ρ (fun z ↦ ‖u 0 z‖ ^ 2) (c + v) ≤ 2 * δ ^ 2 * B + C * D := by
  obtain ⟨N, C, hC, h⟩ := log_propagation (E := ℂ) hA hδ hr hr'
  refine ⟨N, 2 * C ^ 2, by positivity, ?_⟩
  intro ρ c v u B D hB hD hu hd hb hi
  let T := ballTotal μ ρ (fun z ↦ ‖u 0 z‖ ^ 2) (c + v)
  have hT : 0 ≤ T := integral_nonneg (fun _ ↦ sq_nonneg _)
  rcases hT.eq_or_lt with ht | ht
  · change T ≤ _
    rw [← ht]
    positivity
  let f := fun j ↦ pathPair μ ρ c v (u 0) (u j)
  have hp := h (√T * √B) (√T * √D) (by positivity) (by positivity) f
    (fun j hj t _ ↦ pathPair_deriv (hu 0) (hu j) (hu _) c v ρ t (hd j hj))
  have hlim : ‖f 0 1‖ ≤ √T * √B * δ + C * (√T * √D) := by
    apply hp
    · intro j hj t ht'
      refine (ball_pairing_le (μ := μ) (hu 0) (hu j) ρ (c + v) (c + t • v)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((sqrt_le_sqrt (hb _ hj t ht')).trans_eq ?_) (by positivity)
      have hs := jetScale_pos j
      rw [sqrt_mul hB, sqrt_sq (by unfold jetWeight; positivity)]
    intro t ht'
    exact (ball_pairing_le (μ := μ) (hu 0) (hu 0) ρ (c + v) (c + t • v)).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hi t ht')) (sqrt_nonneg _))
  have he : f 0 1 = (T : ℂ) := by
    unfold f pathPair T
    rw [one_smul, ballTotal_eq]
    exact pairing_self _ (fun z ↦ u 0 (c + v + z))
  rw [he, Complex.norm_real, Real.norm_of_nonneg hT] at hlim
  have hle : √T ≤ √B * δ + C * √D := by
    apply le_of_mul_le_mul_left _ (sqrt_pos.mpr ht)
    rw [← sq, sq_sqrt hT]
    exact hlim.trans_eq (by ring)
  change T ≤ _
  rw [← sq_sqrt hT]
  refine (pow_le_pow_left₀ (sqrt_nonneg _) hle 2).trans (add_sq_le.trans_eq ?_)
  rw [mul_pow, mul_pow, sq_sqrt hB, sq_sqrt hD]
  ring

end FractalUncertainty
