/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.BalancedShell
public import Mathlib.Analysis.Convex.Segment
import MathlibExt.Analysis.FractalUncertainty.IntervalGaps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Line moments near a porous set

An interval of length at most `K * H` can be tested on an initial segment of length
`l / (2 * K)`. This leaves room at both endpoints of the open range of admissible scales.
-/

open MeasureTheory Set Metric

namespace FractalUncertainty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p K H s : ℝ} {Z : Set E} {θ : E}

private lemma dist_line (hθ : ‖θ‖ = 1) (x y : ℝ) :
    dist (x • θ) (y • θ) = |x - y| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hθ, mul_one]

private lemma gap_on_line (hp : 0 < p) (hp' : p ≤ 1) (hK : 1 ≤ K) (hs : 1 ≤ s)
    (hZ : ∀ r ∈ Ioo (1 : ℝ) H, ∀ a b : E, dist a b = r →
      ∃ z ∈ segment ℝ a b, closedBall z (p * r) ∩ Z = ∅)
    (hθ : ‖θ‖ = 1) {S : Set ℝ} (hS : ∀ t ∈ S, ∃ z ∈ Z, dist (t • θ) z ≤ s)
    (x l : ℝ) (hl : s / (p / (4 * K)) < l) (hl' : l ≤ K * H) :
    ∃ z ∈ Icc 0 l, ∀ y ∈ S, p / (4 * K) * l ≤ |y - (x + z)| := by
  have hK0 : 0 < K := by linarith
  have hμ : 0 < p / (4 * K) := by positivity
  have hsl := (div_lt_iff₀ hμ).mp hl
  have hl0 : 0 < l := (div_pos (by linarith : 0 < s) hμ).trans hl
  let r := l / (2 * K)
  have hr : 0 < r := by unfold r; positivity
  have hscale : p * r = 2 * (p / (4 * K) * l) := by unfold r; ring
  have hr1 : 1 < r := by nlinarith
  have hrH : r < H := by
    have h : 0 < K * H := hl0.trans_le hl'
    exact (div_lt_iff₀ (by positivity : 0 < 2 * K)).mpr (by linarith)
  have hrl : r ≤ l := div_le_self hl0.le (by linarith)
  have hd : dist (x • θ) ((x + r) • θ) = r := by
    rw [dist_line hθ, show x - (x + r) = -r by ring, abs_neg, abs_of_pos hr]
  obtain ⟨w, hw, hwZ⟩ := hZ r ⟨hr1, hrH⟩ _ _ hd
  rw [segment_eq_image'] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  dsimp only at hwZ
  rw [add_smul, add_sub_cancel_left, smul_smul, ← add_smul] at hwZ
  refine ⟨t * r, ⟨mul_nonneg ht.1 hr.le, (mul_le_of_le_one_left hr.le ht.2).trans hrl⟩, ?_⟩
  intro y hy
  obtain ⟨z, hz, hyz⟩ := hS y hy
  have hfar : p * r < dist z ((x + t * r) • θ) := by
    by_contra! he
    have hm : z ∈ closedBall ((x + t * r) • θ) (p * r) ∩ Z := ⟨mem_closedBall.mpr he, hz⟩
    rw [hwZ] at hm
    exact hm
  have htri := dist_triangle z (y • θ) ((x + t * r) • θ)
  rw [dist_comm z (y • θ), dist_line hθ] at htri
  linarith

/-- For fixed `0 < p ≤ 1` and `K ≥ 1` there is a positive exponent `δ` with the following
property. Suppose every segment of length `r` strictly between `1` and `H` contains a point
whose closed `p * r` ball misses `Z`. If `S` parametrizes points on a unit-speed line through
zero within distance `s ≥ 1` of some point of `Z`, the length of `S` in any interval of
length `0 < l ≤ K * H` is at most `l * (s / (p / (4 * K)) / l) ^ δ`. -/
public theorem exists_line_length_power (hp : 0 < p) (hp' : p ≤ 1) (hK : 1 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H s : ℝ) (Z : Set E), 1 ≤ s →
      (∀ r ∈ Ioo (1 : ℝ) H, ∀ a b : E, dist a b = r →
        ∃ z ∈ segment ℝ a b, closedBall z (p * r) ∩ Z = ∅) →
      ∀ θ : E, ‖θ‖ = 1 → ∀ S : Set ℝ, (∀ t ∈ S, ∃ z ∈ Z, dist (t • θ) z ≤ s) →
        ∀ x l : ℝ, 0 < l → l ≤ K * H →
          volume.real (S ∩ Icc x (x + l)) ≤ l * (s / (p / (4 * K)) / l) ^ δ := by
  have hK0 : 0 < K := by linarith
  have hμ : 0 < p / (4 * K) := by positivity
  have hμ' : p / (4 * K) ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨δ, hδ, hlen⟩ := exists_length_power_of_gaps hμ hμ'
  refine ⟨δ, hδ, ?_⟩
  intro H s Z hs hZ θ hθ S hS
  exact hlen _ (K * H) S (div_pos (by linarith) hμ) (gap_on_line hp hp' hK hs hZ hθ hS)

/-- An annular function bounded by `A`, vanishing off the `s`-neighborhood of a set
with `p`-line holes at scales in `(1,H)`, has inverse-square line moments bounded by
`32 * (A/R) * ((4*K/p) * (s/R)) ^ δ` on the unit sphere. Here `1 ≤ s`, `0 < R ≤ K * H`,
the nonzero values have radii between `R/2` and `3R`, `A ≥ 0`, `0 < p ≤ 1`, `K ≥ 1`, and
the positive exponent depends only on `p,K` and the ambient space. -/
public theorem exists_lineMoment_power (hp : 0 < p) (hp' : p ≤ 1) (hK : 1 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H R s A : ℝ) (Z : Set E), 0 < R → R ≤ K * H → 1 ≤ s → 0 ≤ A →
      (∀ r ∈ Ioo (1 : ℝ) H, ∀ a b : E, dist a b = r →
        ∃ z ∈ segment ℝ a b, closedBall z (p * r) ∩ Z = ∅) →
      ∀ f : E → ℝ, (∀ x, |f x| ≤ A) → (∀ x, f x ≠ 0 →
        ‖x‖ ∈ Icc (R / 2) (3 * R) ∧ ∃ z ∈ Z, dist x z ≤ s) →
      ∀ θ : E, ‖θ‖ = 1 → |lineMoment f θ| ≤ 32 * (A / R) * (4 * K / p * (s / R)) ^ δ := by
  obtain ⟨δ, hδ, hlen⟩ := exists_line_length_power (E := E) hp hp' (K := 8 * K) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro H R s A Z hR hRH hs hA hZ f hf hsup θ hθ
  let S := {t : ℝ | f (t • θ) ≠ 0}
  have hS (t : ℝ) (ht : t ∈ S) : |t| ∈ Icc (R / 2) (3 * R) := by
    simpa only [norm_smul, Real.norm_eq_abs, hθ, mul_one] using (hsup _ ht).1
  have hsub : S ⊆ Icc (-(4 * R)) (-(4 * R) + 8 * R) := by
    intro t ht
    have h := abs_le.mp (hS t ht).2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hvol := hlen H s Z hs hZ θ hθ S (fun t ht ↦ (hsup _ ht).2) (-(4 * R)) (8 * R)
    (by positivity) (by linarith)
  rw [inter_eq_self_of_subset_left hsub] at hvol
  have hpow : s / (p / (4 * (8 * K))) / (8 * R) = 4 * K / p * (s / R) := by
    have hK0 : 0 < K := by linarith
    field_simp
  rw [hpow] at hvol
  have hsmall : volume S < ⊤ := (measure_mono hsub).trans_lt measure_Icc_lt_top
  have hbound (t : ℝ) (ht : t ∈ S) : ‖f (t • θ) / t ^ 2‖ ≤ A / (R / 2) ^ 2 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t)]
    have hsq : (R / 2) ^ 2 ≤ t ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos (half_pos hR)]
      exact (hS t ht).1)
    exact (div_le_div_of_nonneg_right (hf _) (sq_nonneg t)).trans
      (div_le_div_of_nonneg_left hA (by positivity) hsq)
  have hb := norm_setIntegral_le_of_norm_le_const hsmall hbound
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ by
    have : f (t • θ) = 0 := not_ne_iff.mp ht
    rw [this, zero_div]), Real.norm_eq_abs] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left hvol (by positivity)).trans_eq ?_)
  field_simp
  ring

end FractalUncertainty
