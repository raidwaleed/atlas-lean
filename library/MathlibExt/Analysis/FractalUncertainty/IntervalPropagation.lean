/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.FiniteJet
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Propagation of smallness from an initial interval

Uniform control of one more derivative than the finite jet needs lets us estimate the
jet by repeated first differences. In particular no initial derivative data are needed.
-/

open Set

namespace FractalUncertainty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma first_difference {f g u : ℝ → E} {M x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h)
    (hy : x + h ≤ 1) (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (u t) t)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ≤ M) :
    h * ‖g x‖ ≤ ‖f (x + h)‖ + ‖f x‖ + M * h * h := by
  have hM := (norm_nonneg _).trans (hu 0 (left_mem_Icc.mpr zero_le_one))
  have hi := Icc_subset_Icc hx hy
  have h₁ (t : ℝ) (ht : t ∈ Ico x (x + h)) : ‖g t - g x‖ ≤ M * h := by
    have hm := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun z hz ↦ (hg z (hi hz)).hasDerivWithinAt) (fun z hz ↦ hu z (hi (Ico_subset_Icc_self hz)))
      t (Ico_subset_Icc_self ht)
    exact hm.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM)
  have h₂ (t : ℝ) (ht : t ∈ Icc x (x + h)) :
      HasDerivAt (fun z ↦ f z - (z - x) • g x) (g t - g x) t := by
    simpa only [one_smul] using
      (hf t (hi ht)).fun_sub (((hasDerivAt_id' t).sub_const x).smul_const (g x))
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht ↦ (h₂ t ht).hasDerivWithinAt) h₁ (x + h) (right_mem_Icc.mpr (by linarith))
  rw [add_sub_cancel_left, sub_self, zero_smul, sub_zero, sub_right_comm] at hm
  have hn := norm_le_norm_add_norm_sub (f (x + h) - f x) (h • g x)
  rw [norm_smul, Real.norm_of_nonneg hh.le] at hn
  exact hn.trans (add_le_add (norm_sub_le _ _) hm)

private lemma small_jet {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (n : ℕ) (M D : ℕ → ℝ)
    (hM : ∀ j, 0 < M j) (hD : ∀ j, 0 < D j) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : ℝ, 0 ≤ B → ∀ f : ℕ → ℝ → E,
      (∀ j ≤ n, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f j) (f (j + 1) t) t) →
      (∀ j ≤ n + 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖f j t‖ ≤ B * M j) →
      (∀ t ∈ Icc (0 : ℝ) r, ‖f 0 t‖ ≤ B * η) → ∀ j ≤ n, ‖f j 0‖ ≤ B * D j := by
  induction n generalizing M D r with
  | zero =>
    refine ⟨D 0, hD 0, fun B _ f _ _ hf j hj ↦ ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact hf 0 (left_mem_Icc.mpr hr.le)
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := ih (half_pos hr) ((half_lt_self hr).le.trans hr')
      (fun j ↦ M (j + 1)) (fun j ↦ D (j + 1)) (fun j ↦ hM _) (fun j ↦ hD _)
    let t := min (r / 2) (a / 2 / M 2)
    have ht : 0 < t := lt_min (half_pos hr) (div_pos (half_pos ha) (hM _))
    have ht' : t ≤ r / 2 := min_le_left _ _
    have htM : M 2 * t ≤ a / 2 := (le_div_iff₀' (hM _)).mp (min_le_right _ _)
    let η := min (D 0) (a * t / 4)
    refine ⟨η, lt_min (hD _) (by positivity), ?_⟩
    intro B hB f hd hb hf j hj
    cases j with
    | zero =>
      exact (hf 0 (left_mem_Icc.mpr hr.le)).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hB)
    | succ j =>
      refine h B hB (fun i ↦ f (i + 1)) (fun i hi ↦ hd _ (by omega))
        (fun i hi ↦ hb _ (by omega)) ?_ j (by omega)
      intro x hx
      have hx' : x + t ≤ r := by linarith [hx.2]
      have hfd := first_difference hx.1 ht (hx'.trans hr') (hd 0 (by omega))
        (hd 1 (by omega)) (hb 2 (by omega))
      apply le_of_mul_le_mul_left _ ht
      refine hfd.trans ?_
      have hη := mul_le_mul_of_nonneg_left (min_le_right (D 0) (a * t / 4)) hB
      have hx₁ := hf x ⟨hx.1, by linarith⟩
      have hx₂ := hf (x + t) ⟨by linarith [hx.1], hx'⟩
      unfold η at hx₁ hx₂
      linarith only [hx₁, hx₂, hη, mul_le_mul_of_nonneg_left htM (mul_nonneg hB ht.le)]

/-- Let `W` be positive and `s` nonnegative and nonsummable, with
`W (j+1) * s n ≤ W j / 2` for `j ≤ n`. Given `δ > 0` and `0 < r ≤ 1`, there are `N` and
`η > 0` such that successive derivatives bounded by `B * 2^(-j) * W j` for `j ≤ N+1`
on `[0,1]` and a bound `B η` on the function on `[0,r]` imply a bound `B δ` on its
value at one, for every `B ≥ 0`. -/
public theorem interval_propagation {W s : ℕ → ℝ} (hW : ∀ j, 0 < W j) (hs : ∀ j, 0 ≤ s j)
    (hrat : ∀ n, ∀ j ≤ n, W (j + 1) * s n ≤ W j / 2) (hdiv : ¬Summable s)
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ N : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ B : ℝ, 0 ≤ B → ∀ f : ℕ → ℝ → E,
      (∀ j ≤ N, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f j) (f (j + 1) t) t) →
      (∀ j ≤ N + 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖f j t‖ ≤ B * (1 / 2 : ℝ) ^ j * W j) →
      (∀ t ∈ Icc (0 : ℝ) r, ‖f 0 t‖ ≤ B * η) → ‖f 0 1‖ ≤ B * δ := by
  obtain ⟨N, hN⟩ := finite_jet_propagation (E := E) hW hs hrat hdiv hδ
  obtain ⟨η, hη, hj⟩ := small_jet (E := E) hr hr' N
    (fun j ↦ (1 / 2 : ℝ) ^ j * W j) (fun j ↦ (1 / 2 : ℝ) ^ N * W j)
    (fun j ↦ mul_pos (by positivity) (hW _)) (fun j ↦ mul_pos (by positivity) (hW _))
  refine ⟨N, η, hη, ?_⟩
  intro B hB f hd hb hf
  apply hN B hB f (fun j hj ↦ hd j hj.le) (fun j hj ↦ hb j (Nat.le_succ_of_le hj))
  simp_rw [mul_assoc] at hb ⊢
  exact hj B hB f hd hb hf

end FractalUncertainty
