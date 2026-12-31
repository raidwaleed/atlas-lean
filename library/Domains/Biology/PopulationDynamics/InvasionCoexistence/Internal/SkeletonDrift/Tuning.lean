/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.SkeletonDrift.Moments

/-!
# Choice of the parameters, and compact sublevels of the drift function
-/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {U : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ} {β e : ℝ}

private theorem coords_le_norm (x : Fin n → ℝ≥0) (i : Fin n) : (x i : ℝ) ≤ ‖coords x‖ :=
  (le_abs_self _).trans (norm_le_pi_norm (coords x) i)

/- For large `β` the potential dominates `log ‖x‖`, uniformly in the regularization. -/
private theorem potential_proper (hU : IsLyapunov d U) (hp : ∀ i, 0 < p i) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → 0 < β → ∀ r : ℝ, ∃ s : ℝ, ∀ e : ℝ, 0 ≤ e → e ≤ 1 →
      ∀ x : Fin n → ℝ≥0, potential U p β e (coords x) ≤ r → ‖coords x‖ ≤ s := by
  obtain ⟨a, b, ha, hb, hg⟩ := hU.growth
  let P : ℝ := ∑ i, p i
  have hP : 0 ≤ P := Finset.sum_nonneg fun i _ => (hp i).le
  refine ⟨(P + 1) / a, fun β hβ hβ₀ r => ?_⟩
  refine ⟨max 1 (Real.exp (r - β * Real.log b + P * Real.log 2)), fun e he he₁ x hx => ?_⟩
  rcases le_or_gt ‖coords x‖ 1 with h₁ | h₁
  · exact h₁.trans (le_max_left _ _)
  refine le_max_of_le_right ?_
  have hN : 0 < ‖coords x‖ := one_pos.trans h₁
  have hL : 0 ≤ Real.log ‖coords x‖ := Real.log_nonneg h₁.le
  have h₂ : Real.log b + a * Real.log ‖coords x‖ ≤ Real.log (U (coords x)) := by
    rw [← Real.log_rpow hN, ← Real.log_mul hb.ne' (Real.rpow_pos_of_pos hN a).ne']
    exact Real.log_le_log (by positivity) (hg x)
  have h₃ (i : Fin n) : Real.log (coords x i + e) ≤ Real.log 2 + Real.log ‖coords x‖ := by
    have h₄ : coords x i + e ≤ 2 * ‖coords x‖ := by
      linarith [show coords x i ≤ ‖coords x‖ from coords_le_norm x i]
    have h₅ : 0 ≤ coords x i + e := add_nonneg (x i).coe_nonneg he
    rw [← Real.log_mul two_ne_zero hN.ne']
    rcases h₅.eq_or_lt with h₆ | h₆
    · rw [← h₆, Real.log_zero]
      exact Real.log_nonneg (by linarith)
    · exact Real.log_le_log h₆ h₄
  have h₄ : ∑ i, p i * Real.log (coords x i + e) ≤
      P * (Real.log 2 + Real.log ‖coords x‖) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₃ i) (hp i).le
  have h₅ : P + 1 ≤ β * a := (div_le_iff₀ ha).mp hβ
  have h₆ := mul_le_mul_of_nonneg_left h₂ hβ₀.le
  have h₇ := mul_le_mul_of_nonneg_right h₅ hL
  rw [← Real.log_le_iff_le_exp hN]
  unfold potential at hx
  nlinarith

/- Parameters with all the properties needed exist for every choice of positive weights. -/
theorem exists_tuned (hd : Regular d) (hU : IsLyapunov d U) (hp : ∀ i, 0 < p i) :
    ∃ β c C : ℝ, Tuned d U p β c C := by
  obtain ⟨β₀, C₀, hβ₀, hC₀, hr⟩ := rate_le hd hU hp
  obtain ⟨β₁, h₁⟩ := potential_proper hU hp
  let β := max β₀ β₁
  have hβ : 0 < β := hβ₀.trans_le (le_max_left _ _)
  obtain ⟨C, hC, hG⟩ := carre_potential_le hU p β
  exact ⟨β, max 1 (β * C₀), C, hp, hβ, le_max_left _ _, hC,
    fun a ha z => (hr β (le_max_left _ _) a ha z).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (lyapunov_pos hU z.1).le), hG,
    h₁ β (le_max_right _ _) hβ⟩

/- Sublevels of the drift function in the interior lie in compact subsets of the interior. -/
theorem weight_compact (hU : IsLyapunov d U) {c C : ℝ} (h : Tuned d U p β c C) {θ : ℝ}
    (hθ : 0 < θ) (r : ℝ) : ∃ A : Set (State n m), IsCompact A ∧ A ⊆ inner n m ∧
      ∀ z ∈ inner n m, weight U p β θ z ≤ r → z ∈ A := by
  let R : ℝ := Real.log (max r 1) / θ
  obtain ⟨s, hs⟩ := h.proper R
  let S : ℝ := max s 1
  have hS : 1 ≤ S := le_max_right _ _
  let P : ℝ := ∑ i, p i
  let δ (i : Fin n) : ℝ≥0 := (Real.exp (-(R + P * Real.log S) / p i)).toNNReal
  refine ⟨(Set.univ.pi fun i => Icc (δ i) S.toNNReal) ×ˢ univ,
    (isCompact_univ_pi fun i => isCompact_Icc).prod isCompact_univ, fun z hz i => ?_,
    fun z hz hzr => ⟨fun i _ => ?_, mem_univ _⟩⟩
  · exact (Real.toNNReal_pos.mpr (Real.exp_pos _)).trans_le (hz.1 i (mem_univ i)).1
  have h₁ : potential U p β 0 (coords z.1) ≤ R := by
    rw [weight_of_mem hz] at hzr
    rw [le_div_iff₀ hθ, mul_comm]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (hzr.trans (le_max_left _ _))
  have h₂ := hs 0 le_rfl zero_le_one z.1 h₁
  have h₃ (j : Fin n) : (z.1 j : ℝ) ≤ S := ((coords_le_norm _ j).trans h₂).trans (le_max_left _ _)
  have h₄ (j : Fin n) : 0 < (z.1 j : ℝ) := NNReal.coe_pos.mpr (hz j)
  refine ⟨?_, NNReal.le_toNNReal_of_coe_le (h₃ i)⟩
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.exp_pos _).le, ← Real.le_log_iff_exp_le (h₄ i),
    div_le_iff₀ (h.weight_pos i)]
  have h₅ : ∑ j, p j * Real.log (z.1 j) ≥ -R := by
    have h₆ : potential U p β 0 (coords z.1) =
        β * Real.log (U (coords z.1)) - ∑ j, p j * Real.log (z.1 j) := by
      simp [potential, coords]
    have h₇ := mul_nonneg h.beta_pos.le (Real.log_nonneg (hU.one_le z.1))
    linarith
  have h₆ : ∑ j ∈ Finset.univ.erase i, p j * Real.log (z.1 j) ≤ P * Real.log S := by
    calc ∑ j ∈ Finset.univ.erase i, p j * Real.log (z.1 j)
        ≤ ∑ j ∈ Finset.univ.erase i, p j * Real.log S :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (Real.log_le_log (h₄ j) (h₃ j)) (h.weight_pos j).le
      _ ≤ ∑ j, p j * Real.log S := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun j _ _ =>
            mul_nonneg (h.weight_pos j).le (Real.log_nonneg hS)
      _ = P * Real.log S := by rw [Finset.sum_mul]
  have h₇ := Finset.add_sum_erase Finset.univ (fun j => p j * Real.log (z.1 j)) (Finset.mem_univ i)
  linarith

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
