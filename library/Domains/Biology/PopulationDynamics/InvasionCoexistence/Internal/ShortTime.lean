/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Semigroup
import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.ShortTime.Coupling

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open ShortTime
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {U : (Fin n → ℝ) → ℝ}

/- Displacements by a fixed amount have probability of smaller order than the elapsed time,
uniformly over a compact set of densities. -/
theorem short_tail (hd : Regular d) (hK : Solves d K) {M : Set (Fin n → ℝ≥0)} (hM : IsCompact M)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) : ∃ h₀ : ℝ≥0, 0 < h₀ ∧ ∀ h : ℝ≥0, 0 < h → h < h₀ →
      ∀ x ∈ M, ∀ k, (K h (x, k)).real {y | r ≤ gap y.1 x} ≤ ε * h := by
  have hδ : 0 < √(r / (n + 1)) := by positivity
  have h₁ : ∀ᶠ p in short M, ∀ k : Fin m,
      (K p.1 (p.2, k)).real {z | √(r / (n + 1)) ≤ dist z.1 p.2} / p.1 < ε :=
    eventually_all.mpr fun k => (tendsto_far hd hK hM k hδ).eventually_lt_const hε
  obtain ⟨h₀, h₀p, h₂⟩ := eventually_short.mp h₁
  refine ⟨h₀, h₀p, fun h hp hh x hx k => ?_⟩
  have := hK.markov h
  have h₃ := h₂ h hp hh x hx k
  rw [div_lt_iff₀ (NNReal.coe_pos.mpr hp)] at h₃
  have h₄ : {y : State n m | r ≤ gap y.1 x} ⊆ {z | √(r / (n + 1)) ≤ dist z.1 x} := fun y hy => by
    refine Real.sqrt_le_iff.mpr ⟨dist_nonneg, (div_le_iff₀ (by positivity)).mpr ?_⟩
    have := gap_le y.1 x
    have : r ≤ gap y.1 x := hy
    nlinarith [sq_nonneg (dist y.1 x)]
  exact (measureReal_mono h₄).trans h₃.le

/- The probability of another mode is the rate times the elapsed time, to first order. -/
theorem short_rate (hd : Regular d) (hK : Solves d K) {M : Set (Fin n → ℝ≥0)} (hM : IsCompact M)
    {ε : ℝ} (hε : 0 < ε) : ∃ h₀ : ℝ≥0, 0 < h₀ ∧ ∀ h : ℝ≥0, 0 < h → h < h₀ →
      ∀ x ∈ M, ∀ k l, k ≠ l → |(K h (x, k)).real {y | y.2 = l} - h * d.q x k l| ≤ ε * h := by
  have h₁ : ∀ᶠ p in short M, ∀ k l : Fin m, k ≠ l →
      |(K p.1 (p.2, k)).real {z | z.2 = l} / p.1 - d.q p.2 k l| < ε :=
    eventually_all.mpr fun k => eventually_all.mpr fun l => by
      by_cases hkl : k = l
      · simp [hkl]
      · simpa [hkl] using (tendsto_rate hd hK hM hkl).abs.eventually_lt_const (by simpa using hε)
  obtain ⟨h₀, h₀p, h₂⟩ := eventually_short.mp h₁
  refine ⟨h₀, h₀p, fun h hp hh x hx k l hkl => ?_⟩
  have hp' : (0 : ℝ) < h := hp
  have h₃ := h₂ h hp hh x hx k l hkl
  dsimp only at h₃
  rw [div_sub' hp'.ne', abs_div, abs_of_pos hp', div_lt_iff₀ hp'] at h₃
  exact h₃.le

/- The laws at time `h` from two densities in one mode, each given that the mode at that time is
still the starting mode, have a coupling with a good set `G`. The integral of the squared distance
over `G` is at most `1 + C h` times the squared distance of the starts, plus `ε h`, and the
complement of `G` has mass at most `ε h`. -/
theorem short_coupling (hd : Regular d) (hK : Solves d K) {M : Set (Fin n → ℝ≥0)}
    (hM : IsCompact M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ≥0, 0 < h₀ ∧
      ∀ h : ℝ≥0, 0 < h → h < h₀ → ∀ x ∈ M, ∀ y ∈ M, ∀ k,
        ∃ (ρ : Measure (State n m × State n m)) (G : Set (State n m × State n m)),
          IsProbabilityMeasure ρ ∧ MeasurableSet G ∧
          ρ.map Prod.fst = ProbabilityTheory.cond (K h (x, k)) {w | w.2 = k} ∧
          ρ.map Prod.snd = ProbabilityTheory.cond (K h (y, k)) {w | w.2 = k} ∧
          ρ.real Gᶜ ≤ ε * h ∧ IntegrableOn (fun w => gap w.1.1 w.2.1) G ρ ∧
          (∫ w in G, gap w.1.1 w.2.1 ∂ρ) ≤ (1 + C * h) * gap x y + ε * h := by
  obtain ⟨L, hL₀, hL⟩ := exists_lipschitz_const hd hM
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hM.isBounded
  have hS : 0 ≤ ∑ i, (d.Γ.transpose * d.Γ) i i := Finset.sum_nonneg fun i _ => by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  refine ⟨2 * n * L + 2 * L ^ 2 * ∑ i, (d.Γ.transpose * d.Γ) i i, by positivity,
    fun ε hε => ?_⟩
  have hδ : 0 < √ε / 6 := by positivity
  have he : 0 < ε / (8 * n * max D 0 + 1) := by positivity
  have H : ∀ᶠ p in short M, ∀ k : Fin m, IsProbabilityMeasure (stay K k p) ∧
      wasserstein 2 (law K k p) (gauss d.Γ (amplitude d k p.2)) < ENNReal.ofReal (√ε / 6) ∧
      (∀ i, |(∫ z, clip i (coords z.1 - coords p.2) ∂stay K k p) / p.1 -
        p.2 i * d.f i (p.2, k)| < ε / (8 * n * max D 0 + 1)) ∧
      (stay K k p).real {z | 1 ≤ dist z.1 p.2} / p.1 < ε / 2 :=
    eventually_all.mpr fun k => (eventually_stay hd hK hM k).and
      (((tendsto_wasserstein_law hd hK hM k).eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)).and
        ((eventually_all.mpr fun i => (tendsto_stay_mean hd hK hM i k).abs.eventually_lt_const
          (by simpa using he)).and
            ((tendsto_stay_far hd hK hM k).eventually_lt_const (half_pos hε))))
  obtain ⟨h₀, h₀p, H⟩ := eventually_short.mp H
  refine ⟨h₀, h₀p, fun h hp hh x hx y hy k => ?_⟩
  have hp' : (0 : ℝ) < h := hp
  obtain ⟨px, wx, mx, tx⟩ := H h hp hh x hx k
  obtain ⟨py, wy, my, ty⟩ := H h hp hh y hy k
  obtain ⟨ρ, G, hρ, hG, h₁, h₂, h₃, h₄, h₅⟩ := coupling_of_bounds k hp hδ hL₀ hS rfl
    (fun i => hL x hx y hy i k) wx wy (fun i => (mx i).le) (fun i => (my i).le) (r := ε / 2 * h)
      ((div_le_iff₀ hp').mp tx.le) ((div_le_iff₀ hp').mp ty.le)
  refine ⟨ρ, G, hρ, hG, h₁, h₂, h₃.trans (by linarith), h₄, h₅.trans ?_⟩
  gcongr
  have h₆ : 18 * (√ε / 6) ^ 2 = ε / 2 := by
    rw [div_pow, Real.sq_sqrt hε.le]
    ring
  have h₇ : 4 * n * dist x y * (ε / (8 * n * max D 0 + 1)) ≤ ε / 2 := by
    calc _ ≤ 4 * n * max D 0 * (ε / (8 * n * max D 0 + 1)) := by
          gcongr
          exact (hD hx hy).trans (le_max_left _ _)
      _ = ε / 2 * (8 * n * max D 0 / (8 * n * max D 0 + 1)) := by ring
      _ ≤ ε / 2 * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = ε / 2 := mul_one _
  linarith

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
