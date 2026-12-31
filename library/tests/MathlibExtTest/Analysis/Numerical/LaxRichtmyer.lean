/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.LaxRichtmyer
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Tests for consistency, stability and convergence of a linear scheme

The exact scheme `S_k = E k` of any well-posed problem is consistent of every order `p > 0`
and stable; for the constant problem `E t = I` it is also convergent. Consistency of order
`p > 0` implies consistency. The scheme `S_k = 2 I` on `ℝ` is not stable on `[0, 1]`.
-/

open Filter Set Topology MathlibExt.Analysis.Numerical

namespace MathlibExtTest.LaxRichtmyer

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [CompleteSpace B] {T : ℝ}

/-- The constant problem `E t = I` on `[0, T]`. -/
noncomputable def constProblem (𝕜 B : Type*) [RCLike 𝕜] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] [CompleteSpace B] {T : ℝ} (hT : 0 < T) :
    WellPosedLinearProblem 𝕜 B T where
  E _ := ContinuousLinearMap.id 𝕜 B
  T_pos := hT
  E_zero := rfl
  E_add _ _ _ _ _ := rfl
  continuousOn_apply _ := continuousOn_const
  bounded := ⟨1, fun _ _ => ContinuousLinearMap.norm_id_le⟩

/-- The exact scheme `S_k = E k`, with maximal step `T`. -/
def exactScheme (P : WellPosedLinearProblem 𝕜 B T) : LinearScheme 𝕜 B T :=
  ⟨P.E, P.T_pos⟩

/-- Powers of the exact scheme follow the problem: `E k ^ n = E (n k)` when `0 ≤ k` and
`n k ≤ T`. -/
theorem pow_E (P : WellPosedLinearProblem 𝕜 B T) {k : ℝ} (hk : 0 ≤ k) :
    ∀ n : ℕ, (n : ℝ) * k ≤ T → P.E k ^ n = P.E (n * k)
  | 0, _ => by simp [P.E_zero]; rfl
  | n + 1, h => by
    have h' : (n : ℝ) * k + k ≤ T := by push_cast at h; linarith
    have hnk : 0 ≤ (n : ℝ) * k := by positivity
    have hn : (n : ℝ) * k ≤ T := by linarith
    rw [pow_succ, pow_E P hk n hn]
    have := P.E_add (n * k) k ⟨hnk, hn⟩ ⟨hk, by linarith⟩ ⟨by linarith, h'⟩
    push_cast
    rw [add_mul, one_mul, this]
    rfl

-- The exact scheme is stable.
example (P : WellPosedLinearProblem 𝕜 B T) : (exactScheme P).IsStable T := by
  obtain ⟨M, hM⟩ := P.bounded
  refine ⟨P.T_pos, T, ⟨P.T_pos, le_rfl⟩, M, fun k hk n hn => ?_⟩
  change ‖P.E k ^ n‖ ≤ M
  rw [pow_E P hk.1.le n hn]
  exact hM _ ⟨by have := hk.1.le; positivity, hn⟩

-- The exact scheme is consistent of every order `p > 0`: its local error vanishes.
example (P : WellPosedLinearProblem 𝕜 B T) {p : ℝ} (hp : 0 < p) :
    (exactScheme P).IsConsistentOfOrder P p := by
  refine ⟨hp, ⊤, by simp, fun _ _ _ _ => Submodule.mem_top, fun u₀ _ => ⟨0, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k) t ht
  have hkT : k ≤ T := by linarith [ht.1, ht.2]
  have := P.E_add k t ⟨hk.le, hkT⟩ ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith [ht.1], by
    linarith [ht.2]⟩
  change ‖P.E (t + k) u₀ - P.E k (P.E t u₀)‖ / k ≤ 0 * k ^ p
  rw [add_comm, this]
  simp

-- Consistency of order `p` implies consistency.
example {k₀ : ℝ} (S : LinearScheme 𝕜 B k₀) (P : WellPosedLinearProblem 𝕜 B T) {p : ℝ}
    (h : S.IsConsistentOfOrder P p) : S.IsConsistent P := by
  obtain ⟨hp, D, hD, hinv, hO⟩ := h
  refine ⟨D, hD, hinv, fun u₀ hu ε hε => ?_⟩
  obtain ⟨C, hC⟩ := hO u₀ hu
  have hlim : Tendsto (fun k : ℝ => C * k ^ p) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.const_mul C).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Real.zero_rpow hp.ne'] using this
  filter_upwards [hC, hlim.eventually (Iic_mem_nhds hε)] with k hk hk' t ht
  exact (hk t ht).trans hk'

-- For the constant problem, the exact scheme is also convergent.
example (hT : 0 < T) : (exactScheme (constProblem 𝕜 B hT)).IsConvergent (constProblem 𝕜 B hT) := by
  intro u₀ t _ k n _ _ _
  change Tendsto (fun j => ‖(ContinuousLinearMap.id 𝕜 B ^ n j) u₀ - u₀‖) atTop (𝓝 0)
  simp only [← ContinuousLinearMap.one_def, one_pow, one_apply_eq_self, sub_self, norm_zero]
  exact tendsto_const_nhds

-- The scheme `S_k = 2 I` on `ℝ` is unstable on `[0, 1]`. Given `τ > 0` and `C`, choose `n` with
-- `2^n > C`, then choose `0 < k < τ` with `n k ≤ 1`. The norm `‖S_k^n‖ = 2^n` exceeds `C`.
example : ¬ (⟨fun _ => (2 : ℝ) • 1, one_pos⟩ : LinearScheme ℝ ℝ 1).IsStable 1 := by
  rintro ⟨-, τ, hτ, C, hC⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  set k := min (τ / 2) (1 / (n + 1))
  have hk0 : 0 < k := lt_min (by linarith [hτ.1]) (by positivity)
  have hkτ : k < τ := (min_le_left _ _).trans_lt (by linarith [hτ.1])
  have hnk : (n : ℝ) * k ≤ 1 := by
    have : k ≤ 1 / (n + 1) := min_le_right _ _
    calc (n : ℝ) * k ≤ n * (1 / (n + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one hn1]; linarith
  have := hC k ⟨hk0, hkτ⟩ n hnk
  simp only [smul_pow, one_pow, norm_smul, norm_one, mul_one, norm_pow, Real.norm_ofNat] at this
  linarith

end MathlibExtTest.LaxRichtmyer
