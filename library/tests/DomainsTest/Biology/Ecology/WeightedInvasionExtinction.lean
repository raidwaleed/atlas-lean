/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.WeightedInvasionExtinction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Boundary cases and deterministic contraction in the invasion model -/

open MeasureTheory Filter Topology

open WantedExt.Biology.WeightedInvasionExtinctionWanted
open scoped NNReal ENNReal

example {n k : ℕ} (q : ℕ → State n k) : minLogGrowth q 0 = 0 := by
  simp [minLogGrowth]

example {n k : ℕ} {Ξ : Type*} (F : State n k → Ξ → Fin n → ℝ≥0)
    (G : State n k → Ξ → Fin k → ℝ) (z : State n k) (ω : ℕ → Ξ)
    (i : Fin n) (hi : z.1 i = 0) (t : ℕ) : minLogGrowth (trajectory F G z ω) (t + 1) = ⊥ := by
  have hz (j : ℕ) : (trajectory F G z ω j).1 i = 0 := by
    induction j with
    | zero => exact hi
    | succ j ih => simp [trajectory, update, ih]
  have hm : minDensity (trajectory F G z ω (t + 1)) = 0 := by
    apply nonpos_iff_eq_zero.mp
    exact (csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self i)).trans (hz _).le
  rw [minLogGrowth, ite_eq_right (Nat.succ_ne_zero _), hm, ENNReal.coe_zero, ENNReal.log_zero]
  exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr (by positivity)))

example (q : ℕ → State 1 0) (t : ℕ) : minDensity (q t) = (q t).1 0 := by
  simp [minDensity, Set.range_unique]

-- All the hypotheses hold for a single density halved at every step, with V(x) = 1 + x².
example :
    let F := fun (_ : State 1 0) (_ : Unit) (_ : Fin 1) => (1 / 2 : ℝ≥0)
    let G := fun (_ : State 1 0) (_ : Unit) => (0 : Fin 0 → ℝ)
    ∃ α : ℝ, 0 < α ∧ ∀ z : State 1 0, ∀ᵐ q ∂pathLaw (Measure.dirac ()) F G z,
      limsup (fun t : ℕ => minLogGrowth q t) atTop ≤ -(α : EReal) := by
  intro F G
  let V := fun z : State 1 0 => z.1 0 ^ 2 + 1
  refine extinction_of_negative_weighted_invasion 1 0 one_pos (Measure.dirac ()) F G
    (by intros; norm_num [F]) (fun _ _ => continuous_const) (fun _ => measurable_const)
    (fun _ => continuous_const) measurable_const V (by unfold V; fun_prop)
    (3 / 4) 2 2 1 (by norm_num) (by norm_num) (by norm_num) one_pos ?_ ?_
    (fun _ => integrable_dirac (by finiteness)) ?_ (fun _ => 1) (fun _ => one_pos) 2 1
    (by norm_num) one_pos (fun _ => integrable_dirac (by finiteness))
    (fun _ _ => integrable_dirac (by finiteness)) (fun _ => integrable_dirac (by finiteness))
    (fun _ => integrable_dirac (by finiteness)) ?_ ?_ ?_ ?_ (fun _ => 1) (fun _ => one_pos) ?_
  · intro z
    simp [densityNorm, V]
  · intro B
    refine ⟨B, fun z hz => ?_⟩
    simp [stateNorm, Real.sqrt_sq (NNReal.coe_nonneg _)] at hz
    simp [V]
    nlinarith [sq_nonneg ((z.1 0 : ℝ) - 1)]
  · intro z
    norm_num [V, update, F, fitnessControl, Set.range_const]
    nlinarith [sq_nonneg (z.1 0 : ℝ)]
  · intro z
    norm_num [V, update, F]
    nlinarith [sq_nonneg (z.1 0 : ℝ)]
  · intro z
    norm_num [meanLogFitness]
  · intro z _
    refine ⟨0, by simp [minDensity], ?_⟩
    let q : ℕ → State 1 0 := fun t => (fun i => z.1 i * (1 / 2 : ℝ≥0) ^ t, 0)
    have he : trajectory F G z = fun _ => q := by
      funext ω t
      induction t with
      | zero =>
        exact Prod.ext (by simp [q, trajectory]) (Subsingleton.elim _ _)
      | succ t ih =>
        rw [trajectory, ih]
        simp only [q, update, F, G, pow_succ, mul_assoc]
    have ht : Tendsto q atTop (𝓝 0) := by
      refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_) tendsto_const_nhds
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0))
        (by positivity) (by norm_num)).const_mul (z.1 i)
    intro U hU
    obtain ⟨t, ht⟩ := (ht.eventually hU).exists
    refine ⟨t, ?_⟩
    rw [pathLaw, he, Measure.map_const, noiseLaw, measure_univ, one_smul,
      Measure.dirac_apply_of_mem (show q ∈ {w | w t ∈ U} from ht)]
    exact one_pos
  · intro μ hμ i
    have := hμ.1
    simp [meanLogFitness, F]
  · intro μ hμ _
    have := hμ.1
    simpa [invasionRate, meanLogFitness, F] using
      (Real.log_neg (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num))
