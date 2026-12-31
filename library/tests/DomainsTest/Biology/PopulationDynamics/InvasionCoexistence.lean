/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.InvasionCoexistence
import Mathlib.Algebra.Order.Star.Real

/-!
# Tests for the coefficients and generator of the invasion criterion

The scalar logistic model checks the two tail conditions and the boundary growth rate, and the
theorem applies to each of its realizations. That a realization exists is not shown here.
-/

noncomputable section

namespace DomainsTest.Biology.PopulationDynamics.InvasionCoexistence

open PopulationDynamics.Invasion PopulationDynamics.Invasion.EcologicalCoefficients
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

private def logistic (noise : ℝ) : EcologicalCoefficients 1 1 where
  f i z := 1 - (z.1 i : ℝ)
  g _ _ := noise
  Γ := 1
  q _ := 0

private theorem scalar_norm (z : State 1 1) : ‖fun i => (z.1 i : ℝ)‖ = (z.1 0 : ℝ) := by
  have h : (fun i => (z.1 i : ℝ)) = fun _ : Fin 1 => (z.1 0 : ℝ) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  rw [h, pi_norm_const, Real.norm_eq_abs, abs_of_nonneg (z.1 0).coe_nonneg]

private theorem dissipative : (logistic 1).Dissipative := by
  refine ⟨fun _ => 1, fun _ => one_pos, 1 / 4, 1 / 4, 4, by norm_num, by norm_num, fun z hz => ?_⟩
  rw [scalar_norm] at hz
  let x := (z.1 0 : ℝ)
  change 4 ≤ x at hz
  have h : x * (1 - x) / (1 + x) + 1 / 4 * (1 + (|1 - x| + 1)) ≤ -(1 / 4) := by
    rw [abs_of_nonpos (by linarith : 1 - x ≤ 0), ← le_sub_iff_add_le,
      div_le_iff₀ (by linarith : 0 < 1 + x)]
    nlinarith [sq_nonneg (x - 4)]
  have hn : 0 ≤ x * x / (2 * (1 + x) ^ 2) :=
    div_nonneg (mul_self_nonneg _) (by positivity)
  norm_num [logistic, Fin.sum_univ_one]
  exact (add_le_add_left (sub_le_self _ hn) _).trans h

private theorem nondegenerate : (logistic 1).Nondegenerate := by
  intro z
  simpa [logistic] using (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)

private theorem empty_growth : let d := logistic 1
    logGrowth d.f d.g (d.Γ.transpose * d.Γ) 0 (0, 0) = 1 / 2 := by
  norm_num [logGrowth, logistic]

-- Every boundary law of the one-species, one-mode model is concentrated at zero.
private theorem invades {K : ℝ≥0 → Kernel (State 1 1) (State 1 1)} {μ : Measure (State 1 1)}
    (h : IsBoundaryLaw K μ) : let d := logistic 1
    0 < invasionRate (logGrowth d.f d.g (d.Γ.transpose * d.Γ)) μ 0 := by
  let d := logistic 1
  have := h.1
  have hz : ∀ᵐ z ∂μ, z.1 0 = 0 := by
    refine ae_iff.mpr (measure_mono_null ?_ h.2.2)
    intro z hne i
    rw [Subsingleton.elim i 0]
    exact pos_iff_ne_zero.mpr hne
  have he : logGrowth d.f d.g (d.Γ.transpose * d.Γ) 0 =ᵐ[μ] fun _ => (1 / 2 : ℝ) := by
    filter_upwards [hz] with z hz
    have he : z = (0, 0) := Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact hz)
      (Subsingleton.elim _ _)
    rw [he]
    exact empty_growth
  change 0 < ∫ z, logGrowth d.f d.g (d.Γ.transpose * d.Γ) 0 z ∂μ
  rw [integral_congr_ae he]
  norm_num

-- The theorem applies to every realization of the logistic diffusion with unit noise: some interior
-- stationary law is approached at a common exponential rate from every positive density.
example {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (P : State 1 1 → Measure Ω) (Z : ℝ≥0 → Ω → State 1 1)
    (K : ℝ≥0 → Kernel (State 1 1) (State 1 1)) (h : (logistic 1).Realizes ℱ P Z K) :
    ∃ π : Measure (State 1 1), IsProbabilityMeasure π ∧ π {z | ∀ i, 0 < z.1 i} = 1 ∧
      (∀ t, (K t).Invariant π) ∧ ∃ α : ℝ, 0 < α ∧ ∀ x : State 1 1, (∀ i, 0 < x.1 i) →
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, tvDist (K t x) π ≤ C * Real.exp (-α * (t : ℝ)) := by
  have hf (i k : Fin 1) : LipschitzWith 1 fun x => (logistic 1).f i (x, k) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul]
    exact (dist_sub_left (1 : ℝ) (x i) (y i)).trans_le (dist_le_pi_dist x y i)
  obtain ⟨_, hreg⟩ := coexistence_of_invasion one_pos one_pos (logistic 1) ℱ P Z K h
    (fun i k => ⟨(hf i k).locallyLipschitz, LocallyLipschitz.const _⟩)
    (fun k l => ⟨continuous_const, ⟨0, fun _ => by simp [logistic]⟩, fun _ _ => le_rfl⟩)
    (fun _ _ => by simp [logistic]) (fun _ k l => by rw [Subsingleton.elim k l])
    (.inr ⟨dissipative, fun _ => nondegenerate⟩) fun _ hμ => ⟨0, invades hμ⟩
  obtain ⟨π, hπ, hi, hinv, _, _, hrate⟩ := hreg (.inr ⟨rfl, nondegenerate⟩)
  exact ⟨π, hπ, hi, hinv, hrate ⟨rfl, nondegenerate⟩⟩

example : (logistic 0).TrappingPDMP := by
  refine ⟨fun _ _ => rfl, fun _ => 1, fun _ => one_pos, 2, fun z hz => ?_⟩
  rw [scalar_norm] at hz
  simp only [logistic, Fin.sum_univ_one, one_mul]
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

example : ¬(logistic 0).Nondegenerate := by
  intro h
  have hp := (h (0, 0)).diag_pos (i := 0)
  simp [logistic] at hp

-- No positive linear functional decreases under constant positive per-capita growth.
example : ¬({ logistic 0 with f := fun _ _ => 1 } : EcologicalCoefficients 1 1).TrappingPDMP := by
  rintro ⟨_, c, hc, R, ht⟩
  let z : State 1 1 := (fun _ => R.toNNReal, 0)
  have he := ht z (by rw [scalar_norm]; exact Real.le_coe_toNNReal _)
  simp only [Fin.sum_univ_one, mul_one] at he
  exact (mul_nonneg (hc 0).le (z.1 0).coe_nonneg).not_gt he

private def switching : EcologicalCoefficients 1 2 where
  f _ _ := 1
  g _ _ := 1
  Γ := 1
  q _ := !![-2, 2; 3, -3]

private def test (k : Fin 2) (x : Fin 1 → ℝ) : ℝ := x 0 * x 0 + k.val

-- At density two in mode zero, drift contributes 8, diffusion 4 and switching 2.
example : switching.generator test (fun _ => 2, 0) = 14 := by
  have h (x : Fin 1 → ℝ) : fderiv ℝ (test 0) x (Pi.single 0 1) = x 0 + x 0 := by
    have e := hasFDerivAt_apply (𝕜 := ℝ) 0 x
    unfold test
    rw [((e.fun_mul e).add_const _).fderiv]
    simp
  have h' (x : Fin 1 → ℝ) :
      fderiv ℝ (fun y => y 0 + y 0) x (Pi.single 0 1) = 2 := by
    have e := hasFDerivAt_apply (𝕜 := ℝ) 0 x
    rw [(e.fun_add e).fderiv]
    norm_num
  simp only [generator, Fin.sum_univ_one, Fin.sum_univ_two, h, h']
  norm_num [switching, test]

-- A point cannot be accessible from two different fixed states.
example {n m : ℕ} (x y : State n m) (hx : ∀ i, 0 < x.1 i) (hy : ∀ i, 0 < y.1 i)
    (hne : x ≠ y) : ¬AccessibleDoeblin (n := n) (m := m) (fun _ => Kernel.id) := by
  rintro ⟨z, _, ha, _⟩
  have fixed (w : State n m) (hw : ∀ i, 0 < w.1 i) : z = w := by
    by_contra h
    obtain ⟨t, ht⟩ := ha w hw {w}ᶜ isClosed_singleton.isOpen_compl h
    simp [Kernel.id_apply] at ht
  exact hne ((fixed x hx).symm.trans (fixed y hy))

end DomainsTest.Biology.PopulationDynamics.InvasionCoexistence
