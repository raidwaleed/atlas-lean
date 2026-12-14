/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.EvolutionaryFolkTheorem
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Ecology.EvolutionaryFolkTheorem`

Covers `isNash_of_tendsto` with a concrete positive interior logistic orbit in a $2 \times 2$
dominance game and a genuine negative boundary test dropping only the interiority hypothesis
`hpos`.
-/

namespace DomainsTest.Biology.Ecology.EvolutionaryFolkTheorem

open Matrix Filter Topology
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted
open WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted

/-- A $2 \times 2$ dominance game where strategy `1` strictly dominates strategy `0`
(payoff $2$ vs $1$ against every strategy). -/
private def domA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i _ => if i = 1 then 2 else 1

private def e0 : Fin 2 → ℝ := Pi.single 0 1
private def e1 : Fin 2 → ℝ := Pi.single 1 1

private lemma e0_mem : e0 ∈ simplex (Fin 2) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [e0]
  · simp [e0]

/-- Positive nonzero test for `isNash_of_tendsto`: the explicit interior logistic replicator orbit
$x_0(t) = 1 / (1 + e^t)$, $x_1(t) = e^t / (1 + e^t)$ of `domA` converges to `e1`, yielding
`IsNash domA e1`. -/
example : IsNash domA e1 := by
  let x : ℝ → Fin 2 → ℝ := fun t i =>
    if i = 1 then Real.exp t / (1 + Real.exp t) else 1 / (1 + Real.exp t)
  have hden_pos : ∀ t : ℝ, 0 < 1 + Real.exp t := fun t => by positivity
  have hx0 : x 0 ∈ simplex (Fin 2) := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [x]
    · rw [Fin.sum_univ_two]; simp [x]; ring
  have hpos : ∀ i : Fin 2, 0 < x 0 i := fun i => by
    fin_cases i <;> simp [x]
  have hsol : IsReplicatorSolution domA x := by
    intro i t _
    have hsum : x t 0 + x t 1 = 1 := by
      simp only [x, Fin.isValue, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
      field_simp [(hden_pos t).ne']
    have hmul : domA *ᵥ x t = fun j => if j = 1 then 2 else 1 := by
      ext j
      fin_cases j
      · simp [domA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsum]
      · simp only [domA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.of_apply, Fin.mk_one, ↓reduceIte]
        linarith
    have hmean : x t ⬝ᵥ domA *ᵥ x t = (1 + 2 * Real.exp t) / (1 + Real.exp t) := by
      rw [hmul, dotProduct, Fin.sum_univ_two]
      simp only [x, Fin.isValue, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
      field_simp [(hden_pos t).ne']
    have hden_d : HasDerivAt (fun s : ℝ => 1 + Real.exp s) (Real.exp t) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (Real.hasDerivAt_exp t)
    fin_cases i
    · have hfn : (fun s => x s 0) = fun s => (1 + Real.exp s)⁻¹ := by
        ext s; simp [x]
      have hd : HasDerivAt (fun s => (1 + Real.exp s)⁻¹)
          (-Real.exp t / (1 + Real.exp t) ^ 2) t := HasDerivAt.inv hden_d (hden_pos t).ne'
      have hrhs : replicatorField domA (x t) 0 = -Real.exp t / (1 + Real.exp t) ^ 2 := by
        rw [replicatorField_apply, hmean, hmul]
        simp only [x, Fin.isValue, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
        field_simp [(hden_pos t).ne']
        ring
      change HasDerivAt (fun s => x s 0) (replicatorField domA (x t) 0) t
      rw [hfn, hrhs]
      exact hd
    · have hfn : (fun s => x s 1) = fun s => 1 - (1 + Real.exp s)⁻¹ := by
        ext s
        simp only [x, Fin.isValue, ↓reduceIte]
        field_simp [(hden_pos s).ne']
        ring
      have hd : HasDerivAt (fun s => 1 - (1 + Real.exp s)⁻¹)
          (Real.exp t / (1 + Real.exp t) ^ 2) t := by
        have hinv := HasDerivAt.inv hden_d (hden_pos t).ne'
        convert (hasDerivAt_const t (1 : ℝ)).fun_sub hinv using 1
        ring
      have hrhs : replicatorField domA (x t) 1 = Real.exp t / (1 + Real.exp t) ^ 2 := by
        rw [replicatorField_apply, hmean, hmul]
        simp only [x, Fin.isValue, ↓reduceIte]
        field_simp [(hden_pos t).ne']
        ring
      change HasDerivAt (fun s => x s 1) (replicatorField domA (x t) 1) t
      rw [hfn, hrhs]
      exact hd
  have hlim : Tendsto x atTop (𝓝 e1) := by
    rw [tendsto_pi_nhds]
    intro i
    have hden_atTop : Tendsto (fun t : ℝ => 1 + Real.exp t) atTop atTop :=
      tendsto_atTop_add_const_left atTop (1 : ℝ) Real.tendsto_exp_atTop
    have hinv_zero : Tendsto (fun t : ℝ => (1 + Real.exp t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hden_atTop
    fin_cases i
    · have hfn : (fun t => x t 0) = fun t => (1 + Real.exp t)⁻¹ := by
        ext t; simp [x]
      change Tendsto (fun t => x t 0) atTop (𝓝 (e1 0))
      rw [hfn]
      simpa [e1] using hinv_zero
    · have hfn : (fun t => x t 1) = fun t => 1 - (1 + Real.exp t)⁻¹ := by
        ext t
        simp only [x, Fin.isValue, ↓reduceIte]
        field_simp [(hden_pos t).ne']
        ring
      change Tendsto (fun t => x t 1) atTop (𝓝 (e1 1))
      rw [hfn]
      simpa [e1] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_zero
  exact isNash_of_tendsto hsol hx0 hpos hlim

/-- Genuine negative boundary test: dropping only `hpos : ∀ i, 0 < x 0 i` in `isNash_of_tendsto`
makes the conclusion false — the constant boundary orbit `x t = e0` solves the replicator equation
for `domA` and converges to `e0`, yet `e0` is not a Nash equilibrium. -/
example :
    IsReplicatorSolution domA (fun _ => e0) ∧
    e0 ∈ simplex (Fin 2) ∧
    Tendsto (fun _ : ℝ => e0) atTop (𝓝 e0) ∧
    ¬ IsNash domA e0 := by
  refine ⟨?_, e0_mem, tendsto_const_nhds, ?_⟩
  · intro i t _
    have h0 : replicatorField domA e0 i = 0 := by
      have hmul : domA *ᵥ e0 = fun j => if j = 1 then 2 else 1 := by
        ext j
        fin_cases j <;> simp [domA, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [replicatorField_apply, hmul]
      fin_cases i <;> simp [e0, dotProduct, Fin.sum_univ_two]
    rw [h0]
    exact hasDerivAt_const t (e0 i)
  · intro hnash
    have hle := (isNash_iff_forall_pure_payoff_le.mp hnash).2 1
    have hmul : domA *ᵥ e0 = fun j => if j = 1 then 2 else 1 := by
      ext j
      fin_cases j <;> simp [domA, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hmul] at hle
    simp only [Fin.isValue, ↓reduceIte, dotProduct, Fin.sum_univ_two, e0,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hle
    norm_num at hle

end DomainsTest.Biology.Ecology.EvolutionaryFolkTheorem
