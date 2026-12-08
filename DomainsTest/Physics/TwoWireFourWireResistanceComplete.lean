/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.TwoWireFourWireResistanceComplete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for two-wire vs four-wire Kelvin resistance measurement -/

namespace DomainsTest.Physics.TwoWireFourWireResistanceComplete

open PhyslibExt.Circuits.LinearMNAStamping
open WantedExt.Physics

/-- Concrete Kelvin 4-wire measurement (`I = 2`, `Rx = 10`, `r₁ = 1`, `r₂ = 2`, `s₁ = 5`, `s₂ = 7`):
two-wire reading is `V₂ / I = 13 > 10 = Rx`, while four-wire reading is `V₄ / I = 10 = Rx`. -/
example :
    let v : ℝ → Fin 6 → ℝ := fun _ => ![26, 24, 4, 0, 24, 4]
    (v 0 0 - v 0 3) / 2 = 13 ∧
    (v 0 4 - v 0 5) / 2 = 10 ∧
    (10 : ℝ) < (v 0 0 - v 0 3) / 2 := by
  intro v
  let vb : ℝ → Fin 5 → ℝ := fun _ => ![2, 20, 4, 0, 0]
  have hCircuit : satisfiesBranchEquations
      (physicalIncidence
        (![0, 1, 2, 4, 2] : Fin 5 → Fin 6)
        (![1, 2, 3, 1, 5] : Fin 5 → Fin 6))
      Finset.univ ∅ ∅ ∅ ![1, 10, 2, 5, 7] 0 0 0 3
      (fun _ => ![2, 0, 0, -2, 0, 0])
      v vb (fun _ => ![2, 2, 2, 0, 0]) := by
    refine ⟨fun _ => by simp [v], fun _ => ?_, fun _ => ?_, fun _ e _ => ?_,
      fun _ _ h => absurd h (Finset.notMem_empty _),
      fun _ _ h => absurd h (Finset.notMem_empty _),
      fun _ _ h => absurd h (Finset.notMem_empty _)⟩
    · ext e
      fin_cases e <;>
        simp [v, vb, physicalIncidence, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
          MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix] <;>
        norm_num
    · ext n
      fin_cases n <;>
        simp [physicalIncidence, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
          MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix]
    · fin_cases e <;> simp [vb] <;> norm_num
  have h := twoWireFourWire_resistance 2 10 1 2 5 7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) v vb hCircuit 0
  rcases h with ⟨_, _, _, hV2div, hV4div, hlt, _⟩
  refine ⟨by linarith, hV4div, hlt.mpr (by norm_num)⟩

/-- Negative boundary test: dropping `hI : I ≠ 0` allows `I = 0`, where all other hypotheses and
the circuit branch equations hold (with zero potentials and branch voltages), yet `V₄ / I = 0 ≠ Rx`. -/
example :
    ∃ (I Rx r₁ r₂ s₁ s₂ : ℝ) (v : ℝ → Fin 6 → ℝ) (vb : ℝ → Fin 5 → ℝ),
      0 < Rx ∧ 0 ≤ r₁ ∧ 0 ≤ r₂ ∧
      satisfiesBranchEquations
        (physicalIncidence
          (![0, 1, 2, 4, 2] : Fin 5 → Fin 6)
          (![1, 2, 3, 1, 5] : Fin 5 → Fin 6))
        Finset.univ ∅ ∅ ∅ ![r₁, Rx, r₂, s₁, s₂] 0 0 0 3
        (fun _ => ![I, 0, 0, -I, 0, 0])
        v vb (fun _ => ![I, I, I, 0, 0]) ∧
      (v 0 4 - v 0 5) / I ≠ Rx := by
  refine ⟨0, 10, 1, 2, 5, 7, fun _ _ => 0, fun _ _ => 0,
    by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  refine ⟨fun _ => rfl, fun _ => ?_, fun _ => ?_, fun _ e _ => ?_,
    fun _ _ h => absurd h (Finset.notMem_empty _),
    fun _ _ h => absurd h (Finset.notMem_empty _),
    fun _ _ h => absurd h (Finset.notMem_empty _)⟩
  · ext e
    simp [Matrix.mulVec, dotProduct]
  · ext n
    fin_cases n <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  · fin_cases e <;> simp

end DomainsTest.Physics.TwoWireFourWireResistanceComplete
