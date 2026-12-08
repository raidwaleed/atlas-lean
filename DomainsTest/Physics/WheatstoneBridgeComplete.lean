/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.WheatstoneBridgeComplete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace DomainsTest.Physics.WheatstoneBridgeComplete

open PhyslibExt.Circuits.LinearMNAStamping
open WantedExt.Physics

private lemma mk_bridge_eqs (E A B C D : ℝ) (v : Fin 4 → ℝ) (vb i : Fin 5 → ℝ)
    (hv0 : v 0 = 0)
    (hvb0 : vb 0 = v 1 - v 2) (hvb1 : vb 1 = v 2) (hvb2 : vb 2 = v 1 - v 3)
    (hvb3 : vb 3 = v 3) (hvb4 : vb 4 = v 1)
    (hk0 : -i 1 - i 3 - i 4 = 0) (hk1 : i 0 + i 2 + i 4 = 0)
    (hk2 : -i 0 + i 1 = 0)
    (hR0 : vb 0 = A * i 0) (hR1 : vb 1 = B * i 1)
    (hR2 : vb 2 = C * i 2) (hR3 : vb 3 = D * i 3) (hS4 : vb 4 = E) :
    satisfiesBranchEquations
      (physicalIncidence ![1, 2, 1, 3, 1] ![2, 0, 3, 0, 0])
      {0, 1, 2, 3} ∅ ∅ {4} ![A, B, C, D, 0] 0 0 ![0, 0, 0, 0, E]
      0 0 (fun _ => v) (fun _ => vb) (fun _ => i) := by
  refine ⟨fun _ => hv0, fun _ => ?_, fun _ => ?_, fun _ e he => ?_,
    fun _ _ h => (Finset.notMem_empty _ h).elim,
    fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ e he => ?_⟩
  · ext e
    fin_cases e <;>
      simp [physicalIncidence, MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv0] <;>
      linarith
  · ext n
    fin_cases n <;>
      simp [physicalIncidence, MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix,
        Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    · linarith [hk0]
    · linarith [hk1]
    · linarith [hk2]
    · linarith [hk0, hk1, hk2]
  · fin_cases e <;> simp at he ⊢ <;> assumption
  · fin_cases e <;> simp at he ⊢; assumption

/-- Positive nonzero test on an unbalanced bridge (`E = 12, A = 1, B = 2, C = 1, D = 5`):
leg currents are `4` and `2`, midpoint potentials are `8` and `10`, and `Vout 2 3 = -2`. -/
theorem test_unbalanced_bridge :
    let v : Fin 4 → ℝ := ![0, 12, 8, 10]
    let i : Fin 5 → ℝ := ![4, 4, 2, 2, -6]
    v 1 = 12 ∧ i 0 = 4 ∧ i 2 = 2 ∧ v 2 - v 3 = -2 ∧ v 3 - v 2 = 2 := by
  have hb := mk_bridge_eqs 12 1 2 1 5 ![0, 12, 8, 10] ![4, 8, 2, 10, 12] ![4, 4, 2, 2, -6]
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := wheatstoneBridge_outputVoltage 12 1 2 1 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ hb
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · exact h.2.1.1.trans (by norm_num)
  · exact h.2.2.1.1.trans (by norm_num)
  · exact h.2.2.2.2.2.1.trans (by norm_num)
  · have h1 : (![0, 12, 8, 10] : Fin 4 → ℝ) 2 - (![0, 12, 8, 10] : Fin 4 → ℝ) 3 = -2 :=
      h.2.2.2.2.2.1.trans (by norm_num)
    linarith [h.2.2.2.2.2.2.1]

/-- Positive nonzero test on a balanced equal-arm bridge (`E = 10, A = B = C = D = 5`):
both midpoint potentials equal `5` and the differential reading vanishes. -/
theorem test_balanced_bridge :
    let v : Fin 4 → ℝ := ![0, 10, 5, 5]
    v 2 = 5 ∧ v 3 = 5 ∧ v 2 - v 3 = 0 := by
  have hb := mk_bridge_eqs 10 5 5 5 5 ![0, 10, 5, 5] ![5, 5, 5, 5, 10] ![1, 1, 1, 1, -2]
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := wheatstoneBridge_outputVoltage 10 5 5 5 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ hb
  have heq := h.2.2.2.2.2.2.2 ⟨rfl, rfl, rfl⟩
  exact ⟨heq.1.trans (by norm_num), heq.2.1.trans (by norm_num), heq.2.2⟩

/-- Genuine negative boundary test: dropping `0 < A` (`A = -1, B = 1, C = 1, D = 1, E = 0`)
preserves `0 < B`, `0 < C`, `0 < D`, and `satisfiesBranchEquations` on the nonzero state
`v = ![0, 0, 1, 0]`, `i = ![1, 1, 0, 0, -1]`, yet `v 2 = 1 ≠ 0 = E * B / (A + B)`. -/
theorem test_negative_resistance_breaks_voltage_divider :
    let v : Fin 4 → ℝ := ![0, 0, 1, 0]
    let vb : Fin 5 → ℝ := ![-1, 1, 0, 0, 0]
    let i : Fin 5 → ℝ := ![1, 1, 0, 0, -1]
    satisfiesBranchEquations
      (physicalIncidence ![1, 2, 1, 3, 1] ![2, 0, 3, 0, 0])
      {0, 1, 2, 3} ∅ ∅ {4} ![-1, 1, 1, 1, 0] 0 0 ![0, 0, 0, 0, 0]
      0 0 (fun _ => v) (fun _ => vb) (fun _ => i) ∧
      v 2 ≠ (0 : ℝ) * 1 / (-1 + 1) := by
  refine ⟨mk_bridge_eqs 0 (-1) 1 1 1 ![0, 0, 1, 0] ![-1, 1, 0, 0, 0] ![1, 1, 0, 0, -1]
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num⟩

end DomainsTest.Physics.WheatstoneBridgeComplete
