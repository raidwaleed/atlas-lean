/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.IsingChainTransferMatrixComplete

open WantedExt.Analysis.IsingChainTransferMatrixWanted

namespace DomainsTest.Physics.IsingChainTransferMatrixComplete

/-- Positive nonzero test: on the `N = 3` periodic Ising chain at `J = 1`, `β = 1`, `h = 0`,
`chainZ 3 1 1 0` equals `tr(T^3) = λ₊^3 + λ₋^3` and agrees with `StatMech.Ising.isingZ` on
`cycleGraph 3`, the nearest-neighbor correlation is `(tanh 1 + tanh² 1) / (1 + tanh³ 1)`,
`magnetization 1 1 0 = 0`, and `0 < corrLength 1 1`. -/
theorem test_ising_chain_positive :
    chainZ 3 1 1 0 = lambdaPlus 1 1 0 ^ 3 + lambdaMinus 1 1 0 ^ 3 ∧
    chainZ 3 1 1 0 = StatMech.Ising.isingZ (SimpleGraph.cycleGraph 3) 1 0 ∧
    gibbsAvg 3 1 1 0 (fun σ => StatMech.Ising.spin σ 0 * StatMech.Ising.spin σ 1) =
      (Real.tanh 1 + Real.tanh 1 ^ 2) / (1 + Real.tanh 1 ^ 3) ∧
    magnetization 1 1 0 = 0 ∧
    0 < corrLength 1 1 := by
  obtain ⟨hfin, hcyc, hthermo⟩ := ising_chain_transfer_matrix_solution
  obtain ⟨hZtr, htr, _, _, _, hcorr⟩ := hfin 3 (by norm_num) 1 0 1 (by norm_num)
  obtain ⟨_, hZcyc⟩ := hcyc 0 0 1
  obtain ⟨_, _, _, _, hmag0, _, hxi⟩ := hthermo 1 0 1 (by norm_num)
  refine ⟨hZtr.trans htr, hZcyc, ?_, hmag0, hxi one_ne_zero⟩
  have h1 := hcorr 0 1 (by norm_num)
  simpa [reducedCoupling] using h1

/-- Genuine negative boundary test:
1. Dropping ONLY `J ≠ 0` (`J = 0`, `β = 1 > 0`) makes `corrLength 0 1 = 0`, refuting
   `0 < corrLength 0 1`.
2. Dropping ONLY `3 ≤ N` (`N = 2`, `h = 0`, all-up spin configuration `σ ≡ true`) gives
   `chainEnergy 2 1 0 σ = -2 ≠ -1 = StatMech.Ising.hamiltonian (cycleGraph 2) 0 σ`,
   because `chainEnergy` double-counts the single bond of `cycleGraph 2`. -/
theorem test_ising_chain_negative_boundaries :
    ¬ (0 < corrLength 0 1) ∧
    chainEnergy 2 1 0 (fun _ => true) ≠
      StatMech.Ising.hamiltonian (SimpleGraph.cycleGraph 2) 0 (fun _ => true) := by
  constructor
  · simp [corrLength]
  · have h1 : chainEnergy 2 1 0 (fun _ => true) = -2 := by
      simp [chainEnergy, StatMech.Ising.spin]
    have h2 : StatMech.Ising.hamiltonian (SimpleGraph.cycleGraph 2) 0 (fun _ => true) = -1 := by
      unfold StatMech.Ising.hamiltonian
      have hedge : (SimpleGraph.cycleGraph 2).edgeFinset = {s((0 : Fin 2), 1)} := by
        ext e
        induction e with
        | h a b =>
          fin_cases a <;> fin_cases b <;>
            simp [SimpleGraph.mem_edgeFinset, SimpleGraph.cycleGraph_adj, Sym2.eq_swap]
      rw [hedge]
      simp [StatMech.Ising.bond_mk, StatMech.Ising.spin]
    rw [h1, h2]
    norm_num

end DomainsTest.Physics.IsingChainTransferMatrixComplete
