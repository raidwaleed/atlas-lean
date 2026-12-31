/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianPathChordalBipartite
import CSLibExt.Complexity.NPComplete.HamiltonianPathChordalBipartiteMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to HAMILTONIAN PATH on chordal bipartite graphs

Tests in this file:
- The public reduction theorem has the required type.
- Together with membership in NP it gives NP-completeness of the same decision problem.
- One polynomial-time map accepts a satisfiable formula and rejects an unsatisfiable formula and
  a bit string that encodes no formula.
- The image of a satisfiable formula decodes to a chordal bipartite graph with a Hamiltonian path.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianPathChordalBipartite

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance HamiltonianPathUndirectedFeasible)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathChordalBipartite

/-- The public reduction theorem has the required type. -/
example : Cslib.Complexity.PolyManyOneRed satDec hamiltonianPathChordalBipartiteDec :=
  satDec_polyManyOneRed_hamiltonianPathChordalBipartite

/-- Membership in NP and the reduction have the same decision problem. -/
example : Cslib.Complexity.NPComplete hamiltonianPathChordalBipartiteDec :=
  .mk hamiltonianPathChordalBipartite_mem_NP (.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_hamiltonianPathChordalBipartite)

/-- One polynomial-time map accepts the formula `x₀ ∧ ¬x₁`, and rejects `x₀ ∧ ¬x₀` and a bit string
that encodes no formula. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    hamiltonianPathChordalBipartiteDec (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
    hamiltonianPathChordalBipartiteDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    hamiltonianPathChordalBipartiteDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_hamiltonianPathChordalBipartite
  refine ⟨f, hp, ?_⟩
  rw [← hf, ← hf, ← hf, satDec_encodeCNF, Bool.eq_false_iff]
  refine ⟨⟨fun v => v == 0, by simp⟩, fun h => ?_, satDec_of_decodeCNF_eq_none rfl⟩
  have := (satDec_encodeCNF [[(0, true)], [(0, false)]]).mp h
  simp [CNFSat] at this

/-- The image of the satisfiable formula `x₀ ∧ ¬x₁` decodes to a chordal bipartite graph with a
Hamiltonian path. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    ∃ i : HamiltonianPathUndirectedInstance,
      bitDecode (f (encodeCNF [[(0, true)], [(1, false)]])) = some i ∧ WellFormed i ∧
        HamiltonianPathUndirectedFeasible i := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_hamiltonianPathChordalBipartite
  refine ⟨f, hp, ?_⟩
  have h := (hf _).symm.trans ((satDec_encodeCNF [[(0, true)], [(1, false)]]).mpr
    ⟨fun v => v == 0, by simp⟩)
  unfold hamiltonianPathChordalBipartiteDec at h
  cases hi : bitDecode (α := HamiltonianPathUndirectedInstance)
      (f (encodeCNF [[(0, true)], [(1, false)]])) with
  | none => simp [hi] at h
  | some i => exact ⟨i, rfl, by simpa [hi] using h⟩

end CSLibExtTest.Complexity.NPComplete.HamiltonianPathChordalBipartite
