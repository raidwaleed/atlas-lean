/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  CSLibExt.TheoryOfComputation.PromiseConstraintSatisfactionBasicintegerprogramfeasibleIffHomexists

/-! # Tests for the basic integer program of a homomorphism problem -/

namespace CSLibExtTest.TheoryOfComputation.BasicIntegerProgram

open MetaMathlibExt.Complexity.CSP MetaMathlibExt.Complexity.PCSP

private def path : FinRelStruct := graphTemplate 3 [(0, 1), (1, 2)]

private def edge : FinRelStruct := graphTemplate 2 [(0, 1)]

private def doubled : FinRelStruct := graphTemplate 2 [(0, 1), (0, 1)]

private def edgeless : FinRelStruct := graphTemplate 2 []

private def triangle : FinRelStruct := graphTemplate 3 [(0, 1), (1, 2), (0, 2)]

private theorem path_wf : StructWellFormed path := by
  unfold path graphTemplate StructWellFormed SigWellFormed
  decide

private theorem edge_wf : TemplateWellFormed edge := by
  unfold edge graphTemplate TemplateWellFormed StructWellFormed SigWellFormed
  decide

private theorem doubled_wf : TemplateWellFormed doubled := by
  unfold doubled graphTemplate TemplateWellFormed StructWellFormed SigWellFormed
  decide

private theorem edgeless_wf : TemplateWellFormed edgeless := by
  unfold edgeless graphTemplate TemplateWellFormed StructWellFormed SigWellFormed
  decide

private theorem triangle_wf : StructWellFormed triangle := by
  unfold triangle graphTemplate StructWellFormed SigWellFormed
  decide

-- A path on three vertices is bipartite, so its program over an edge is feasible.
example : ∃ x y, IsBasicIntegerProgramSolution path edge x y :=
  (basicIntegerProgramFeasible_iff_homExists path edge path_wf edge_wf rfl).mpr
    ⟨fun v => v % 2, by unfold path edge graphTemplate IsHom; decide⟩

-- An explicit solution, which sends every tuple of the path to its image, gives a homomorphism.
example : HomExists path edge :=
  (basicIntegerProgramFeasible_iff_homExists path edge path_wf edge_wf rfl).mp
    ⟨fun v a => if v % 2 = a then 1 else 0, fun _ s t => if s.map (· % 2) = t then 1 else 0, by
      unfold path edge graphTemplate IsBasicIntegerProgramSolution
      decide⟩

-- A triangle is not bipartite, so its program over an edge is infeasible.
example : ¬ ∃ x y, IsBasicIntegerProgramSolution triangle edge x y := by
  rw [basicIntegerProgramFeasible_iff_homExists triangle edge triangle_wf edge_wf rfl]
  rintro ⟨f, hv, -, ht⟩
  have h (u v : ℕ) (hm : [u, v] ∈ triangle.2.2.getD 0 []) : f u ≠ f v := by
    have hi : [f u, f v] ∈ [[0, 1], [1, 0]] := ht 0 Nat.zero_lt_one _ hm
    simp only [List.mem_cons, List.cons.injEq, List.not_mem_nil, or_false, and_true] at hi
    omega
  have h01 := h 0 1 (by decide)
  have h12 := h 1 2 (by decide)
  have h02 := h 0 2 (by decide)
  have h0 : f 0 < 2 := hv 0 (by decide)
  have h1 : f 1 < 2 := hv 1 (by decide)
  have h2 : f 2 < 2 := hv 2 (by decide)
  omega

-- Repeated target tuples count once: a duplicated edge leaves the solution feasible (each
-- normalization sum remains one, and each coordinate sum matches `x`).
example : HomExists path doubled :=
  (basicIntegerProgramFeasible_iff_homExists path doubled path_wf doubled_wf rfl).mp
    ⟨fun v a => if v % 2 = a then 1 else 0, fun _ s t => if s.map (· % 2) = t then 1 else 0, by
      unfold path doubled graphTemplate IsBasicIntegerProgramSolution
      decide⟩

-- With no target tuple, a single relation tuple already makes the program infeasible.
example : ¬ ∃ x y, IsBasicIntegerProgramSolution edge edgeless x y := by
  rw [basicIntegerProgramFeasible_iff_homExists edge edgeless edge_wf edgeless_wf rfl]
  rintro ⟨f, -, -, ht⟩
  exact List.not_mem_nil (ht 0 Nat.zero_lt_one [0, 1] (by decide))

end CSLibExtTest.TheoryOfComputation.BasicIntegerProgram
