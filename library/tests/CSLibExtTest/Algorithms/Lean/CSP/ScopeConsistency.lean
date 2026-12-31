/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.CSP.ScopeConsistency
import Mathlib.Tactic.FinCases

open Cslib.Algorithms.Lean.ArcConsistency
open Cslib.MachineLearning.GraphicalModels.BucketElimination
open Cslib.MachineLearning.GraphicalModels.BucketEliminationCSP (BoolSemiring)

namespace CSLibExtTest.Algorithms.Lean.CSP.ScopeConsistency

-- The first two values must differ, and the third must be true.
private def rule : Factor (fun _ : Fin 3 => Option Bool) BoolSemiring where
  scope := Finset.univ
  fn τ := ⟨decide (τ 0 ≠ τ 1 ∧ τ 2 = some true)⟩

private def ternary : FactorNetwork (Fin 3) Bool where
  factors := [rule]
  wellScoped := by
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    intro τ σ h
    exact congrArg rule.fn (funext fun x => h x (Finset.mem_univ x))

-- Two equal values are allowed before the last variable is assigned, but cannot be extended.
example : ¬ ternary.KConsistent (fun _ => Finset.univ) 3 := by
  let τ : Fin 3 → Option Bool := fun x => if x = 2 then none else some false
  have hp : ternary.IsPartialSolution (fun _ => Finset.univ) τ := by
    refine ⟨fun _ _ _ => Finset.mem_univ _, ?_⟩
    intro c hc hs
    obtain rfl := List.mem_singleton.mp hc
    simpa [τ] using hs 2 (Finset.mem_univ _)
  intro h
  rw [FactorNetwork.KConsistent, ite_eq_right (by decide)] at h
  obtain ⟨b, _, hb⟩ := h {0, 1} τ (by decide) (by intro x; fin_cases x <;> decide)
    hp 2 (by decide)
  have hv := hb.2 rule (by simp [ternary]) (by intro x _; fin_cases x <;> simp [τ])
  simpa [rule, τ, BoolSemiring.toBool_one] using congrArg BoolSemiring.val hv

-- A unary constraint can have a feasible value without allowing the entire domain.
private def selfArc : BinaryCSP Unit Bool where
  arcs := [((), ())]
  allowed _ _ a _ := a

example : (FactorNetwork.ofBinary selfArc).StronglyKConsistent (fun _ => Finset.univ) 1 ∧
    ¬ NodeConsistent selfArc (fun _ => Finset.univ) := by
  rw [FactorNetwork.stronglyKConsistent_ofBinary_iff]
  decide

-- The isolated empty domain also prevents strong consistency at every positive level.
example {k : ℕ} (hk : 1 ≤ k) : ∃ P : BinaryCSP Unit Unit, P.arcs = [] ∧
    ¬ (FactorNetwork.ofBinary P).StronglyKConsistent (fun _ => ∅) k := by
  obtain ⟨P, he, _, h⟩ := FactorNetwork.isolated_empty_domain
  exact ⟨P, he, fun hh => h (hh 1 hk)⟩

end CSLibExtTest.Algorithms.Lean.CSP.ScopeConsistency
