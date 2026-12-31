/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.Machines.ScannedCells

/-! # Initial scans, soundness and revisits -/

open MathlibExt MathlibExt.StorageMachine Set

private def stop (k : ℕ) : StorageMachine Bool (Fin 1) (Fin 1) k where
  initial := 0
  blank := 0
  accepting := univ
  halting := univ
  actions := fun _ _ _ => ∅
  moves := by simp

private lemma initialRun (k : ℕ) (x : List Bool) : (stop k).Run x 0 (fun _ => 0) 0 := by
  refine ⟨fun _ => 0, fun _ _ _ => 0, rfl, rfl, rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro r _
    exact ⟨le_rfl, by change (0 : ℤ) ≤ x.length + 1; omega⟩
  · simp

example : MeasurableBound Bool (fun _ => 1) := by
  refine ⟨1, 1, stop 1, by simp [stop], fun x =>
    ⟨0, _, _, initialRun 1 x, mem_univ _, fun j => ?_⟩⟩
  simp [counted, visited]

-- Even the empty word costs one cell on the sole tape.
example : ¬ (stop 1).AcceptsWithin (fun _ => 0) univ := by
  intro h
  obtain ⟨n, q, p, -, -, hc⟩ := h.1 [] (mem_univ _)
  have hp : 0 < (visited n p 0).card := Finset.card_pos.mpr (by simp [visited])
  have : ((visited n p 0).card : ℤ) ≤ 0 := hc 0
  omega

-- An over-budget accepting run still violates soundness for the empty language.
example : ¬ (stop 1).AcceptsWithin (fun _ => 0) ∅ :=
  fun h => notMem_empty _ (h.2 [] 0 _ _ (initialRun 1 []) (mem_univ _))

example : (stop 0).AcceptsWithin (fun _ => 0) univ spanCost := by
  apply (scanned_cells_span_acceptance 0 (stop 0).initial (stop 0).blank (stop 0).accepting
    (stop 0).halting (fun _ => 0) univ (stop 0).actions (stop 0).moves).2.1.mp
  exact ⟨fun x _ => ⟨0, _, _, initialRun 0 x, mem_univ _, fun j => Fin.elim0 j⟩,
    fun _ _ _ _ _ _ => mem_univ _⟩

example :
    let h := fun r (_ : Fin 1) => if r = 1 then (-1 : ℤ) else if r = 3 then 1 else 0
    counted 3 h 0 = 3 ∧ spanCost 3 h 0 = 3 := by decide
