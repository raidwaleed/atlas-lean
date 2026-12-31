/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.PreheaderSkip

/-!
# Tests for empty preheaders
-/

namespace Cslib.Languages.PreheaderSkip.Tests

private def loop : Program Unit Unit Bool := ⟨(), fun _ => .skip ()⟩

private theorem natural : loop.IsNaturalLoop Set.univ () := by
  refine ⟨?_, (), rfl, ?_, ?_⟩
  · intro w
    exact ⟨[()], by simp [Digraph.IsPathBetween, Digraph.IsWalkBetween, loop]⟩
  · intro p hp
    exact List.mem_of_mem_head? hp.1.2.1
  · intro w
    simp

-- The virtual entry goes through the preheader, but the back edge does not.
example : (loop.insert Set.univ ()).start = none := by simp [loop, Program.insert]

example : (loop.insert Set.univ ()).code (some ()) = .skip (some ()) := by
  simp [loop, Program.insert, Instr.map]

example (s : Unit → Bool) (u : Run (loop.insert Set.univ ()) s) : u.observation = none := by
  obtain ⟨e, he⟩ := skip_contraction loop Set.univ () natural s
  have repeats (i : ℕ) : (e u).val i = .state () s := by
    induction i with
    | zero => exact (e u).property.1
    | succ i ih => rw [(e u).property.2, ih]; rfl
  rw [(he u).2]
  simp [Run.observation, repeats]

-- A redirected edge carries the updated store, not the one before the assignment.
private def write : Program Bool Unit Bool where
  start := false
  code
    | false => .assign () ⟨∅, fun _ => true⟩ true
    | true => .ret ⟨Set.univ, fun s => s ⟨(), trivial⟩⟩

example (s : Unit → Bool) : (write.insert {true} true).step (.state (some false) s) =
    .state none (fun _ => true) := by
  simp [Program.insert, Program.step, write, Expr.value, Instr.map]
  funext x
  cases x
  simp

example (s : Unit → Bool) (u : Run (write.insert {true} true) s) :
    ∃ i, u.val i = .result true := by
  obtain ⟨e, he⟩ := insert_preserves_runs write {true} true s
  obtain ⟨t, _, _, ht⟩ := (he u).1
  refine ⟨t 2, ?_⟩
  rw [ht, (e u).property.2 1, (e u).property.2 0, (e u).property.1]
  simp [write, Program.step, Expr.value, Frame.map]

end Cslib.Languages.PreheaderSkip.Tests
