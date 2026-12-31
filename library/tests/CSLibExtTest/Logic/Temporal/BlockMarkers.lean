/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.Temporal.BlockMarkers

/-!
# Tests for synchronized trace blocks
-/

namespace Cslib.HyperLTL.BlockMarkers.Tests

open HMuWanted

-- With no data bits the word repeats 110, not 11.
example (t : Trace (Fin 0)) (j : ℕ) :
    (0 : Fin 1) ∈ encode (Equiv.refl _) 0 t j ↔ j % 3 < 2 := by
  simp [encode, width]

-- The only source bit in a block of length five is at offset three.
example (t : Trace (Fin 1)) (k : ℕ) :
    0 ∈ t k ↔ (1 : Fin 2) ∈ encode (Equiv.refl _) 1 t (5 * k + 3) :=
  (range_and_decoding (Equiv.refl _) (Equiv.refl _) 1).2.2 t |>.2.1 k 0

private def now : Prefix (SynchronousBody (Fin 1)) 0 :=
  .forallPath (.matrix (.until (.neg (.atom 0 0)) (.atom 0 0)))

-- On the empty trace set, the first universal quantifier is vacuous.
example : hyperLTLSatisfies ∅ (translate (Equiv.refl _) (Equiv.refl (Fin 2)) 0 now) Fin.elim0 := by
  apply ((exact_translation (Equiv.refl _) (Equiv.refl _) 0 now).2.2 ∅).1.mpr
  exact ⟨∅, by simp [now, hyperLTLSatisfies], by simp⟩

-- An until witness at the current position needs no earlier left operand.
example (t : Trace (Fin 1)) (h : 0 ∈ t 0) :
    hyperLTLSatisfies {encode (Equiv.refl _) (0 : Fin 2) t}
      (translate (Equiv.refl _) (Equiv.refl _) 0 now) Fin.elim0 := by
  apply ((exact_translation (Equiv.refl _) (Equiv.refl _) 0 now).2.2 _).1.mpr
  refine ⟨{t}, ?_, by simp⟩
  simp only [now, hyperLTLSatisfies, Set.mem_singleton_iff, forall_eq]
  exact ⟨0, by simpa [synchronousDenote] using h, by simp⟩

-- A second target proposition at even a single position rules out a model.
example (S : Set (Trace (Fin 2))) (w : Trace (Fin 2)) (hw : w ∈ S) (h : 1 ∈ w 3) :
    ¬hyperLTLSatisfies S (translate (Equiv.refl _) (Equiv.refl _) 0 now) Fin.elim0 := by
  intro hs
  have bad := ((exact_translation (Equiv.refl _) (Equiv.refl _) 0 now).2.2 S).2 hs w hw 3 h
  exact (by decide : (1 : Fin 2) ≠ 0) bad

end Cslib.HyperLTL.BlockMarkers.Tests
