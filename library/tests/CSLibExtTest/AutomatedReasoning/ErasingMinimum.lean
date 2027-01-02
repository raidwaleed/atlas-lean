/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.ErasingMinimum
import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.LengthMinimalWordSolutions

/-! # Erasing and nonerasing minima can differ -/

open Cslib.AutomatedReasoning.StringConstraints ErasingMinimum

-- The only possible image of the variable in X = ε is the empty word.
example {A : Type*} : ∃ σ, minimal (⟨[.inr ()], []⟩ : WordEq A Unit) σ :=
  (exists_minimal_erasing_solution _).mp ⟨fun _ => [], rfl⟩

-- In X = X a one-letter word is shortest among nonerasing solutions, but not overall.
example :
    let e : WordEq Bool Unit := ⟨[.inr ()], [.inr ()]⟩
    let σ := fun _ : Unit => [true]
    e.IsLengthMinimal σ ∧ ¬ minimal e σ := by
  intro e σ
  refine ⟨⟨⟨rfl, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨⟩
    simp [WordEq.Occurs, e, σ]
  · intro τ hτ
    have h := (hτ.2 ()).mpr (by simp [WordEq.Occurs, e])
    simpa [evalWord, e, σ] using Nat.succ_le_of_lt (List.length_pos_iff.mpr h)
  · intro h
    exact Nat.not_succ_le_zero 0 (h.2 (fun _ => []) rfl)

-- In aX = a, the other variable may have an arbitrary image.
example (w : List Bool) :
    minimal (⟨[.inl true, .inr false], [.inl true]⟩ : WordEq Bool Bool)
      (fun i => if i then w else []) := by
  refine ⟨rfl, fun τ hτ => ?_⟩
  rw [hτ]
  exact le_rfl
