/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PebblingCompleteEvenThreshold
import MathlibExt.GameTheory.PebblingCompleteOddThreshold
import Mathlib.Tactic.FinCases

/-! Instances of the all-N threshold on `K_n` for even `n`, and why it needs `Even n`. -/

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

example : IsLeast (pebblingAllNTotals (⊤ : SimpleGraph (Fin 6)) 1) 13 :=
  isLeast_pebblingAllNTotals_complete_even 6 le_rfl ⟨3, rfl⟩

-- Every position of `K_6` with 13 pebbles is an N-position, a single pile included.
example : ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 6)) 1) ![13, 0, 0, 0, 0, 0] :=
  (isLeast_pebblingAllNTotals_complete_even 6 le_rfl ⟨3, rfl⟩).1 _ (by decide)

-- Some position of `K_6` with 12 pebbles is a P-position.
example : 12 ∉ pebblingAllNTotals (⊤ : SimpleGraph (Fin 6)) 1 := fun h =>
  absurd ((isLeast_pebblingAllNTotals_complete_even 6 le_rfl ⟨3, rfl⟩).2 h) (by decide)

-- Boundary test: dropping `Even n` breaks the `n + 7` threshold even when `6 ≤ n` holds: for
-- `n = 7` (odd), `7 + 2 = 9` is already an all-N total, so `7 + 7 = 14` is not the least all-N
-- total.
example : ¬ IsLeast (pebblingAllNTotals (⊤ : SimpleGraph (Fin 7)) 1) (7 + 7) := fun h =>
  absurd (h.2 (isLeast_pebblingAllNTotals_complete_odd 7 (by decide) ⟨3, rfl⟩).1) (by decide)
