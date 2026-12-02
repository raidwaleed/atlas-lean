/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SetFamily.SpreadDisjointLowerBound
import MathlibExt.Combinatorics.SetFamily.SpreadDisjointMembers
import Mathlib.Tactic.NormNum

/-! # Tests for spread lower bounds without `r` pairwise disjoint members -/

open Finset SetFamily

namespace MathlibExtTest.Combinatorics.SetFamily.SpreadDisjointLowerBound

-- Small concrete instance: `r = 2`, `h = 2`, `M = 4` (`w = 5`, `n = 8`, `κ = 8 / 5 = 1.6`).
example :
    ∃ (n : ℕ) (F : Multiset (Finset (Fin n))) (κ : Set.Ioi (1 : ℝ)),
      F ≠ 0 ∧ (∀ A ∈ F, #A = 5) ∧ (∀ A ∈ F, A.Nonempty) ∧
      IsRelSpread F κ ∧ (κ : ℝ) = 8 / 5 ∧
      ¬ ∃ G : Finset (Finset (Fin n)), #G = 2 ∧ (∀ A ∈ G, A ∈ F) ∧
          (G : Set (Finset (Fin n))).PairwiseDisjoint id := by
  obtain ⟨n, F, κ, hF, hu, hne, hsp, hκ, hnd⟩ :=
    exists_uniform_noPairwiseDisjoint_isRelSpread (r := 2) (h := 2) (M := 4)
      le_rfl le_rfl (by decide)
  exact ⟨n, F, κ, hF, hu, hne, hsp, by rw [hκ]; norm_num, hnd⟩

-- Unbounded spread barrier against `exists_pairwiseDisjoint_of_isRelSpread`:
-- even at `r = 2`, a relatively `1000`-spread nonzero intersecting uniform family exists,
-- forcing any universal threshold `κ` in `exists_pairwiseDisjoint_of_isRelSpread` to grow with `ℓ`.
example :
    ∃ (n w : ℕ) (F : Multiset (Finset (Fin n))) (κ : Set.Ioi (1 : ℝ)),
      F ≠ 0 ∧ (∀ A ∈ F, #A = w) ∧ (∀ A ∈ F, A.Nonempty) ∧
      (∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B) ∧
      IsRelSpread F κ ∧ (1000 : ℝ) < (κ : ℝ) :=
  exists_intersecting_uniform_isRelSpread_gt 1000

-- Compatibility check: combining the lower bound with `exists_pairwiseDisjoint_of_isRelSpread`
-- forces `64 * 2 * (Nat.log 2 w + 1) > κ` for any intersecting `w`-uniform `κ`-spread witness.
example (C : ℝ) :
    ∃ (n w : ℕ) (F : Multiset (Finset (Fin n))) (κ : Set.Ioi (1 : ℝ)),
      F ≠ 0 ∧ IsRelSpread F κ ∧ C < (κ : ℝ) ∧ (κ : ℝ) < 64 * 2 * (Nat.log 2 w + 1) := by
  obtain ⟨n, w, F, κ, hF, hu, hne, hint, hsp, hC⟩ :=
    exists_intersecting_uniform_isRelSpread_gt C
  refine ⟨n, w, F, κ, hF, hsp, hC, ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨G, hGcard, hGF, hGdisj⟩ :=
    exists_pairwiseDisjoint_of_isRelSpread (r := 2) (ℓ := w) hF hne
      (fun A hA => (hu A hA).le) hsp hge
  obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.1 (by omega : 1 < #G)
  exact hint A (hGF A hA) B (hGF B hB) (hGdisj hA hB hAB)

end MathlibExtTest.Combinatorics.SetFamily.SpreadDisjointLowerBound
