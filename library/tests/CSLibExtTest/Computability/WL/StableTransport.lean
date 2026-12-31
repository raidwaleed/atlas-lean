/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.WL.StableTransport

/-!
# Tuple comparisons within and across graphs

Check the same-graph case, the single-coordinate case, and two distinct graphs on `Fin 2`.
-/

open CSLibExt.Computability.WLIdentification
open Function

namespace CSLibExtTest.Computability.WL

example (k : ℕ) (hk : 1 ≤ k) (G : Graph) (r : ℕ) (v w : Fin k → Fin G.order)
    (h : tupleColor G k (r + 1) v = tupleColor G k (r + 1) w) (π : Equiv.Perm (Fin k)) :
    ∃ e : Equiv.Perm (Fin G.order), ∀ z i,
      tupleColor G k r (update (v ∘ π) i z) = tupleColor G k r (update (w ∘ π) i (e z)) :=
  ((replacement_bijection k hk G G r _ _).mp (tupleColor_permute k hk G G _ v w h π)).2

example (G H : Graph) (v : Fin 1 → Fin G.order) (w : Fin 1 → Fin H.order)
    (h : tupleColor G 1 1 v = tupleColor H 1 1 w) : G.order = H.order := by
  obtain ⟨e, _⟩ := ((replacement_bijection 1 le_rfl G H 0 v w).mp h).2
  simpa using Fintype.card_congr e

-- Equal vertex types do not collapse the tags: one graph has the edge and the other does not.
example : let G := Graph.mk 2 ⊥
    let H := Graph.mk 2 ⊤
    taggedColor G H 2 0 (.inl id) ≠ taggedColor G H 2 0 (.inr id) := by
  intro G H he
  have h := congrArg (fun c : (Fin 2 → Fin 2 → Bool) × (Fin 2 → Fin 2 → Bool) => c.2 0 1) he
  change false = true at h
  contradiction

example (k : ℕ) (hk : 1 ≤ k) (G H : Graph) (s : ℕ)
    (hs : ∀ v w, tupleColor G k s v = tupleColor G k s w →
      tupleColor G k (s + 1) v = tupleColor G k (s + 1) w)
    (h : ∃ v w, tupleColor G k (s + k + 1) v = tupleColor H k (s + k + 1) w) :
    tupleHistogram G k 0 = tupleHistogram H k 0 ∧
      ∀ v w, tupleColor H k s v = tupleColor H k s w →
        tupleColor H k (s + 1) v = tupleColor H k (s + 1) w := by
  refine ⟨tupleHistogram_eq_of_match k hk G H s hs h 0, fun v w hvw => ?_⟩
  exact one_sided_stability k hk G H s hs h (s + 1) (Nat.le_succ s) (.inr v) (.inr w) hvw

end CSLibExtTest.Computability.WL
