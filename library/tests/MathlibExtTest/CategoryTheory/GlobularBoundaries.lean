/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.GlobularBoundaries

/-! # Tests for finite and unrestricted globular sets -/

namespace GlobularSetTest

/-- Parallel cells with distinct source and target in every available positive dimension. -/
private def parallel (m : ℕ∞) : GlobularSet m where
  Cell _ _ := Bool
  face _ _ b _ := b
  globularity _ _ _ _ := rfl

/-- There are no face maps to supply in dimension zero. -/
private def vertices : GlobularSet 0 where
  Cell _ _ := ℕ
  face n h _ _ := (Nat.not_succ_le_zero n (ENat.natCast_le_natCast.mp h)).elim
  globularity n h _ _ := (Nat.not_succ_le_zero (n + 1) (ENat.natCast_le_natCast.mp h)).elim

example (x : ℕ) : (vertices.source 0 0 (h := le_rfl) x, vertices.target 0 0 (h := le_rfl) x) =
    (x, x) := rfl

/-- A mixed word from the top of a 3-globular set ends in a source, not a target. -/
example (x : Bool) :
    (parallel 3).descend 0 (fun i => decide (i ≠ 0)) 3 (h := le_rfl) x = false ∧
      (parallel 3).target 0 3 (h := le_rfl) x = true :=
  ⟨(parallel 3).descend_eq 0 3 (fun i => decide (i ≠ 0)) (h := le_rfl) x, rfl⟩

/-- In an unrestricted globular set the last target wins for any positive length. -/
example (k : ℕ) (b : ℕ → Bool) (hb : b 0 = true) (x : Bool) :
    (parallel ⊤).descend 2 b (k + 1) (h := le_top) x =
      (parallel ⊤).target 2 (k + 1) (h := le_top) x := by
  simpa only [hb, ite_true] using (parallel ⊤).descend_eq 2 (k + 1) b (h := le_top) x

/-- A label carried unchanged by both faces. -/
private def labelled (m : ℕ∞) : GlobularSet m where
  Cell _ _ := Bool × ℕ
  face _ _ b x := (b, x.2)
  globularity _ _ _ _ := rfl

/-- Forget the label on each pair of parallel cells. -/
private def forget (m : ℕ∞) : (labelled m).Hom (parallel m) where
  app _ _ x := x.1
  map_face _ _ _ _ := rfl

example (p k : ℕ) (b : ℕ → Bool) (x : Bool × ℕ) :
    ((labelled ⊤).descend p b k (h := le_top) x).1 =
      (parallel ⊤).descend p b k (h := le_top) x.1 :=
  (forget ⊤).map_descend p k b (h := le_top) x

end GlobularSetTest
