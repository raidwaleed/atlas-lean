/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ENat.Basic

/-!
# Globular sets and iterated boundaries

`GlobularSet ⊤` has cells in all natural dimensions. For `m : ℕ`, `GlobularSet m` has
cells only in dimensions `0` through `m`. A face is a source for `false` and a target for
`true`. The same boundary operations and maps work for either dimension bound.
-/

@[expose] public section

universe u v

/-- A globular set up to dimension `m`, with `m = ⊤` for an unrestricted globular set. -/
structure GlobularSet (m : ℕ∞) where
  /-- The type of `n`-cells, defined only for `n ≤ m`. -/
  Cell (n : ℕ) (h : (n : ℕ∞) ≤ m) : Type u
  /-- The source (`false`) and target (`true`) from dimension `n + 1` to `n`. -/
  face (n : ℕ) {h : ↑(n + 1) ≤ m} (b : Bool) :
    Cell (n + 1) h → Cell n ((ENat.natCast_le_natCast.mpr (Nat.le_succ n)).trans h)
  /-- The source and target of each cell have the same source and the same target. -/
  globularity (n : ℕ) {h : ↑(n + 2) ≤ m} (b : Bool) (x : Cell (n + 2) h) :
    face n b (face (n + 1) false x) = face n b (face (n + 1) true x)

namespace GlobularSet

variable {m : ℕ∞} (X : GlobularSet.{u} m)

/-- Descend `k` dimensions to dimension `p`. The choice `b i` selects the face into
level `p + i`, so the last face applied is `b 0` when `k` is positive. -/
def descend (p : ℕ) (b : ℕ → Bool) :
    (k : ℕ) → {h : ↑(p + k) ≤ m} → X.Cell (p + k) h →
      X.Cell p ((ENat.natCast_le_natCast.mpr (Nat.le_add_right p k)).trans h)
  | 0, _, x => x
  | k + 1, _, x => descend p b k (X.face (p + k) (b k) x)

/-- The `p`-source of a `(p + k)`-cell, applying source `k` times and doing nothing for `k = 0`. -/
def source (p k : ℕ) {h : ↑(p + k) ≤ m} (x : X.Cell (p + k) h) :
    X.Cell p ((ENat.natCast_le_natCast.mpr (Nat.le_add_right p k)).trans h) :=
  X.descend p (fun _ => false) k x

/-- The `p`-target of a `(p + k)`-cell, applying target `k` times and doing nothing for `k = 0`. -/
def target (p k : ℕ) {h : ↑(p + k) ≤ m} (x : X.Cell (p + k) h) :
    X.Cell p ((ENat.natCast_le_natCast.mpr (Nat.le_add_right p k)).trans h) :=
  X.descend p (fun _ => true) k x

private lemma face_face (n : ℕ) {h : ↑(n + 2) ≤ m} (b c d : Bool) (x : X.Cell (n + 2) h) :
    X.face n b (X.face (n + 1) c x) = X.face n b (X.face (n + 1) d x) := by
  cases c <;> cases d
  · rfl
  · exact X.globularity n b x
  · exact (X.globularity n b x).symm
  · rfl

/-- A nonempty composite ending in a source is the iterated source, and one ending in a
target is the iterated target. At length zero both sides are the identity. -/
theorem descend_eq (p k : ℕ) (b : ℕ → Bool) {h : ↑(p + k) ≤ m} (x : X.Cell (p + k) h) :
    X.descend p b k x = if b 0 then X.target p k x else X.source p k x := by
  suffices X.descend p b k x = X.descend p (fun _ => b 0) k x by
    rw [this]
    cases b 0 <;> rfl
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [descend, ih, descend]
    cases k with
    | zero => rfl
    | succ k =>
      rw [descend, descend]
      apply congrArg
      exact X.face_face (p + k) (b 0) (b (k + 1)) (b 0) x

/-- A map of globular sets of the same height preserves both source and target at each
available dimension. -/
structure Hom (Y : GlobularSet.{v} m) where
  /-- The function on `n`-cells. -/
  app (n : ℕ) {h : (n : ℕ∞) ≤ m} : X.Cell n h → Y.Cell n h
  /-- The square for each of the two face maps commutes. -/
  map_face (n : ℕ) {h : ↑(n + 1) ≤ m} (b : Bool) (x : X.Cell (n + 1) h) :
    app n (X.face n b x) = Y.face n b (app (n + 1) x)

variable {X} {Y : GlobularSet.{v} m}

/-- A map of globular sets commutes with every composite of sources and targets. -/
theorem Hom.map_descend (f : Hom X Y) (p k : ℕ) (b : ℕ → Bool) {h : ↑(p + k) ≤ m}
    (x : X.Cell (p + k) h) :
    f.app p (X.descend p b k x) = Y.descend p b k (f.app (p + k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [descend, ih, f.map_face, descend]
    rfl

end GlobularSet
