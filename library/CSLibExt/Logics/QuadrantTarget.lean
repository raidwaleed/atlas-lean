/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Basic
public import MathlibExt.Dynamics.EventuallyPeriodicSequence
import Mathlib.Data.Nat.Find

/-!
# Quadrant tilings with a first-column target

The bottom row is part of the tiling conditions. Hitting a target and eventual periodicity
are separate properties of a tiling, neither required for its existence.
-/

@[expose] public section

namespace Cslib.Temporal.QuadrantTarget

/-- **Quadrant tilings with bottom-row restrictions.** For a finite tile type $T$, a tiling
assigns a tile to every point of $\mathbb N^2$. The first coordinate is the column and the
second is the row. Both start at zero. Rightward and upward steps must give ordered pairs in
$H$ and $V$, respectively. The origin takes a tile from $I$ and the rest of row zero takes
tiles from $J$. -/
structure Tiling (T : Type*) [Finite T] (H V : Set (T × T)) (I J : Set T) where
  /-- The tile at each position of the quadrant. -/
  tile : ℕ × ℕ → T
  /-- Horizontal and vertical neighbors in the positive coordinate directions. -/
  adjacent : ∀ i n, (tile (i, n), tile (i + 1, n)) ∈ H ∧ (tile (i, n), tile (i, n + 1)) ∈ V
  /-- The allowed tiles at the origin. -/
  origin : tile (0, 0) ∈ I
  /-- The allowed tiles strictly to the right of the origin on the bottom row. -/
  bottom : ∀ i > 0, tile (i, 0) ∈ J

variable {T : Type*} [Finite T] {H V : Set (T × T)} {I J : Set T} (x : Tiling T H V I J)

/-- A quadrant tiling hits the target $F$ if column zero contains a tile of $F$ at some
row, possibly row zero. One occurrence suffices. -/
def Tiling.Hits (F : Set T) : Prop :=
  ∃ n, x.tile (0, n) ∈ F

/-- A quadrant tiling is eventually periodic in both directions if there are thresholds
$k,l \ge 0$ and periods $p,q > 0$ such that columns $i+p$ and $i$ agree for every $i \ge k$,
and rows $n+q$ and $n$ agree for every $n \ge l$. Equality of entire columns and rows makes
the thresholds and periods uniform in the other coordinate. -/
def Tiling.EventuallyPeriodic : Prop :=
  MetaMathlibExt.IsEventuallyPeriodic (fun i n => x.tile (i, n)) ∧
  MetaMathlibExt.IsEventuallyPeriodic (fun n i => x.tile (i, n))

/-- **Finite test for a first-column hit.** If column zero of a quadrant tiling repeats
with positive period $q$ from row $l$ onwards, it hits $F$ if and only if it hits $F$
before row $l+q$. No horizontal periodicity is needed. Derived here. -/
theorem finite_test_for_periodic_hits (F : Set T) {l q : ℕ} (hq : 0 < q)
    (h : ∀ n ≥ l, x.tile (0, n + q) = x.tile (0, n)) :
    x.Hits F ↔ ∃ n < l + q, x.tile (0, n) ∈ F := by
  classical
  constructor
  · intro hit
    refine ⟨Nat.find hit, ?_, Nat.find_spec hit⟩
    refine lt_of_not_ge fun hn => ?_
    apply Nat.find_min hit (m := Nat.find hit - q) (by omega)
    rw [← h (Nat.find hit - q) (by omega), Nat.sub_add_cancel (by omega)]
    exact Nat.find_spec hit
  · rintro ⟨n, -, hn⟩
    exact ⟨n, hn⟩

end Cslib.Temporal.QuadrantTarget
