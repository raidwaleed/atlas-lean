/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# A five-port device for three-coloring

Three internally disjoint paths of lengths three, three and two meet at two
junctions. Require different colors on incident edges, including a dangling edge at
each of the five internal vertices. Exactly one boundary pair is monochromatic, and
the other pair misses precisely the color of the fifth port.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs.Pole

/-- A triangle uses three different colors. -/
@[expose] public def Tri (x y z : Fin 3) : Prop := x ≠ y ∧ y ≠ z ∧ z ≠ x

/-- For five colors in `Fin 3`, one of the first two pairs is monochromatic while the
other pair and the last color are pairwise distinct. -/
@[expose] public def Signature (a b c d s : Fin 3) : Prop :=
  (a = b ∧ Tri c d s) ∨ (Tri a b s ∧ c = d)

private instance instDecidableTri (x y z : Fin 3) : Decidable (Tri x y z) := by
  unfold Tri
  infer_instance

private instance instDecidableSignature (a b c d s : Fin 3) : Decidable (Signature a b c d s) := by
  unfold Signature
  infer_instance

-- Index the six color orders at a three-edge junction. The other five colors are
-- determined by the two junctions and the two middle edges of the longer paths.
private def fstColor (i : Fin 6) : Fin 3 := ![0, 0, 1, 1, 2, 2] i
private def sndColor (i : Fin 6) : Fin 3 := ![1, 2, 0, 2, 0, 1] i
private def thdColor (i : Fin 6) : Fin 3 := ![2, 1, 2, 0, 1, 0] i
private def missing (x y : Fin 3) : Fin 3 := -(x + y)

private theorem tri_iff : ∀ x y z : Fin 3, Tri x y z ↔ x ≠ y ∧ z = missing x y := by
  decide +kernel

private theorem orders : ∀ x y z : Fin 3, Tri x y z ↔
    ∃ i, x = fstColor i ∧ y = sndColor i ∧ z = thdColor i := by
  decide +kernel

private def fits (i j : Fin 6) (p q : Fin 3) : Prop :=
  fstColor i ≠ p ∧ p ≠ fstColor j ∧ sndColor i ≠ q ∧ q ≠ sndColor j ∧ thdColor i ≠ thdColor j

private instance instDecidableFits (i j : Fin 6) (p q : Fin 3) : Decidable (fits i j p q) := by
  unfold fits
  infer_instance

set_option maxHeartbeats 1000000 in
-- The kernel checks all pairs of junction orders and both middle-edge colors.
private theorem sound : ∀ (i j : Fin 6) (p q : Fin 3), fits i j p q →
    Signature (missing p (fstColor j)) (missing (sndColor i) q) (missing (fstColor i) p)
      (missing q (sndColor j)) (missing (thdColor i) (thdColor j)) := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- The search for an extension is repeated for each admissible boundary tuple.
private theorem complete : ∀ a b c d s : Fin 3, Signature a b c d s →
    ∃ i j p q, fits i j p q ∧ a = missing p (fstColor j) ∧ b = missing (sndColor i) q ∧
      c = missing (fstColor i) p ∧ d = missing q (sndColor j) ∧
      s = missing (thdColor i) (thdColor j) := by
  decide +kernel

/-- A boundary assignment of three colors to the five ports satisfies `Signature` exactly
when it extends to the eight internal edges with three different colors at each junction. -/
public theorem extend (a b c d s : Fin 3) : Signature a b c d s ↔
    ∃ u v w x y z p q : Fin 3, Tri u v w ∧ Tri x y z ∧ Tri u p c ∧ Tri p x a ∧
      Tri v q b ∧ Tri q y d ∧ Tri w z s := by
  constructor
  · intro h
    obtain ⟨i, j, p, q, ⟨h₁, h₂, h₃, h₄, h₅⟩, rfl, rfl, rfl, rfl, rfl⟩ := complete _ _ _ _ _ h
    exact ⟨_, _, _, _, _, _, p, q, (orders _ _ _).mpr ⟨i, rfl, rfl, rfl⟩,
      (orders _ _ _).mpr ⟨j, rfl, rfl, rfl⟩, (tri_iff _ _ _).mpr ⟨h₁, rfl⟩,
      (tri_iff _ _ _).mpr ⟨h₂, rfl⟩, (tri_iff _ _ _).mpr ⟨h₃, rfl⟩,
      (tri_iff _ _ _).mpr ⟨h₄, rfl⟩, (tri_iff _ _ _).mpr ⟨h₅, rfl⟩⟩
  · rintro ⟨u, v, w, x, y, z, p, q, hi, hj, hc, ha, hb, hd, hs⟩
    obtain ⟨i, rfl, rfl, rfl⟩ := (orders _ _ _).mp hi
    obtain ⟨j, rfl, rfl, rfl⟩ := (orders _ _ _).mp hj
    obtain ⟨h₁, rfl⟩ := (tri_iff _ _ _).mp hc
    obtain ⟨h₂, rfl⟩ := (tri_iff _ _ _).mp ha
    obtain ⟨h₃, rfl⟩ := (tri_iff _ _ _).mp hb
    obtain ⟨h₄, rfl⟩ := (tri_iff _ _ _).mp hd
    obtain ⟨h₅, rfl⟩ := (tri_iff _ _ _).mp hs
    exact sound i j p q ⟨h₁, h₂, h₃, h₄, h₅⟩

/-- Two colors in `Fin 3` are equal exactly when they extend to a proper three-coloring
of a diamond whose opposite, nonadjacent vertices carry those colors. -/
public theorem diamond : ∀ a b : Fin 3, a = b ↔ ∃ x y, Tri a x y ∧ Tri b x y := by
  decide +kernel

/-- In a palette of three colors, a triple with three distinct entries is determined by
its first two entries. -/
public theorem Tri.unique {x y s t : Fin 3} (hs : Tri x y s) (ht : Tri x y t) : s = t :=
  ((tri_iff _ _ _).mp hs).2.trans ((tri_iff _ _ _).mp ht).2.symm

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs.Pole
