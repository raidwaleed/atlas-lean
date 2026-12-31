/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.MarkGrid
import Mathlib.Tactic.Ring

/-!
# Certifying a single orbit of discriminant marks

Let `d` be the determinant. Each grid point whose bit is set in `good` is compared with
every grid point. The comparison succeeds if the norms differ modulo `2d²`, if one of the
listed probes distinguishes the two annihilators, or if a listed isometry, checked
beforehand, carries the second residue to the first. The probes do not have to
distinguish orders on the whole discriminant group. A grid point whose bit is unset still
occurs as second point, but its own uniqueness is not checked.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.MarkGrid

local notation "Gram3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "Vec3" => Fin 3 → ℤ

/- The claimed integral form-preserving maps. -/
def isometry (T P : Gram3) : Bool :=
  Receiver.every fun i => Receiver.every fun j => decide (Receiver.pull T P i j = T i j)

/- Test a scalar annihilator on a representative. -/
def kills (d a : ℤ) (x : Vec3) : Bool := Receiver.every fun i => decide (d ∣ a * x i)

/- Compare two grid representatives modulo the determinant. -/
def compare (G : MarkGrid) (T : Gram3) (x y : Vec3) : Bool :=
  let d := Receiver.det T
  decide (¬2 * d ^ 2 ∣ Receiver.val T y - Receiver.val T x) ||
    (G.probes.any fun a => kills d a y != kills d a x) ||
    G.autos.any fun P => Receiver.every fun i => decide (d ∣ Receiver.row P y i - x i)

/- Verify the grid and perform every requested orbit comparison. -/
def check (G : MarkGrid) (T : Gram3) : Bool :=
  G.spans T && G.autos.all (isometry T) && G.box.all fun u =>
    !(G.good.testBit (G.index u)) || G.box.all fun v =>
      G.compare T (Receiver.row G.gen u) (Receiver.row G.gen v)

/- The bit requested by a particular shift. -/
def accepts (G : MarkGrid) (b : Vec3) (w : ℤ) : Bool :=
  G.good.testBit (G.index (G.reduce (fun i => w * b i)))

private theorem kills_iff (d a : ℤ) (x : Vec3) :
    kills d a x = true ↔ ∀ i, d ∣ a * x i := by
  simp only [kills, Receiver.every_iff, decide_eq_true_eq]

private theorem of_compare {G : MarkGrid} {T : Gram3} {x y : Vec3}
    (ha : G.autos.all (isometry T) = true) (hc : G.compare T x y = true)
    (hn : 2 * T.det ^ 2 ∣ y ⬝ᵥ T *ᵥ y - x ⬝ᵥ T *ᵥ x)
    (ho : ∀ a : ℤ, (∀ i, T.det ∣ a * y i) ↔ (∀ i, T.det ∣ a * x i)) :
    ∃ P : Gram3, Pᵀ * T * P = T ∧ equiv T.det (P *ᵥ y) x := by
  simp only [compare, Bool.or_eq_true, Receiver.det_eq, Receiver.val_eq, decide_eq_true_eq,
    Receiver.row_fun] at hc
  rcases hc with (hh | hh) | hh
  · exact (hh hn).elim
  · obtain ⟨a, _, hne⟩ := List.any_eq_true.mp hh
    have he : kills T.det a y = kills T.det a x := by
      apply Bool.eq_iff_iff.mpr
      rw [kills_iff, kills_iff]
      exact ho a
    simp [he] at hne
  · obtain ⟨P, hP, h⟩ := List.any_eq_true.mp hh
    have hp := List.all_eq_true.mp ha _ hP
    simp only [isometry, Receiver.every_iff, Receiver.pull_eq, decide_eq_true_eq] at hp
    simp only [Receiver.every_iff, decide_eq_true_eq] at h
    exact ⟨P, Matrix.ext hp, h⟩

/- The comparison test suffices for uniqueness at the queried shift. -/
theorem unique {G : MarkGrid} {A : Extension} (h : G.check A.T = true)
    (hd : A.T.det ≠ 0) (hs : A.T.IsSymm) (he : ∀ i, 2 ∣ A.T i i)
    {w : ℤ} (hw : G.accepts A.b w = true) : A.uniqueMark w := by
  intro y hy hn ho
  rw [check, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨z, hz⟩ := preimage hd hy
  obtain ⟨hu, hx⟩ := reduce_sound h.1.1 (w • A.b)
  obtain ⟨hv, hy'⟩ := reduce_sound h.1.1 z
  rw [hz] at hy'
  rw [mulVec_smul] at hx
  change equiv A.T.det _ (A.shift w) at hx
  have hrad := A.shift_radical w
  have hh := List.all_eq_true.mp h.2 _ hu
  change G.good.testBit (G.index (G.reduce (w • A.b))) = true at hw
  rw [hw, Bool.not_true, Bool.false_or] at hh
  have hm := List.all_eq_true.mp hh _ hv
  rw [Receiver.row_fun, Receiver.row_fun] at hm
  have hv' := dvd_sub (dvd_add (hy'.norm hs he hy) hn) (hx.norm hs he hrad)
  rw [sub_add_sub_cancel, sub_sub_sub_cancel_right] at hv'
  obtain ⟨P,hP,hp⟩ := of_compare h.1.2 hm hv' fun a =>
    (hy'.kill a).trans ((ho a).trans (hx.kill a).symm)
  refine ⟨P, hP, fun i => ?_⟩
  have hsum := dvd_sub (dvd_add (hp i) (hx i)) (hy'.map P i)
  convert hsum using 1
  ring

end NumberTheory.QuadraticForms.Internal.MarkGrid
