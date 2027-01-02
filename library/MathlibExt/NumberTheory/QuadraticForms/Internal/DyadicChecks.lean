/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.DyadicArrows
public import MathlibExt.NumberTheory.QuadraticForms.Internal.DyadicSeeds

/-!
# Finite checks for a dyadic neighbour

The count of permitted labels only needs the cube modulo four. To make the
move, check the parity of its numerator and the pairings on the destination,
including the one with the designated reverse label, on the cube modulo eight.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Dyadic

local notation "Vec" => Fin 3 → ℤ
local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

def meeting (B : Gram) (x v : Vec) : Bool := decide ((4 : ℤ) ∣ Keys.dot v (Receiver.row B x))

private theorem meeting_iff (B : Gram) (x v : Vec) : meeting B x v = true ↔ Incident B x v := by
  simp only [meeting, Keys.dot_eq, Receiver.row_fun, Incident, decide_eq_true_eq]

def checkCounts (B : Gram) (v : Fin 3 → Vec) : Bool :=
  Receiver.cube 4 fun x =>
    !evenPairings B x ||
      ((decide (¬ (8 : ℤ) ∣ Receiver.val B x) ||
        ([0, 1, 2] : List (Fin 3)).any (fun i => meeting B x (v i))) &&
      (decide (¬ (16 : ℤ) ∣ Receiver.val B x + Receiver.det B) ||
        ([0, 1, 2] : List (Fin 3)).any fun i => meeting B x (v i) &&
          ([0, 1, 2] : List (Fin 3)).any fun j => decide (i ≠ j) && meeting B x (v j)))

theorem checkCounts_sound {B : Gram} {v : Fin 3 → Vec} (h : checkCounts B v = true)
    (x : Vec) (hx : Box 4 x) (hp : Parity B x) : Counts B v x := by
  have hm := Receiver.cube_sound h x hx
  rw [(evenPairings_iff B x).mpr hp, Bool.not_true, Bool.false_or] at hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, Receiver.val_eq, Receiver.det_eq,
    decide_eq_true_eq, List.any_eq_true, meeting_iff] at hm
  constructor
  · intro hn
    obtain ⟨i, _, hi⟩ := hm.1.resolve_left (not_not.mpr hn)
    exact ⟨i, hi⟩
  · intro hn
    obtain ⟨i, _, hi, j, _, hne, hj⟩ := hm.2.resolve_left (not_not.mpr hn)
    exact ⟨i, j, hne, hi, hj⟩

def checkEdge {ι : Type} (e : Neighbour.Arrow ι) (B C : Gram) (v back : Vec) : Bool :=
  Receiver.cube 8 fun x =>
    !(evenPairings B x && meeting B x v) ||
      let y := Receiver.row e.mat x
      let z := Receiver.row C y
      (Receiver.every fun i => decide (e.p ∣ y i)) &&
        (Receiver.every fun i => decide ((4 : ℤ) ∣ z i)) &&
          decide ((8 : ℤ) ∣ Keys.dot back z)

theorem checkEdge_sound {ι : Type} {e : Neighbour.Arrow ι} {B C : Gram} {v back : Vec}
    (h : checkEdge e B C v back = true) (x : Vec) (hx : Box 8 x)
    (hp : Parity B x) (hi : Incident B x v) : EdgeTest e C back x := by
  have hm := Receiver.cube_sound h x hx
  rw [(evenPairings_iff B x).mpr hp, (meeting_iff B x v).mpr hi, Bool.and_true,
    Bool.not_true, Bool.false_or] at hm
  simp only [Bool.and_eq_true, Receiver.every_iff, decide_eq_true_eq, Receiver.row_fun,
    Keys.dot_eq] at hm
  exact ⟨hm.1.1, hm.1.2, hm.2⟩

end NumberTheory.QuadraticForms.Internal.Dyadic
