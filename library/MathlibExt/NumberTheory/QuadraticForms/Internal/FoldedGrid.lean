/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.FoldedKeys

/-!
# Checking separation on a finite grid

Attach to each grid point its norm residue and the folded residues of its
pairings. Whenever two records have both fields equal, check the two possible
signs of the vector congruence. Pairs outside the radical cause no difficulty:
the test below checks all pairs, although only radical pairs will be used.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Folded

local notation "Vec" => Fin 3 → ℤ
local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

def shortTag (xs : List Axis) (M : ℕ) (b : Vec) : ℕ :=
  (xs.map (fun x =>
    let z := Keys.dot x.h b % x.e
    x.weight * (min z (x.e - z)).toNat)).sum % M

theorem shortTag_eq (xs : List Axis) (M : ℕ) (b : Vec) : shortTag xs M b = tag xs M b := by
  simp only [shortTag, tag, Keys.dot_eq]

structure Record where
  v : Vec
  norm : ℤ
  label : ℕ

def record (T : Gram) (xs : List Axis) (M : ℕ) (x : Vec) : Record :=
  let d := Receiver.det T
  let b := fun i => Receiver.row T x i / d
  ⟨x, Receiver.val T x % (2 * d ^ 2), shortTag xs M b⟩

def compare (d : ℤ) (a b : Record) : Bool :=
  a.norm != b.norm || a.label != b.label ||
    (Receiver.every fun i => decide (d ∣ b.v i - a.v i)) ||
    (Receiver.every fun i => decide (d ∣ -b.v i - a.v i))

def checkGrid (G : MarkGrid) (T : Gram) (xs : List Axis) (M : ℕ) : Bool :=
  let rows := G.box.map (fun a => record T xs M (Receiver.row G.gen a))
  rows.all fun x => rows.all (compare (Receiver.det T) x)

private theorem record_eq (T : Gram) (xs : List Axis) (M : ℕ) (x : Vec) :
    record T xs M x = ⟨x, (x ⬝ᵥ T *ᵥ x) % (2 * T.det ^ 2), tag xs M (pairOf T x)⟩ := by
  unfold pairOf
  simp only [record, Receiver.det_eq, Receiver.val_eq, Receiver.row_eq, shortTag_eq]

theorem checkGrid_sound {G : MarkGrid} {T : Gram} {xs : List Axis} {M : ℕ}
    (h : checkGrid G T xs M = true) : Separates G T xs M := by
  intro a ha b hb x y _ _ hn ht
  have row (z : Vec) : Receiver.row G.gen z = G.gen *ᵥ z := funext (Receiver.row_eq _ _)
  have hxy : compare (Receiver.det T) (record T xs M x) (record T xs M y) = true := by
    exact List.all_eq_true.mp (List.all_eq_true.mp h _
      (List.mem_map.mpr ⟨a, ha, by rw [row]⟩)) _ (List.mem_map.mpr ⟨b, hb, by rw [row]⟩)
  have he : (x ⬝ᵥ T *ᵥ x) % (2 * T.det ^ 2) = (y ⬝ᵥ T *ᵥ y) % (2 * T.det ^ 2) :=
    Int.modEq_iff_dvd.mpr (by rw [← neg_sub]; exact dvd_neg.mpr hn)
  simp only [compare, Receiver.det_eq, record_eq, he, ht, bne_self_eq_false,
    Bool.false_or, Bool.or_eq_true, Receiver.every_iff, decide_eq_true_eq] at hxy
  rcases hxy with hpos | hneg
  · exact ⟨1, by decide, by simpa only [MarkGrid.equiv, one_smul] using hpos⟩
  · exact ⟨-1, by decide, by simpa only [MarkGrid.equiv, neg_one_smul, Pi.neg_apply] using hneg⟩

end NumberTheory.QuadraticForms.Internal.Folded
