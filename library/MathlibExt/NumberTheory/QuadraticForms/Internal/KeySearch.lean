/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.FoldedGrid
public import MathlibExt.NumberTheory.QuadraticForms.Internal.KeyPolynomial

/-!
# Bitsets of attainable determinant and residue pairs

Build the set directly from the canonical rows. A bit need not store a witness:
its membership proof recovers one. The separate grid test shows that the witness
has the required shift up to sign.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Folded

local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

def rowCode (K : Keys) (xs : List Axis) (M i : ℕ) : ℕ :=
  let n := K.rows >>> (12 * i)
  let x := n % 2
  let y := (n >>> 1) % 4
  let z := (n >>> 3) % 16
  let t := (n >>> 7) % 32
  polynomial K.stage.T 0 5 x y z t * M + shortTag xs M ![(x : ℤ), (y : ℤ), (z : ℤ) - 5]

def table (K : Keys) (xs : List Axis) (M : ℕ) : ℕ :=
  Mask.union (fun j => Mask.union (fun k =>
    let i := 128 * j + k
    if i < K.count then Mask.one (rowCode K xs M i) else 0) (List.range 128))
    (List.range ((K.count + 127) / 128))

def query (K : Keys) (xs : List Axis) (M tab x y z : ℕ) : Bool :=
  let r := K.radius 1
  let s := K.radius 2
  let d := polynomial K.stage.T r s x y z K.stage.test
  d == 0 || tab.testBit (d * M + shortTag xs M ![(x : ℤ), (y : ℤ) - r, (z : ℤ) - s])

def validAxes (T : Gram) (xs : List Axis) : Bool :=
  xs.all fun u => Receiver.every fun i => decide (u.e ∣ Receiver.row T u.h i)

def check (K : Keys) (G : MarkGrid) (xs : List Axis) (M : ℕ) : Bool :=
  let T := K.stage.T
  decide (0 < M) && (Receiver.every fun i => decide (2 ∣ T i i)) && G.spans T &&
    validAxes T xs && checkGrid G T xs M && K.box (query K xs M (table K xs M))

private theorem rowCode_eq (K : Keys) (xs : List Axis) (M i : ℕ) :
    rowCode K xs M i = code xs M (K.row i) := by
  simp only [rowCode, polynomial_eq, sub_zero, shortTag_eq, code, Keys.row]

private theorem of_table {K : Keys} {xs : List Axis} {M v : ℕ}
    (h : (table K xs M).testBit v = true) : ∃ i < K.count, code xs M (K.row i) = v := by
  obtain ⟨j, _, hj⟩ := Mask.of_union h
  obtain ⟨k, _, hk⟩ := Mask.of_union hj
  dsimp only at hk
  split at hk
  next hi => exact ⟨_, hi, (rowCode_eq _ _ _ _).symm.trans (Mask.one_iff.mp hk)⟩
  next => simp at hk

theorem check_sound {K : Keys} {G : MarkGrid} {xs : List Axis} {M : ℕ}
    (h : check K G xs M = true) : K.Valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Receiver.every_iff] at h
  obtain ⟨⟨⟨⟨⟨hm, he⟩, hg⟩, hx⟩, hs⟩, hbox⟩ := h
  intro b h0 hb ht hd
  obtain ⟨x, y, z, hq, rfl⟩ := Keys.in_box hbox b h0 hb
  have hh : ∀ u ∈ xs, ∀ i, u.e ∣ (K.stage.T *ᵥ u.h) i := by
    simpa only [validAxes, List.all_eq_true, Receiver.every_iff, decide_eq_true_eq,
      Receiver.row_eq] using hx
  apply tag_sound rfl ht he hd hm hg hh (checkGrid_sound hs)
  simp only [query, polynomial_eq, shortTag_eq, Bool.or_eq_true, beq_iff_eq] at hq
  rcases hq with hz | hit
  · omega
  · exact of_table hit

theorem scalar_sound {K : Keys} {G : MarkGrid} (h : check K G [] 1 = true) :
    G.spans K.stage.T = true ∧ Separates G K.stage.T [] 1 := by
  simp only [check, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.2, checkGrid_sound h.1.2⟩

end NumberTheory.QuadraticForms.Internal.Folded
