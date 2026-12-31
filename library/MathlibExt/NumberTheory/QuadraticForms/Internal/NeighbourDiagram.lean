/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.PrimeBlock
public import MathlibExt.NumberTheory.QuadraticForms.Internal.ReceiverTable

/-!
# A diagram of allowed neighbour moves

Vertex zero is the target. Rows are indexed starting at zero, and row `i` belongs to
vertex `i + 1`. A direct prime comes with at least one move into the target from each
non-target vertex.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

local notation "Gram3" => Matrix (Fin 3) (Fin 3) ℤ

/- A fixed family with its outgoing, prime-indexed blocks at the non-target vertices. -/
structure Diagram where
  /- The corresponding stage and classification. -/
  entry : Receiver.Entry
  /- Outgoing blocks in the same order as the non-target representatives. -/
  rows : List (List Block)
  /- The three labels and moves at two, when the diagram has a dyadic slot. -/
  twos : List Block

namespace Diagram

/- The vertex matrix. Any unused index is interpreted as the target. -/
def form (D : Diagram) (i : ℕ) : Gram3 := D.entry.family[i]?.getD D.entry.stage.T

/- The row indexed by the zero-based position among non-target representatives. -/
def row (D : Diagram) (i : ℕ) : List Block := D.rows[i]?.getD []

/- Check for an edge into the target at the selected denominator. -/
def blockDirect (l : ℤ) (b : Block) : Bool :=
  decide ((b.p : ℤ) = l) && (List.range (b.p + 1)).any fun j => decide ((b.arrow j).dst = 0)

/- Check the direct primes for one receiving matrix. -/
def hasDirect (D : Diagram) (i : ℕ) : Bool :=
  D.entry.stage.direct.all fun l => (D.row i).any (blockDirect l)

/- Verify the isometries and charts of one row and completeness for all direct primes. -/
def checkRow (D : Diagram) (i : ℕ) : Bool :=
  D.hasDirect i && (D.row i).all fun b =>
    b.check (D.form (i+1)) D.form (Receiver.det D.entry.stage.T)

/- The list of rows covers all non-target vertices. -/
def check (D : Diagram) : Bool := (List.range D.entry.others.length).all D.checkRow

/- Every non-target representative has a numerical vertex. -/
theorem of_mem {D : Diagram} {B : Gram3} (hB : B ∈ D.entry.others) :
    ∃ i < D.entry.others.length, D.form (i+1) = B := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hB
  refine ⟨i, hi, ?_⟩
  simp only [form, Receiver.Entry.family, List.getElem?_cons_succ, List.getElem?_eq_getElem hi,
    Option.getD_some, he]

/- A passing diagram verifies each listed block at the correct matrix and determinant. -/
theorem check_block {D : Diagram} (h : D.check = true) {i : ℕ} (hi : i < D.entry.others.length)
    {b : Block} (hb : b ∈ D.row i) : b.check (D.form (i+1)) D.form D.entry.stage.T.det = true := by
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [checkRow, Bool.and_eq_true] at hh
  have h' := List.all_eq_true.mp hh.2 b hb
  rwa [Receiver.det_eq] at h'

/- The checked direct-prime witnesses work for any transported vector divisible by that prime. -/
theorem direct_return {D : Diagram} (h : D.check = true) {A : Extension}
    (ha : A.T = D.entry.stage.T) {m : ℕ} {w l : ℤ} (hl : l ∈ D.entry.stage.direct)
    {B : Gram3} (hB : B ∈ D.entry.others) (hc : A.carries m w l B) : Returned A m w := by
  obtain ⟨i, hi, he⟩ := of_mem (D := D) hB
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [checkRow, Bool.and_eq_true] at hh
  obtain ⟨b, hb, hdir⟩ := List.any_eq_true.mp (List.all_eq_true.mp hh.1 l hl)
  simp only [blockDirect, Bool.and_eq_true, decide_eq_true_eq] at hdir
  obtain ⟨j, hj, hd⟩ := List.any_eq_true.mp hdir.2
  have hm := (Block.move_sound (check_block h hi hb) (Nat.le_of_lt_succ (List.mem_range.mp hj))).1
  rw [he, ← ha] at hm
  apply Neighbour.direct (e := b.arrow j) (T := D.form) hc hm hdir.1
  rw [of_decide_eq_true hd, ha]
  rfl

end Diagram

end NumberTheory.QuadraticForms.Internal.Neighbour
