/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TailSide
import Mathlib.Tactic.Ring

/-!
# Tails with nonconstant local masks

A common normalized schedule need not exist when different trial coordinates
serve different local residues. In this case remove rectangles from the product
of the local and auxiliary residue spaces. All coordinates are multiples of the
branch factor and pass the dyadic test for the given target residue.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

open Neighbour

namespace Part

def fallback (R : Part) (B : LocalBlock) (P : Plan) (A : Extension) (r : List ℤ)
    (k L a top : ℕ) (s : ℤ) (trials : List ℕ) : Bool :=
  let ws := trials.map fun u => s * (u : ℤ)
  (ws.all fun v =>
    decide (k ≤ level (disc A * (R.factor * v) ^ 2 - 2 * Receiver.det A.T * a) P.directTwo)) &&
    R.check B A r L top ws

private theorem remaining_pass {A : Extension} {r : List ℤ} {m : ℕ} {w : ℤ}
    (h : (rotate r (-2 * Receiver.det A.T) (disc A * w ^ 2)).testBit (m % period r) = true) :
    ∀ p ∈ r, Pass p (A.residual m w) := by
  let S : Stage := ⟨A.T, 0, [], [r]⟩
  obtain ⟨_, _, _, _, hx⟩ := rotate_sound (S := S) List.mem_cons_self h A.T.det
  rw [disc_eq, Receiver.det_eq, neg_mul, neg_mul, ← sub_eq_add_neg] at hx
  rcases hx with hd | ⟨_, u, hu, h'⟩
  · exact (List.not_mem_nil hd).elim
  have he : u = r := List.mem_singleton.mp hu
  subst u
  exact h'

theorem fallback_sound {B : LocalBlock} {P : Plan} {q : ℕ} {A : Extension}
    {R : Part} {r : List ℤ} {k L a top m : ℕ} {s : ℤ} {us : List ℕ}
    (hb : Ready B P q) (ha : A.T = B.keys.stage.T) (hr : R.fits m) (ht : ticket P k r = true)
    (hm : Squarefree m) (hres : m % 4 = a) (hbound : top ≤ m)
    (hc : R.fallback B P A r k L a top s us = true) : A.represents m := by
  simp only [fallback, check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hl, ⟨hL, hM⟩, hclear⟩ := hc
  obtain ⟨w, hw, hstart, hbit, hrot⟩ := find_trial (m := m) hclear List.mem_cons_self
    ⟨recurring_bit hm hL _, aux_bit hr hM⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  have hf : (R.factor : ℤ) ∣ A.residual m (R.factor * v) :=
    dvd_sub ((dvd_pow (dvd_mul_right _ v) (by decide : 2 ≠ 0)).mul_left _)
      ((Int.natCast_dvd_natCast.mpr hr.1).mul_left _)
  have hp := complete (P := R) (r := r) hf (remaining_pass hrot)
  have he : 2 ∣ A.T.det := by rw [ha]; exact hb.even
  have hlo := of_decide_eq_true (List.all_eq_true.mp hl v hv)
  have h2 := level_of_residue he hres (ticket_pos ht) hlo
  obtain ⟨hx, hu⟩ := LocalBlock.local_sound hb.valid ha hbit
  have hd := (LocalBlock.basic_sound hb.valid.1 ha).1
  exact hb.represents ha (neg_of_start hd (hstart.trans hbound)) hx hu
    (Or.inr (ticket_sound ht h2 hp))

end Part

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
