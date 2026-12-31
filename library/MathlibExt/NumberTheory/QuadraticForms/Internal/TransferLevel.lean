/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.NormalizedTail
public import MathlibExt.NumberTheory.QuadraticForms.Internal.PlanTransfer
import Mathlib.Tactic.Ring

/-!
# Reading the dyadic condition of a transfer plan

For determinant twice an odd integer, the target residue modulo four fixes the
level available at two for a given last coordinate. The odd slots are tested
separately. Level three is used only when a direct dyadic move was certified.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

open Neighbour

def level (g : ℤ) (direct : Bool) : ℕ :=
  if direct && (g % 16 == 0 || g % 16 == 4) then 3
  else if g % 8 == 1 then 2 else if g % 4 == 0 then 1 else 0

theorem level_sound {k : ℕ} {g h : ℤ} {direct : Bool} (hk : 0 < k)
    (he : (16 : ℤ) ∣ g - h) (hl : k ≤ level h direct) : AtTwo k direct g := by
  unfold level at hl
  unfold AtTwo Dyadic.Three
  split at hl
  next hd =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hd
    exact Or.inl ⟨hd.1, by omega⟩
  simp only [beq_iff_eq] at hl
  split at hl
  · omega
  split at hl <;> omega

theorem level_of_residue {A : Extension} {a m k : ℕ} {w : ℤ} {direct : Bool}
    (hd : 2 ∣ A.T.det) (ha : m % 4 = a) (hk : 0 < k)
    (hl : k ≤ level (disc A * w ^ 2 - 2 * Receiver.det A.T * a) direct) :
    AtTwo k direct (A.residual m w) := by
  apply level_sound hk _ hl
  obtain ⟨q, hq⟩ := hd
  rw [disc_eq, Receiver.det_eq, Extension.residual, hq, ← ha, Int.natCast_emod, Nat.cast_ofNat,
    Int.emod_def]
  exact ⟨-(q * ((m : ℤ) / 4)), by ring⟩

def ticket (P : Plan) (k : ℕ) (r : List ℤ) : Bool :=
  decide (0 < k) && r.all (fun s => s.natAbs != 2) &&
    (decide (k = 3) || P.rules.contains ((if k = 1 then 2 else -2) :: r))

theorem ticket_sound {P : Plan} {k : ℕ} {r : List ℤ} {g : ℤ} (h : ticket P k r = true)
    (hl : AtTwo k P.directTwo g) (hp : ∀ s ∈ r, Pass s g) : P.permits g := by
  simp only [ticket, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h
  have hrest : ∀ s ∈ r, TestCase.accepts s g := by
    intro s hs
    have hne : s.natAbs ≠ 2 := by simpa using List.all_eq_true.mp h.1.2 s hs
    rw [TestCase.accepts, ite_eq_right hne]
    exact hp _ hs
  rcases hl with hd | ⟨rfl, ht⟩ | ⟨rfl, ht⟩
  · exact Or.inl hd
  · refine Or.inr ⟨_, h.2.resolve_left (by decide), ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hm
    · norm_num [TestCase.accepts]
      omega
    · exact hrest s hm
  · refine Or.inr ⟨_, h.2.resolve_left (by decide), ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hm
    · norm_num [TestCase.accepts]
      exact ht
    · exact hrest s hm

theorem ticket_pos {P : Plan} {k : ℕ} {r : List ℤ} (h : ticket P k r = true) : 0 < k := by
  rw [ticket, Bool.and_eq_true, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
