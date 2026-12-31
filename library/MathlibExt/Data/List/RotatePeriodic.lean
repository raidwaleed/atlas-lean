/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Rotate
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Lists fixed by a nontrivial rotation

A nonempty list is fixed by a rotation by `d` with `0 < d < l.length` if and only if it is a
concatenation of `k ≥ 2` copies of a nonempty block. For the forward direction, `l` is fixed by
rotation by `g = gcd d l.length`, so `l` is `g`-periodic and equals `l.length / g` copies of
`l.take g`.

## Main results

* `List.exists_rotate_eq_self_iff_eq_flatten_replicate`: the characterisation.
-/

@[expose] public section

namespace List

/-- A nonempty list is fixed by a rotation by some `d` with `0 < d < l.length` if and only if it is
the concatenation of `k ≥ 2` copies of a nonempty list `x`. -/
theorem exists_rotate_eq_self_iff_eq_flatten_replicate {α : Type*} (l : List α)
    (hl : 0 < l.length) :
    (∃ d : ℕ, 0 < d ∧ d < l.length ∧ l.rotate d = l) ↔
      ∃ (x : List α) (k : ℕ), 0 < x.length ∧ 2 ≤ k ∧ l = (List.replicate k x).flatten := by
  have commute (u v : List α) (h : u ++ v = v ++ u) (k : ℕ) :
      u ++ (replicate k v).flatten = (replicate k v).flatten ++ u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [replicate_succ, flatten_cons, ← append_assoc, h, append_assoc, ih, append_assoc]
  have blockLength (v : List α) (k : ℕ) : (replicate k v).flatten.length = k * v.length := by
    rw [length_flatten, map_replicate, sum_replicate_nat]
  constructor
  · rintro ⟨d, hd_pos, hd_lt, hrot⟩
    set g := Nat.gcd d l.length with hg_def
    have hiter (n : ℕ) : (fun z : List α ↦ z.rotate 1)^[n] l = l.rotate n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', ih, List.rotate_rotate]
    have hper : Function.IsPeriodicPt (fun z : List α ↦ z.rotate 1) g l :=
      .gcd ((hiter d).trans hrot) ((hiter _).trans (List.rotate_length l))
    have hg_dvd : g ∣ l.length := Nat.gcd_dvd_right d l.length
    have hg_le := Nat.le_of_dvd hl hg_dvd
    have hfix : l.drop g ++ l.take g = l := by
      rw [← rotate_eq_drop_append_take hg_le, ← hiter]
      exact hper
    have hcomm : l ++ l.take g = l.take g ++ l := by
      simpa only [take_append_drop, hfix] using append_assoc (l.take g) (l.drop g) (l.take g)
    obtain ⟨k, hk⟩ := hg_dvd
    refine ⟨l.take g, k, ?_, ?_, ?_⟩
    · rw [length_take_of_le hg_le]
      exact Nat.gcd_pos_of_pos_left l.length hd_pos
    · apply Nat.lt_of_mul_lt_mul_left (a := g) (b := 1)
      rw [Nat.mul_one, ← hk]
      exact (Nat.gcd_le_left l.length hd_pos).trans_lt hd_lt
    · -- Commuting lists of equal length are equal: both are prefixes of their concatenation.
      apply append_inj_left (commute l _ hcomm k)
      rw [blockLength, length_take_of_le hg_le, Nat.mul_comm, ← hk]
  · rintro ⟨x, _ | k, hx, hk, rfl⟩
    · omega
    refine ⟨x.length, hx, ?_, ?_⟩
    · rw [blockLength]
      simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < k + 1 from hk) hx
    · rw [replicate_succ, flatten_cons, rotate_append_length_eq]
      exact (commute x x rfl k).symm

end List
