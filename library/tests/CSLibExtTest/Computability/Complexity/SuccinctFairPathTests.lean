/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.SuccinctFairPath

/-! Tests for fair infinite paths of bitstrings: paths with one bit, which must be `true`
infinitely often. -/

open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.SuccinctReachability

-- A bit which changes at every step is `true` infinitely often.
example : HasFairPath (fun q => !q.2.headD false)
    (fun q => decide (q.2.2 = q.2.1.map fun b => !b)) (fun q => q.2) () 1 := by
  refine ⟨fun n => [decide (n % 2 = 1)], fun _ => rfl, rfl, fun n => ?_, fun j hj N => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [h, show (n + 1) % 2 = 1 by omega]
    · simp [h, show (n + 1) % 2 = 0 by omega]
  · obtain rfl : j = 0 := by omega
    exact ⟨2 * N + 1, by omega, by simp [show (2 * N + 1) % 2 = 1 by omega]⟩

-- A bit which starts as `false` and never changes is not.
example : ¬ HasFairPath (fun q => !q.2.headD false) (fun q => decide (q.2.2 = q.2.1))
    (fun q => q.2) () 1 := by
  rintro ⟨ss, hl, h0, hT, hO⟩
  have h (n : ℕ) : ss n = ss 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (of_decide_eq_true (hT n)).trans ih
  obtain ⟨n, -, hn⟩ := hO 0 one_pos 0
  rw [h n] at hn
  rcases hs : ss 0 with _ | ⟨b, l⟩ <;> simp_all

-- Bitstrings of length zero carry no fairness condition.
example : HasFairPath (fun _ => true) (fun _ => true) (fun q => q.2) () 0 :=
  ⟨fun _ => [], fun _ => rfl, rfl, fun _ => rfl, fun _ hj => by omega⟩

-- One query about a graph which has a fair path for every input.
example : (fun _ : List Bool => true) ∈ PSPACE := by
  refine mem_PSPACE_of_hasFairPath (κ := List Bool) (c := fun x => x) (I := fun _ => true)
    (T := fun _ => true) (O := fun q => q.2) (z := fun x => x) (post := fun p => p.2) .id
    (.const _) (.const _) .snd .id .snd (fun _ _ h => h) fun x b hb => (hb.mpr ?_).symm
  refine ⟨fun _ => x.map fun _ => true, by simp, rfl, fun _ => rfl, fun j hj N => ⟨N, le_rfl, ?_⟩⟩
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp
