/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolySpaceIteration

/-! Tests for polynomial space by iteration: a counter which runs up to the length of the input,
and a machine which writes a constant answer. -/

open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding
open MetaMathlibExt Turing

-- The state is the length of the input, the counter and the parity of the counter.
private def step (s : (ℕ × ℕ) × Bool) : (ℕ × ℕ) × Bool := ((s.1.1, s.1.2 + 1), !s.2)

private theorem step_iterate (n i : ℕ) :
    step^[i] ((n, 0), false) = ((n, i), decide (i % 2 = 1)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, step]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · simp [h, show (i + 1) % 2 = 1 by omega]
    · simp [h, show (i + 1) % 2 = 0 by omega]

private theorem length_encode_le (n : ℕ) : (bitEncode n).length ≤ n :=
  (BinaryNatEncoding.length_encodeNat n).trans_le (Nat.size_le.mpr Nat.lt_two_pow_self)

example : (fun x : List Bool => decide (x.length % 2 = 1)) ∈ PSPACE := by
  have h : PolyRaw fun s : (ℕ × ℕ) × Bool => s.1 := .fst
  refine mem_PSPACE_of_iterate (init := fun x : List Bool => ((x.length, 0), false)) (step := step)
    (done := fun s => decide (s.1.2 = s.1.1)) (out := fun s => s.2)
    ((PolyRaw.length.pair (.const 0)).pair (.const false))
    (((h.comp .fst).pair ((h.comp .snd).comp .succ)).pair (.boolOp (fun b _ => !b) .snd .snd))
    (((h.comp .snd).pair (h.comp .fst)).comp .natEq) .snd (6 * Polynomial.X + 4)
    fun x => ⟨x.length, ?_, fun i hi => ?_, ?_, fun i hi => ?_⟩
  · simp [step_iterate]
  · simp [step_iterate, hi.ne]
  · simp [step_iterate]
  · have h₁ := length_encode_le x.length
    have h₂ := length_encode_le i
    simp only [step_iterate, PolyRaw.encode_pair, PolyRaw.encode_bool, List.length_append,
      length_delimit, List.length_singleton, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    omega

-- A machine without work tapes which writes one bit and halts.
example (b : Bool) : (fun _ : List Bool => b) ∈ PSPACE := by
  refine mem_PSPACE_of_computes
    (MultiTapeTM.ofTr () fun _ _ _ => ⟨0, Fin.elim0, some b, none⟩ : MultiTapeTM 0 Bool Unit) 0
    fun x => ⟨1, ⟨1, ?_, ?_⟩, MultiTapeTM.runsInTime_of_halted ?_, by simp⟩ <;>
  simp [MultiTapeTM.runFrom, MultiTapeTM.step_of_state (q := ()), Cfg.Halted]
