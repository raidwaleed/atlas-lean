/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.PullMask
import Mathlib.Tactic.Ring

/-!
# Coverage on a progression of multiples

In a divisibility branch the target has the form `f (a + j)`. The local condition
is pulled back by multiplication by `f` and then shifted by `a`. The residual is
linear in `j`; its sign condition deletes an initial interval of indices.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve

structure Segment where
  factor : ℕ
  base : ℕ
  width : ℕ

namespace Segment

def value (s : Segment) (j : ℕ) : ℕ := s.factor * (s.base + j)

def lift (s : Segment) (bits L : ℕ) : ℕ :=
  if bits = 0 then 0 else
    Mask.repeatFrom (Mask.pull bits L s.factor) L (s.base % L) s.width

private theorem lift_sound {s : Segment} {bits L j : ℕ}
    (h : (s.lift bits L).testBit j = true) : bits.testBit (s.value j % L) = true := by
  unfold lift at h
  split at h
  next => simp at h
  next =>
    have ht := Mask.of_repeatFrom h
    rw [Nat.mod_add_mod] at ht
    exact Mask.pull_sound ht

def start (s : Segment) (A : Extension) (w : ℤ) : ℕ :=
  ((startAt A w - 1) / s.factor + 1) - s.base

private theorem start_le {s : Segment} {A : Extension} {w : ℤ} {j : ℕ}
    (hf : 0 < s.factor) (h : s.start A w ≤ j) : startAt A w ≤ s.value j := by
  unfold start at h
  have ht : (startAt A w - 1) / s.factor < s.base + j := by omega
  rw [Nat.div_lt_iff_lt_mul hf, mul_comm] at ht
  unfold value
  omega

def trial (s : Segment) (B : LocalBlock) (A : Extension) (L : ℕ) (w : ℤ) : ℕ :=
  let loc := s.lift (B.localMask A w L) L
  let d := Receiver.det A.T
  let slope : ℤ := -2 * d * s.factor
  let intercept := disc A * w ^ 2 + slope * s.base
  let first := s.start A w
  if loc = 0 ∨ s.width ≤ first then 0 else
    Mask.exclude loc (Mask.interval first) &&&
      Mask.along B.keys.stage d slope intercept s.width

theorem trial_sound {s : Segment} {B : LocalBlock} {A : Extension} {L j : ℕ} {w : ℤ}
    (hB : B.valid) (ha : A.T = B.keys.stage.T) (hf : 0 < s.factor)
    (h : (s.trial B A L w).testBit j = true) : Extension.covered B.keys.stage A (s.value j) := by
  simp only [trial] at h
  split at h
  next => simp at h
  next =>
    rw [Nat.testBit_and, Bool.and_eq_true, Mask.exclude_iff] at h
    have hl := lift_sound h.1.1
    have hs : s.start A w ≤ j := by
      apply le_of_not_gt
      intro hlt
      exact Bool.false_ne_true (h.1.2.symm.trans (Mask.interval_iff.mpr hlt))
    have hneg := neg_of_start (LocalBlock.basic_sound hB.1 ha).1 (start_le hf hs)
    have ht := Mask.along_sound h.2
    rw [Receiver.det_eq, disc_eq] at ht
    refine Or.inr ⟨w, LocalBlock.admissible hB ha hl hneg ?_⟩
    convert ht using 1
    unfold Extension.residual value
    push_cast
    ring

end Segment

end NumberTheory.QuadraticForms.Internal.Sieve
