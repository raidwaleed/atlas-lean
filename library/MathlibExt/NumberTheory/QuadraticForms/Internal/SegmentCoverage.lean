/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.MultipleSegment
public import MathlibExt.NumberTheory.QuadraticForms.Internal.RangeCoverage
import Mathlib.Tactic.Ring

/-!
# The finite interval in a divisor branch

If the target is `f n` and is squarefree, the quotient `n` is squarefree and coprime
to `f`. Primes excluded from the target are also excluded from the quotient. The
remaining indices must be covered by the transfer masks.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Segment

def forbidden (s : Segment) (P : Tail.Part) (p : ℕ) : ℕ :=
  if 1 < p then
    let q := if p ∣ s.factor ∨ p ∈ P.omitted then p else p * p
    Mask.repeatFrom (Mask.one 0) q (s.base % q) s.width
  else 0

def need (s : Segment) (P : Tail.Part) : ℕ :=
  Mask.exclude (Mask.interval s.width) (Mask.union (s.forbidden P) factors)

private theorem progression_zero {q a j w : ℕ}
    (h : (Mask.repeatFrom (Mask.one 0) q (a % q) w).testBit j = true) : q ∣ a + j := by
  have he := Mask.one_iff.mp (Mask.of_repeatFrom h)
  rw [Nat.mod_add_mod] at he
  exact Nat.dvd_of_mod_eq_zero he.symm

theorem need_bit {s : Segment} {P : Tail.Part} {j : ℕ} (hj : j < s.width)
    (hp : P.fits (s.value j)) (hs : Squarefree (s.value j)) : (s.need P).testBit j = true := by
  refine Mask.exclude_iff.mpr ⟨Mask.interval_iff.mpr hj, Bool.eq_false_iff.mpr ?_⟩
  intro h
  obtain ⟨p, _, ht⟩ := Mask.of_union h
  simp only [forbidden] at ht
  split at ht
  next hpos =>
    have hne : ¬p * p ∣ s.value j := fun he => hpos.ne' (Nat.isUnit_iff.mp (hs p he))
    split at ht
    next hc =>
      have hd := progression_zero ht
      rcases hc with hdiv | hmem
      · exact hne (mul_dvd_mul hdiv hd)
      · exact hp.2 p hmem (hd.mul_left s.factor)
    next => exact hne ((progression_zero ht).mul_left s.factor)
  next => simp at ht

def check (s : Segment) (P : Tail.Part) (B : LocalBlock) (A : Extension) (L : ℕ)
    (ws : List ℤ) : Bool :=
  Mask.includes (Mask.union (s.trial B A L) ws) (s.need P)

theorem check_sound {s : Segment} {P : Tail.Part} {B : LocalBlock} {A : Extension} {L j : ℕ}
    {ws : List ℤ} (hb : B.valid) (ha : A.T = B.keys.stage.T)
    (hf : 0 < s.factor) (hc : s.check P B A L ws = true) (hj : j < s.width)
    (hp : P.fits (s.value j)) (hs : Squarefree (s.value j)) :
    Extension.covered B.keys.stage A (s.value j) := by
  obtain ⟨w, _, hw⟩ := Mask.of_union (Mask.includes.get hc (need_bit hj hp hs))
  exact trial_sound hb ha hf hw

end NumberTheory.QuadraticForms.Internal.Sieve.Segment
