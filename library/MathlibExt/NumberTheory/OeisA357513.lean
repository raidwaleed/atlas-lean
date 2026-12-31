/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/OEIS/357513.lean` (google-deepmind/formal-conjectures, commit
9dcbcfabb8e94866f6a83418c0707a3dc7c25f7f):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.OeisA357513GeneralSupercongruenceHolds

/-!
# OEIS A357513 supercongruence

For a natural number `n`, let `a n` be the absolute value of the numerator, in lowest terms, of
`∑ k ∈ [1, n], (n.choose k) ^ 2 * ((n + k).choose k) ^ 2 / k ^ 3`. This module proves that
`p ^ 4` divides `a (p - 1)` for every prime `p ≥ 3` other than `7`.

The numerator `a n` is the case `m = 1` of the generalized numerator `u m n`, so the result
follows from `general_supercongruence_holds`: for `m = 1` the congruence fails only if `p - 1`
divides `6` and `p` does not divide `9`, which leaves only the primes `2` and `7`.

Source: O. Kutal, A357513_conjecture,
Proof.lean at 59c677df3563c4c506dfafcdf45237475140bb86,
https://github.com/TheSil/A357513_conjecture/blob/59c677df3563c4c506dfafcdf45237475140bb86/Proof.lean.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA357513Wanted

/-- Numerator of harmonic-like binomial sums. -/
def a (n : ℕ) : ℕ :=
  (∑ k ∈ (Finset.Icc 1 n),
    ((n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) ^ 2) / k ^ 3).num.natAbs

/-- `a(p-1) ≡ 0 (mod p⁴)` for primes `p ≥ 3`, `p ≠ 7`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def a357513_supercongruence : Prop :=
  ∀ (p : ℕ) (_hp : p.Prime) (_h_ge3 : p ≥ 3) (_h_neq7 : p ≠ 7),
    (a (p - 1) : ℤ) ≡ 0 [ZMOD (p : ℤ) ^ 4]

set_option linter.style.longLine false in
/--
Claimed to hold (unrefereed): Both congruence targets hold. The pinned upstream key congruence and sufficiency
proof were replayed, and necessity plus the exact iff were kernel-checked against verbatim
repository definitions in Lean 4.36, with only the standard axioms. The statement is separately
compiled with repository Lean 4.35; no proof is imported. This target is claimed to hold (unrefereed): The m=1
specialization of the kernel-checked exact iff gives the specific congruence for primes p >= 3
with p != 7; the excluded primes are exactly 2 and 7. Source: O. Kutal, A357513_conjecture,
Proof.lean at 59c677df3563c4c506dfafcdf45237475140bb86,
https://github.com/TheSil/A357513_conjecture/blob/59c677df3563c4c506dfafcdf45237475140bb86/Proof.lean.
Moved from `OpenConjectures/NumberTheory/OeisA357513`.
-/
public theorem a357513_supercongruence_holds : a357513_supercongruence := by
  intro p hp h3 h7
  have hu : ((u 1 (p - 1) : ℕ) : ZMod (p ^ 4)) = 0 := by
    rw [general_supercongruence_holds 1 p hp]
    rintro ⟨hd, hn⟩
    have hle : p - 1 ≤ 6 := Nat.le_of_dvd (by decide) hd
    have hp7 : p ≤ 7 := by omega
    interval_cases p <;> first | omega | exact absurd hp (by norm_num)
  exact Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mp hu)

end MathlibExt.NumberTheory.OeisA357513Wanted
