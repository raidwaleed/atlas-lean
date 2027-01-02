/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.DivisorSchedule

/-!
# Checking the remaining rows of an interval

Rows already certified by a periodic range have nonzero rule codes. The records
below are consumed only by the other rows. Each checked interval yields a proposition
about every index in it with rule code zero, without any need to refer to the encoding
again.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.BranchData

def scan (B : LocalBlock) (D : RangeData) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | lo, k + 1, n =>
    if D.ruleCode lo = 0 then
      let c := read B.keys.stage n
      c.check B (B.keys.row lo) D.localPeriod && scan B D (lo + 1) k c.next
    else scan B D (lo + 1) k n

def Covers (B : LocalBlock) (D : RangeData) (a b : ℕ) : Prop :=
  B.valid → ∀ i, a ≤ i → i < b → D.ruleCode i = 0 →
    ∀ m : ℕ, 5000 < m → Squarefree m → Extension.covered B.keys.stage (B.keys.row i) m

theorem scan_sound {B : LocalBlock} {D : RangeData} {lo k n : ℕ}
    (h : scan B D lo k n = true) : Covers B D lo (lo + k) := by
  induction k generalizing lo n with
  | zero => intro _ i hi hj; omega
  | succ k ih =>
    intro hb i hi hj hz m hm hs
    rw [scan] at h
    split at h
    next =>
      rw [Bool.and_eq_true] at h
      rcases hi.eq_or_lt with rfl | hlt
      · exact Certificate.sound hb rfl h.1 hm hs
      · exact ih h.2 hb i hlt (by omega) hz m hm hs
    next hn =>
      have hne : lo ≠ i := fun he => hn (he.symm ▸ hz)
      exact ih h hb i (by omega) (by omega) hz m hm hs

theorem Covers.join {B : LocalBlock} {D : RangeData} {a b c : ℕ}
    (x : Covers B D a b) (y : Covers B D b c) : Covers B D a c := by
  intro hb i hi hj
  rcases lt_or_ge i b with h | h
  · exact x hb i hi h
  · exact y hb i h hj

end NumberTheory.QuadraticForms.Internal.Sieve.BranchData
