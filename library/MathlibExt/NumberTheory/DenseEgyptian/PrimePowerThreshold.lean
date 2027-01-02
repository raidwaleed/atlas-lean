/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Rat.Lemmas

/-!
# Prime-power cutoffs as divisibility by an lcm

A denominator meets a positive prime-power cutoff exactly when it divides the
lcm of the initial interval. This condition is preserved by rational addition
and subtraction.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset

/-- A natural number divides the lcm through `N ≥ 1` exactly when every prime power
that divides it is at most `N`. -/
public theorem dvd_lcmUpto_iff {d N : ℕ} (hN : 0 < N) :
    d ∣ N.lcmUpto ↔ ∀ q : ℕ, IsPrimePow q → q ∣ d → q ≤ N := by
  constructor
  · intro hd q hq hqd
    obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff q).mp hq
    have he := (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero N)).mp (hqd.trans hd)
    rw [Nat.factorization_lcmUpto _ hp] at he
    exact Nat.pow_le_of_le_log hN.ne' he
  · intro h
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hpk
    by_cases hk : k = 0
    · simp [hk]
    have hle := h _ (hp.isPrimePow.pow hk) hpk
    exact dvd_lcm (f := id) (mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, hle⟩)

/-- If both reduced denominators divide `K`, so does the reduced denominator of their sum. -/
public theorem add_den_dvd_of_both {r s : ℚ} {K : ℕ} (hr : r.den ∣ K) (hs : s.den ∣ K) :
    (r + s).den ∣ K := (Rat.add_den_dvd_lcm r s).trans (Nat.lcm_dvd hr hs)

/-- If both reduced denominators divide `K`, so does the reduced denominator of their difference. -/
public theorem sub_den_dvd_of_both {r s : ℚ} {K : ℕ} (hr : r.den ∣ K) (hs : s.den ∣ K) :
    (r - s).den ∣ K := (Rat.sub_den_dvd_lcm r s).trans (Nat.lcm_dvd hr hs)

end MathlibExt.NumberTheory.DenseEgyptian
