/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Int.GCD
/-!
# Greatest common divisors of finitely many integers

Small facts on the greatest common divisor of the values of an integer function on a finite set.
-/

@[expose] public section

namespace MathlibExt.Topology.Annulus.Internal

variable {ι : Type*} {T : Finset ι} {f f' : ι → ℤ}

-- Two functions with the same common divisors have the same greatest common divisor.
theorem natAbs_finsetGcd_eq (h : ∀ d : ℤ, (∀ b ∈ T, d ∣ f b) ↔ ∀ b ∈ T, d ∣ f' b) :
    (T.gcd f).natAbs = (T.gcd f').natAbs := by
  refine Int.natAbs_eq_of_dvd_dvd ?_ ?_
  · exact Finset.dvd_gcd ((h _).1 fun b hb => Finset.gcd_dvd hb)
  · exact Finset.dvd_gcd ((h _).2 fun b hb => Finset.gcd_dvd hb)

-- The greatest common divisor of a function with one nonzero value.
theorem natAbs_finsetGcd_single {j : ι} (hj : j ∈ T) (h : ∀ b ∈ T, b ≠ j → f b = 0) :
    (T.gcd f).natAbs = (f j).natAbs := by
  refine Int.natAbs_eq_of_dvd_dvd (Finset.gcd_dvd hj) (Finset.dvd_gcd fun b hb => ?_)
  by_cases hbj : b = j
  · rw [hbj]
  · rw [h b hb hbj]
    exact dvd_zero _

-- The greatest common divisor of a function with two nonzero values.
theorem natAbs_finsetGcd_pair {j l : ι} (hj : j ∈ T) (hl : l ∈ T)
    (h : ∀ b ∈ T, b ≠ j → b ≠ l → f b = 0) : (T.gcd f).natAbs = Int.gcd (f j) (f l) := by
  rw [← Int.natAbs_natCast (Int.gcd (f j) (f l))]
  refine Int.natAbs_eq_of_dvd_dvd ?_ ?_
  · exact Int.dvd_coe_gcd (Finset.gcd_dvd hj) (Finset.gcd_dvd hl)
  · refine Finset.dvd_gcd fun b hb => ?_
    by_cases hbj : b = j
    · rw [hbj]
      exact Int.gcd_dvd_left _ _
    · by_cases hbl : b = l
      · rw [hbl]
        exact Int.gcd_dvd_right _ _
      · rw [h b hb hbj hbl]
        exact dvd_zero _

end MathlibExt.Topology.Annulus.Internal
