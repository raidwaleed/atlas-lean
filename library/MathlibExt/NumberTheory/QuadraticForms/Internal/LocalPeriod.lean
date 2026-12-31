/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.LocalTable
import Mathlib.Tactic.Ring

/-!
# Period reduction of a local residue mask

Only a small period of a translated table may be relevant. To lift a masked residue
to the full modulus, first invert the unit scale at full precision, then use that
its square is one at the smaller precision. The lift is not a search over the table.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.LocalTable

local notation "Vec3" => Fin 3 → ℤ

/- The period divides the modulus, and at every index below the modulus the test at the reduced
index suffices. -/
def periodic (L : LocalTable) (r : ℕ) : Bool :=
  decide (0 < L.modulus ∧ 0 < r ∧ r ∣ L.modulus) &&
    (List.range L.modulus).all fun k => !(L.mask.testBit (k % r)) || L.mask.testBit k

private theorem solve_residue {Q r a n : ℤ} (hQ : 0 < Q) (hd : r ∣ Q)
    (hu : IsCoprime Q a) (ha : r ∣ a ^ 2 - 1) :
    ∃ k : ℕ, (k : ℤ) < Q ∧ Q ∣ a ^ 2 * k - n ∧ (k : ℤ) % r = n % r := by
  obtain ⟨k, hk, h⟩ := solve_congruence (hu.symm.pow_left (m := 2)) hQ n
  have hres : r ∣ k - n := by
    convert dvd_sub (hd.trans h) (ha.mul_right (k : ℤ)) using 1
    ring
  exact ⟨k, hk, h, (Int.modEq_iff_dvd.mpr hres).symm⟩

/- A periodic local mask accepts a smaller residue even when the unit and translation
are specified at full precision. -/
theorem of_period {L : LocalTable} [Fact L.p.Prime] {A : Extension} (hc : L.check A.T = true)
    (hs : A.T.IsSymm) {r : ℕ} (hr : L.periodic r = true) {v : Vec3} {a w n : ℤ} {m : ℕ}
    (hp : IsCoprime (L.p : ℤ) a) (hu : IsCoprime (L.modulus : ℤ) a) (ha : (r : ℤ) ∣ a ^ 2 - 1)
    (hlin : ∀ i, (L.modulus : ℤ) ∣ (A.T *ᵥ v) i + w * A.b i - a * L.b i)
    (hm : A.value v w + 2 * n = 2 * m) (hn : L.mask.testBit (n % r).toNat = true) :
    A.solubleAt L.p m w := by
  simp only [periodic, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨hQ, _, hd⟩, htag⟩ := hr
  obtain ⟨k, hk, hdvd, hmod⟩ := solve_residue (n := n) (Int.natCast_pos.mpr hQ)
    (Int.natCast_dvd_natCast.mpr hd) hu ha
  have hbit := List.all_eq_true.mp htag k (List.mem_range.mpr (by exact_mod_cast hk))
  have hk' : k % r = (n % r).toNat := by
    rw [← hmod, ← Int.natCast_emod, Int.toNat_natCast]
  rw [hk', hn, Bool.not_true, Bool.false_or] at hbit
  refine soluble hc hs hp hlin ?_ hbit
  rw [← hm]
  convert mul_dvd_mul_left 2 hdvd using 1
  ring

end NumberTheory.QuadraticForms.Internal.LocalTable
