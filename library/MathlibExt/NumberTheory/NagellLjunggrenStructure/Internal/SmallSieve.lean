/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSieveCheck
public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSieveLocal

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSieve

variable {r l t z g m X W c : ℕ}

public theorem checkTwist_sound (hr : r.Prime) (hr3 : 3 ≤ r) (hl : 0 < l) (ht : t.Prime)
    (h : checkTwist r l t z g m = true) {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {r} ℚ L] {ζ U : L} (hζ : IsPrimitiveRoot ζ r)
    (hU : U ^ l = ζ ^ m * (((X : L) - ζ) / ((X : L) - ζ⁻¹))) :
    (X : ZMod t) = 0 ∨ (X : ZMod t) = 1 ∨ (X : ZMod t) = -1 := by
  have : Fact t.Prime := ⟨ht⟩
  apply check_residues hr hr3 hl h
  exact fun _ hy => local_twist hr.pos hl (check_divides h) hζ hU hy

public theorem check_sound (hr : r.Prime) (hr3 : 3 ≤ r) (hl : 0 < l) (ht : t.Prime)
    (h : check r l t z g = true) {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {r} ℚ L] {ζ U : L} (hζ : IsPrimitiveRoot ζ r)
    (hU : U ^ l = ((X : L) - ζ) / ((X : L) - ζ⁻¹)) :
    (X : ZMod t) = 0 ∨ (X : ZMod t) = 1 ∨ (X : ZMod t) = -1 := by
  exact checkTwist_sound (m := 0) (U := U) hr hr3 hl ht h hζ (by simpa using hU)

-- If r is not an l-th power modulo t, the geometric sum distinguishes
-- the residue 1 from 0 and -1.
public theorem refine_residues (hr : r.Prime) (hr3 : 3 ≤ r) (hl : 0 < l) (ht : t.Prime)
    (hx : 2 ≤ X) (h : checkTwist r l t z g m = true)
    (hpow : r ^ ((t - 1) / l) % t ≠ 1) (he : (X ^ r - 1) / (X - 1) = c * W ^ l)
    (hres : (X : ZMod t) = 0 ∨ (X : ZMod t) = 1 ∨ (X : ZMod t) = -1) :
    (c = 1 → (X : ZMod t) = 0 ∨ (X : ZMod t) = -1) ∧ (c = r → (X : ZMod t) = 1) := by
  have : Fact t.Prime := ⟨ht⟩
  have hd := check_divides h
  have hrt : r ∣ t - 1 := by
    simp only [checkTwist, Bool.and_eq_true, beq_iff_eq] at h
    exact Nat.dvd_of_mod_eq_zero h.1.1.1.1.1.1.1
  have ht1 := ht.one_lt
  have hne : (r : ZMod t) ≠ 0 := by
    have := Nat.le_of_dvd (show 0 < t - 1 by omega) hrt
    exact (ZMod.natCast_eq_zero_iff r t).not.mpr (Nat.not_dvd_of_pos_of_lt hr.pos (by omega))
  have hp : (r : ZMod t) ^ ((t - 1) / l) ≠ 1 := by
    intro h'
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod t), ZMod.natCast_eq_natCast_iff] at h'
    exact hpow (Eq.trans h' (Nat.mod_eq_of_lt ht1))
  rw [← Nat.geomSum_eq hx] at he
  have hs := congrArg (Nat.cast : ℕ → ZMod t) he
  push_cast at hs
  have same {a : ZMod t} (ha : a ≠ 0) (heq : a = (c : ZMod t) * (W : ZMod t) ^ l) :
      a ^ ((t - 1) / l) = (c : ZMod t) ^ ((t - 1) / l) := by
    have hw : (W : ZMod t) ≠ 0 := fun h0 => ha (by rw [heq, h0, zero_pow hl.ne', mul_zero])
    rw [heq, mul_pow, ← pow_mul, Nat.mul_div_cancel' hd, ZMod.pow_card_sub_one_eq_one hw, mul_one]
  constructor
  · intro hc
    rcases hres with h0 | h1 | hneg
    · exact .inl h0
    · rw [h1, one_geom_sum] at hs
      exact (hp ((same hne hs).trans (by rw [hc, Nat.cast_one, one_pow]))).elim
    · exact .inr hneg
  · intro hc
    by_contra hn
    have he1 : (∑ i ∈ Finset.range r, (X : ZMod t) ^ i) = 1 := by
      rcases hres with h0 | h1 | hneg
      · rw [h0]
        simpa [zero_pow hr.ne_zero] using geom_sum_mul (0 : ZMod t) r
      · exact (hn h1).elim
      · have hodd := Nat.not_even_iff_odd.mpr (hr.odd_of_ne_two (by omega))
        rw [hneg, neg_one_geom_sum, ite_eq_right hodd]
    rw [he1] at hs
    have hbad := same one_ne_zero hs
    rw [hc, one_pow] at hbad
    exact hp hbad.symm

end MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSieve
