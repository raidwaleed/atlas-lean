/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallBase
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallChecked
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallPacking
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallDistinct
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open NumberField IsCyclotomicExtension
namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Small

private theorem packing_test {s r l T X W : ℕ} (hl : 0 < l) (hx : 0 < X)
    (hX : T ≤ X) (hw : W ^ l ≤ 2 * X ^ (r - 1)) (ht : packTest r l T s = true)
    (h : 1 ≤ (W : ℝ) ^ (2 * s) * (42 * s / (10 * (l : ℝ) * X)) ^ 2 * 2 ^ (r - 3)) : False := by
  obtain ⟨hd, hlt⟩ := of_decide_eq_true ht
  have hb : (10 * l) ^ 2 * X ^ 2 ≤ W ^ (2 * s) * ((42 * s) ^ 2 * 2 ^ (r - 3)) := by
    rw [div_pow, mul_pow (10 * (l : ℝ))] at h
    field_simp at h
    exact_mod_cast (show (10 * (l : ℝ)) ^ 2 * (X : ℝ) ^ 2 ≤
      (W : ℝ) ^ (2 * s) * ((42 * (s : ℝ)) ^ 2 * 2 ^ (r - 3)) by linarith only [h])
  have hu := Nat.pow_le_pow_left hb l
  rw [mul_pow, mul_pow (W ^ (2 * s)), ← pow_mul, ← pow_mul, pow_right_comm W] at hu
  have hu' := hu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw (2 * s)))
  rw [mul_pow 2, ← pow_mul X (r - 1), mul_comm (r - 1) (2 * s)] at hu'
  have hcon := hlt.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX _))
  have hlt' := Nat.mul_lt_mul_of_pos_right hcon (Nat.pow_pos hx (n := 2 * s * (r - 1)))
  rw [mul_assoc ((10 * l) ^ (2 * l)), ← pow_add, Nat.sub_add_cancel hd.le] at hlt'
  exact hlt'.not_ge (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hu')

private theorem distinct_test {r l T X W c : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) (hr23 : r ≤ 23)
    (hl : l.Prime) (hl5 : 5 ≤ l) (hx : 256 ≤ X) (hX : T ≤ X) (hw : 1 ≤ W) (hc : c = 1 ∨ c = r)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ l)
    (hlo : X ^ (r - 1) ≤ c * W ^ l) (hhi : W ^ l ≤ 2 * X ^ (r - 1))
    (ht : distinctTest r l T = true) (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {r} ℚ L] {ζ U : L} (hz : IsPrimitiveRoot ζ r)
    (hu : U ^ l = ((X : L) - ζ) / ((X : L) - ζ⁻¹)) : False := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hrl, hlt⟩ := of_decide_eq_true ha
  rcases distinct_phases hr hr7 hr23 hx hw hc hl hrl he L hz hu with h | h
  · exact packing_test hl.pos (by omega) hX hhi hb (by simpa using h)
  have hn := split_norm_identity hr (by omega) (by omega : 2 ≤ X) hc hl (by omega) he L hz hu
  have hn' := congrArg (fun t : ℚ => (t : ℝ)) hn
  simp only [Rat.cast_mul, Rat.cast_natCast] at hn'
  have hbase : c * W * l ≤ r * 2 ^ (l - r + 1) := by
    have hz' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (c : ℝ) * W)
    rw [mul_left_comm, hn', mul_comm (2 ^ (l - r + 1) : ℝ)] at hz'
    exact_mod_cast hz'
  have hpow := Nat.pow_le_pow_left hbase l
  rw [mul_pow (c * W), mul_pow c] at hpow
  have hh := hlt.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX _))
  have hcw := hlo.trans (Nat.mul_le_mul_right _ (Nat.le_pow (a := c) hl.pos))
  exact hh.not_ge ((Nat.mul_le_mul_left _ hcw).trans (by rwa [mul_comm]))

public theorem off_diagonal {r X W c l : ℕ} (hr : r ∈ [7, 11, 13, 17, 19, 23])
    (hx : 256 ≤ X) (hc : c = 1 ∨ c = r) (hl : l.Prime) (hl5 : 5 ≤ l) (hne : l ≠ r)
    (hd : ¬l ∣ r - 1) (he : (X ^ r - 1) / (X - 1) = c * W ^ l) : False := by
  obtain ⟨hrp, hr7, hr23⟩ : r.Prime ∧ 7 ≤ r ∧ r ≤ 23 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have : Fact r.Prime := ⟨hrp⟩
  have hx2 : 2 ≤ X := by omega
  have hl3 : 3 ≤ l := by omega
  let L := CyclotomicField r ℚ
  have : IsCyclotomicExtension {r} ℚ L := CyclotomicField.isCyclotomicExtension r ℚ
  have : NumberField L := IsCyclotomicExtension.numberField {r} ℚ L
  let φ : L →+* ℂ := Classical.arbitrary _
  have hz := zeta_spec r ℚ L
  obtain ⟨U, hu⟩ := small_split hr hx2 hc hl hl3 hne (fun _ => by omega) he L hz
  obtain ⟨V, hv⟩ := power_family hrp hz hu
  obtain ⟨hw, hlo, hhi⟩ := size_bounds hr hx2 hc hl hl5 he
  have hw' := (Nat.le_mul_of_pos_left _ (by omega : 0 < c)).trans hhi
  have hb := pack_cutoff hrp hr7 hx hw hc hl hl3 he hz φ V hv hw'
  obtain ⟨T, rows, hT, htest⟩ := certificates hr hl hl5 hne hd hb
  have hX : T ≤ X := by
    rcases hT with h | ⟨hp, hs, ht⟩
    · exact h.trans hx
    have hle := (SmallSieve.packet_strong hrp (by omega) hl.pos hx2 hp hs hc he hz hu).2.2
    by_contra! h
    exact ht.not_ge (hle.trans (by gcongr))
  rcases htest with ht | ⟨hcard, ht⟩ | ht
  · exact count_forbidden hrp (by omega) hx hX hc hl hl5 he hlo hhi ht L hz hu
  · have ha := (pack_bound_two hrp (by omega) hx (by omega) hc hl hl3 he hz φ V hv hcard).1
    exact packing_test hl.pos (by omega) hX hw' ht (by norm_num; exact ha)
  · exact distinct_test hrp hr7 hr23 hl hl5 hx hX (by omega) hc he hlo hw' ht L hz hu

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Small
