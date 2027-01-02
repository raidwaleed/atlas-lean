/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open scoped NumberField
open NumberField Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallDiagonal

variable {L : Type*} [Field L] [NumberField L] {r h W N : ℕ}

-- Multiply all the terms by the same r-th root of the denominator in ℂ.
private lemma scaled_sum {ι : Type*} {s : Finset ι} (hr : 0 < r) (D : L) (x : ι → L)
    (hi : ∀ i ∈ s, IsIntegral ℤ (D * x i ^ r)) : IsIntegral ℤ (D * (∑ i ∈ s, x i) ^ r) := by
  let φ := (IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)).toRingHom.toIntAlgHom
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (φ D) hr
  have h (i : ι) (hmem : i ∈ s) : IsIntegral ℤ (d * φ (x i)) := by
    apply IsIntegral.of_pow hr
    rw [mul_pow, hd, ← map_pow, ← map_mul]
    exact (hi i hmem).map φ
  apply (isIntegral_algHom_iff φ φ.injective).mp
  rw [map_mul, map_pow, map_sum, ← hd, ← mul_pow, mul_sum]
  exact (IsIntegral.sum _ h).pow r

private lemma norm_le (a : 𝓞 L) (ha : ∀ ψ : L →+* ℂ, ‖ψ (a : L)‖ ≤ (N : ℝ)) :
    (Algebra.norm ℤ a).natAbs ≤ N ^ Module.finrank ℚ L := by
  have he : (algebraMap ℚ ℂ) (Algebra.norm ℚ (a : L)) = ((Algebra.norm ℤ a : ℤ) : ℂ) := by
    rw [← Algebra.coe_norm_int, map_intCast]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, ← he,
    Algebra.norm_eq_prod_embeddings, norm_prod, Nat.cast_pow]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun ψ _ => ha ψ.toRingHom)).trans_eq ?_
  rw [prod_const, card_univ, AlgHom.card]

private lemma norm_lower (hr : 0 < r) (hw : 0 < W) {D : 𝓞 L}
    (hD : (Algebra.norm ℤ D).natAbs = W ^ r) {H : L} (hh : H ≠ 0)
    (hint : IsIntegral ℤ ((D : L) * H ^ r)) : 1 ≤ (W : ℚ) * |Algebra.norm ℚ H| := by
  have hd0 : D ≠ 0 := (Algebra.norm_ne_zero_iff (R := ℤ)).mp (Int.natAbs_ne_zero.mp
    (hD.symm ▸ (pow_pos hw r).ne'))
  let Z : 𝓞 L := ⟨(D : L) * H ^ r, hint⟩
  have hZ : (Z : L) = (D : L) * H ^ r := rfl
  have hZ0 : Z ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mp
    (mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr hd0) (pow_ne_zero _ hh))
  have hlo : 1 ≤ (Algebra.norm ℤ Z).natAbs :=
    Int.natAbs_pos.mpr ((Algebra.norm_ne_zero_iff (R := ℤ)).mpr hZ0)
  have he : |Algebra.norm ℚ (D : L)| = (W : ℚ) ^ r := by
    rw [← Algebra.coe_norm_int, ← Int.cast_abs, ← Nat.cast_natAbs, hD, Nat.cast_pow]
  have h : (1 : ℚ) ≤ (Algebra.norm ℤ Z).natAbs := by exact_mod_cast hlo
  rw [Nat.cast_natAbs, Int.cast_abs, Algebra.coe_norm_int, hZ, map_mul, map_pow, abs_mul, he,
    abs_pow, ← mul_pow] at h
  exact le_of_pow_le_pow_left₀ hr.ne' (by positivity) (by rwa [one_pow])

-- At the least index i with nonzero coefficient, all the other terms admit
-- the extra denominator F^(i+1) after clearing the r-th powers.
private lemma pivot (hr : 0 < r) (ho : Odd r) {F D : 𝓞 L} (hf : F ≠ 0)
    {x : Fin (h + 1) → L} (hx : ∑ i, x i = 0) {A : Fin (h + 1) → 𝓞 L} (ha : A ≠ 0)
    (t : Fin (h + 1) → 𝓞 L) (hcop : ∀ i, IsCoprime F (t i))
    (hid : ∀ i, (D : L) * x i ^ r = algebraMap (𝓞 L) L (F ^ i.val * (A i ^ r * t i))) :
    ∃ i, A i ≠ 0 ∧ F ∣ A i ^ r := by
  classical
  let s := univ.filter fun i => A i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i := s.min' hs
  have hi : A i ≠ 0 := (mem_filter.mp (s.min'_mem hs)).2
  let e := algebraMap (𝓞 L) L
  let P := F ^ (i.val + 1)
  have hp : e P ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (pow_ne_zero _ hf)
  have hrest (j : Fin (h + 1)) (hj : j ∈ univ.erase i) :
      IsIntegral ℤ (((D : L) / e P) * x j ^ r) := by
    rw [div_mul_eq_mul_div, hid]
    have hd : P ∣ F ^ j.val * (A j ^ r * t j) := by
      by_cases hj0 : A j = 0
      · rw [hj0, zero_pow hr.ne', zero_mul, mul_zero]
        exact dvd_zero _
      have hij : i < j := lt_of_le_of_ne (s.min'_le _ (mem_filter.mpr ⟨mem_univ _, hj0⟩))
        (mem_erase.mp hj).1.symm
      exact dvd_mul_of_dvd_left (pow_dvd_pow F (show i.val + 1 ≤ j.val from hij)) _
    obtain ⟨q, hq⟩ := hd
    rw [hq, map_mul, mul_div_cancel_left₀ _ hp]
    exact q.property
  have hsum := scaled_sum (s := univ.erase i) hr ((D : L) / e P) x hrest
  have her : ∑ j ∈ univ.erase i, x j = -x i :=
    eq_neg_of_add_eq_zero_left ((sum_erase_add _ x (mem_univ i)).trans hx)
  rw [her, ho.neg_pow, mul_neg, div_mul_eq_mul_div, hid] at hsum
  let y := F ^ i.val * (A i ^ r * t i)
  have hint : IsIntegral ℤ (e y / e P) := by
    have h := hsum.neg
    rw [neg_neg] at h
    exact h
  let z : 𝓞 L := ⟨e y / e P, hint⟩
  have hd : P ∣ y := by
    refine ⟨z, RingOfIntegers.coe_injective ?_⟩
    change e y = e (P * z)
    rw [map_mul]
    exact (mul_div_cancel₀ _ hp).symm
  unfold P y at hd
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hf)] at hd
  exact ⟨i, hi, (hcop i).dvd_of_dvd_mul_right hd⟩

-- Either the sum vanishes and its first nonzero coefficient is large, or the
-- norm of the cleared sum gives the lower bound directly.
public lemma cleared_sum_bound (hr : 0 < r) (ho : Odd r) (hw : 0 < W)
    (F D : 𝓞 L) (hf : (Algebra.norm ℤ F).natAbs = W ^ r)
    (hd : (Algebra.norm ℤ D).natAbs = (W ^ N) ^ r)
    (x : Fin (h + 1) → L) (A : Fin (h + 1) → 𝓞 L) (ha : A ≠ 0)
    (hbig : ∀ (ψ : L →+* ℂ) i, ‖ψ (A i : L)‖ ≤ (h.factorial : ℝ))
    (t : Fin (h + 1) → 𝓞 L) (hcop : ∀ i, IsCoprime F (t i))
    (hid : ∀ i, (D : L) * x i ^ r = algebraMap (𝓞 L) L (F ^ i.val * (A i ^ r * t i))) :
    W ≤ h.factorial ^ Module.finrank ℚ L ∨
      1 ≤ (W : ℚ) ^ N * |Algebra.norm ℚ (∑ i, x i)| := by
  by_cases hh : (∑ i, x i) = 0
  · left
    have hf0 : F ≠ 0 := (Algebra.norm_ne_zero_iff (R := ℤ)).mp
      (Int.natAbs_ne_zero.mp (hf.symm ▸ (pow_pos hw r).ne'))
    obtain ⟨i, hi, hdiv⟩ := pivot hr ho hf0 hh ha t hcop hid
    have hnorm := Int.natAbs_dvd_natAbs.mpr (map_dvd (Algebra.norm ℤ) hdiv)
    rw [hf, map_pow, Int.natAbs_pow, Nat.pow_dvd_pow_iff hr.ne'] at hnorm
    have hpos := Int.natAbs_pos.mpr ((Algebra.norm_ne_zero_iff (R := ℤ)).mpr hi)
    exact (Nat.le_of_dvd hpos hnorm).trans (norm_le _ (fun ψ => hbig ψ i))
  · right
    rw [← Nat.cast_pow]
    refine norm_lower hr (pow_pos hw N) hd hh (scaled_sum hr (D : L) x ?_)
    intro i _
    rw [hid]
    exact (F ^ i.val * (A i ^ r * t i)).property

end MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallDiagonal
