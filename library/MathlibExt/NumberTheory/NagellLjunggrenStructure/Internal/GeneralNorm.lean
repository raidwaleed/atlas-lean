/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SignedPowers

open scoped NumberField
open NumberField InfinitePlace Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private lemma integral_prod {L : Type*} [Field L] [NumberField L] (A : 𝓞 L) :
    ∏ w : InfinitePlace L, w (A : L) ^ mult w = ((Algebra.norm ℤ A).natAbs : ℝ) := by
  rw [prod_eq_abs_norm, ← Algebra.coe_norm_int, ← Int.cast_abs, Rat.cast_intCast,
    Int.abs_eq_natAbs, Int.cast_natCast]

public lemma cyclotomic_prod_le {p : ℕ} (hp : 5 ≤ p) (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {p} ℚ L] (φ : L →+* ℂ) (H : L)
    (h : ∀ ψ : L →+* ℂ, ‖ψ H‖ ≤ 2) :
    ∏ w : InfinitePlace L, w H ^ mult w ≤ ‖φ H‖ ^ 2 * 2 ^ (p - 3) := by
  classical
  have : NeZero p := ⟨by omega⟩
  have : IsTotallyComplex L := IsCyclotomicExtension.Rat.isTotallyComplex (n := p) L (by omega)
  let v := InfinitePlace.mk φ
  have hsum := add_sum_erase univ mult (mem_univ v)
  rw [sum_mult_eq, IsTotallyComplex.mult_eq, IsCyclotomicExtension.Rat.finrank p L] at hsum
  have hd : ∑ w ∈ univ.erase v, mult w ≤ p - 3 := by
    have := Nat.totient_lt p (by omega)
    omega
  rw [← mul_prod_erase univ (fun w : InfinitePlace L => w H ^ mult w) (mem_univ v),
    IsTotallyComplex.mult_eq]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (v H))
  calc
    ∏ w ∈ univ.erase v, w H ^ mult w ≤ ∏ w ∈ univ.erase v, (2 : ℝ) ^ mult w :=
      prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w H) _)
        (fun w _ => pow_le_pow_left₀ (apply_nonneg w H) ((le_iff_le H 2).mpr h w) _)
    _ ≤ _ := by rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ (by norm_num) hd

private theorem general_norm {p : ℕ} (hp : 5 ≤ p) (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {p} ℚ L] (φ : L →+* ℂ) {A B : 𝓞 L} (hB : B ≠ 0) (hAB : A ≠ B)
    (habs : ∀ ψ : L →+* ℂ, ‖ψ (A : L)‖ = ‖ψ (B : L)‖) :
    1 ≤ (((Algebra.norm ℤ B).natAbs : ℕ) : ℝ) * ‖φ (A : L) / φ (B : L) - 1‖ ^ 2 *
      2 ^ (p - 3) := by
  let H := (A : L) / (B : L) - 1
  have hB' : (B : L) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hB
  have hH : ∀ ψ : L →+* ℂ, ‖ψ H‖ ≤ 2 := by
    intro ψ
    have hb := norm_ne_zero_iff.mpr ((map_ne_zero ψ).mpr hB')
    unfold H
    rw [map_sub, map_div₀, map_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, habs ψ, div_self hb, norm_one, one_add_one_eq_two]
  have he : ((A - B : 𝓞 L) : L) = (B : L) * H := by
    change (A : L) - B = _
    unfold H
    rw [mul_sub, mul_div_cancel₀ _ hB', mul_one]
  have hpos : 0 < (Algebra.norm ℤ (A - B)).natAbs :=
    Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB))
  calc
    (1 : ℝ) ≤ ((Algebra.norm ℤ (A - B)).natAbs : ℝ) := by exact_mod_cast hpos
    _ = ((Algebra.norm ℤ B).natAbs : ℝ) * ∏ w : InfinitePlace L, w H ^ mult w := by
      rw [← integral_prod, he]
      simp only [map_mul, mul_pow, prod_mul_distrib, integral_prod]
    _ ≤ _ := by
      have h := cyclotomic_prod_le hp L φ H hH
      simp only [H, map_sub, map_div₀, map_one] at h
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

open SignedPowers

private lemma mass_map {L : Type*} [Field L] [NumberField L] (σ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    mass (RingOfIntegers.mapAlgEquiv σ x) = mass x := by
  apply congrArg Int.natAbs
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, Algebra.coe_norm_int]
  exact Algebra.norm_eq_of_algEquiv σ (x : L)

private lemma mass_eq {L : Type*} [Field L] [NumberField L] {x y : 𝓞 L}
    (habs : ∀ ψ : L →+* ℂ, ‖ψ (x : L)‖ = ‖ψ (y : L)‖) : mass x = mass y := by
  apply Nat.cast_injective (R := ℝ)
  unfold mass
  rw [← integral_prod, ← integral_prod]
  apply prod_congr rfl
  intro w _
  rw [← norm_embedding_eq, ← norm_embedding_eq, habs w.embedding]

public theorem general_mono_norm {p : ℕ} (hp : 5 ≤ p) (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {p} ℚ L] (φ : L →+* ℂ) (σ : L ≃ₐ[ℚ] L) {x y : 𝓞 L} {W : ℕ}
    (hw : 2 ≤ W) (hy : (Algebra.norm ℤ y).natAbs = W) (hxy : IsCoprime x y)
    (hcross : IsCoprime (x * y) (RingOfIntegers.mapAlgEquiv σ (x * y)))
    (habs : ∀ ψ : L →+* ℂ, ‖ψ (x : L)‖ = ‖ψ (y : L)‖) {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ (W : ℝ) ^ (a.natAbs + b.natAbs) *
      ‖(φ (x : L) / φ (y : L)) ^ a * (φ (σ (x : L)) / φ (σ (y : L))) ^ b - 1‖ ^ 2 *
      2 ^ (p - 3) := by
  let τ := RingOfIntegers.mapAlgEquiv σ
  let A := pick a x y ^ a.natAbs * pick b (τ x) (τ y) ^ b.natAbs
  let B := pick a y x ^ a.natAbs * pick b (τ y) (τ x) ^ b.natAbs
  change mass y = W at hy
  have hx : mass x = W := (mass_eq habs).trans hy
  have hD : mass B = W ^ (a.natAbs + b.natAbs) :=
    denom_mass hx hy ((mass_map σ x).trans hx) ((mass_map σ y).trans hy) a b
  have hB : 1 < mass B := by rw [hD]; exact Nat.one_lt_pow (by omega) hw
  have hnz {t : 𝓞 L} (ht : 1 < mass t) : t ≠ 0 :=
    (Algebra.norm_ne_zero_iff (R := ℤ)).mp (Int.natAbs_pos.mp (lt_trans zero_lt_one ht))
  have hAB : A ≠ B := by
    rw [map_mul] at hcross
    have cop : IsCoprime A B := mono_coprime hxy (hxy.map τ.toRingHom) hcross a b
    intro he
    rw [he, isCoprime_self] at cop
    exact not_unit hB cop
  have hemb (ψ : L →+* ℂ) : ‖ψ (A : L)‖ = ‖ψ (B : L)‖ := by
    let f := ψ.comp (algebraMap (𝓞 L) L)
    have swap {t u : 𝓞 L} (h : ‖f t‖ = ‖f u‖) (n : ℤ) :
        ‖f (pick n t u)‖ = ‖f (pick n u t)‖ := by
      unfold pick
      split
      · exact h
      · exact h.symm
    have hs : ‖f (τ x)‖ = ‖f (τ y)‖ := habs (ψ.comp σ.toRingHom)
    change ‖f A‖ = ‖f B‖
    simp only [A, B, map_mul, map_pow, norm_mul, norm_pow]
    rw [swap (t := x) (u := y) (habs ψ) a, swap hs b]
  have he : φ (A : L) / φ (B : L) = (φ (x : L) / φ (y : L)) ^ a *
      (φ (σ (x : L)) / φ (σ (y : L))) ^ b := by
    let f := φ.comp (algebraMap (𝓞 L) L)
    have hf : Function.Injective f := φ.injective.comp RingOfIntegers.coe_injective
    have hx' : x ≠ 0 := hnz (by rw [hx]; exact hw)
    have hy' : y ≠ 0 := hnz (by rw [hy]; exact hw)
    change f A / f B = (f x / f y) ^ a * (f (τ x) / f (τ y)) ^ b
    apply (div_eq_iff ((map_ne_zero_iff f hf).mpr (hnz hB))).mpr
    simp only [A, B, map_mul, map_pow]
    rw [mul_mul_mul_comm ((f x / f y) ^ a), pick_clear f hf hx' hy' a,
      pick_clear f hf ((map_ne_zero_iff τ τ.injective).mpr hx')
        ((map_ne_zero_iff τ τ.injective).mpr hy') b]
  have h := general_norm hp L φ (hnz hB) hAB hemb
  unfold mass at hD
  rwa [he, hD, Nat.cast_pow] at h

end MetaMathlibExt.NagellLjunggrenStructure.Internal
