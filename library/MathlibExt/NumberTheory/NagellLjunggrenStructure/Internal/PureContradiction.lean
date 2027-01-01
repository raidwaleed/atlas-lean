/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureSeries
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureAnalysis
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureClear
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureObstruction
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PurePigeon
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset PowerSeries NumberField

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {ι K : Type*} [Field K] [NumberField K] [Fintype ι]

private theorem sum_shift {u : ℕ → ℂ} {t w : ℂ} (j : ℕ)
    (h : HasSum (fun v ↦ u v * t ^ v) w) :
    HasSum (fun v ↦ (if j ≤ v then u (v - j) else 0) * t ^ v) (w * t ^ j) := by
  rw [← hasSum_nat_add_iff' j, sum_eq_zero (fun i hi ↦ by
    rw [ite_eq_right (not_le.mpr (mem_range.mp hi)), zero_mul]), sub_zero]
  convert h.mul_right (t ^ j) using 1
  funext i
  rw [ite_eq_left (Nat.le_add_left j i), Nat.add_sub_cancel, pow_add, mul_assoc]

private theorem sum_combination {I : Type*} [Fintype I] {K' : Type*} [Field K']
    (σ : K' →+* ℂ) (t : K') (a U : I → K') (j : I → ℕ) (f : I → ℕ → K')
    (h : ∀ i, HasSum (fun n ↦ σ (f i n) * σ t ^ n) (σ (U i))) :
    HasSum (fun n ↦ σ (∑ i, a i * (if j i ≤ n then f i (n - j i) else 0)) * σ t ^ n)
      (σ (∑ i, a i * U i * t ^ j i)) := by
  simp only [map_sum, map_mul, map_pow, sum_mul, apply_ite σ, map_zero, mul_assoc]
  exact hasSum_sum (s := univ) (f := fun i n ↦ σ (a i) *
    ((if j i ≤ n then σ (f i (n - j i)) else 0) * σ t ^ n))
    (a := fun i ↦ σ (a i) * (σ (U i) * σ t ^ j i))
    fun i _ ↦ (sum_shift (u := fun v ↦ σ (f i v)) (j i) (h i)).mul_left _

-- Combine the shifted Taylor columns and use the selected embeddings where the phases agree.
public theorem pure_contradiction {p l X W s J M : ℕ} [IsCyclotomicExtension {p} ℚ K]
    (hp : p.Prime) (hp29 : 29 ≤ p) (hl : l = 3 ∨ l = 5) (hX : l ^ (3 * p ^ 2) < X)
    (hW : W ^ l ≤ X ^ (p - 1)) (hw : 0 < W) (hs : 4 ≤ s) (hd : p - 1 ≤ 2 * s ^ 2)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (σ : ι ≃ (K →+* ℂ)) (S : Finset ι)
    (hS : 2 * s ≤ S.card) (hM : 2 * (p - 1) ≤ M) (hMs : 8 * s * M ≤ 3 * p ^ 2)
    (hgap : 60 * (p - 1) * (l * J + l / 2 * (p - 1)) + l * (p - 1) ^ 2 ≤ 60 * l * S.card * M)
    (z : ι → K) (hz : ∀ i, IsIntegral ℤ (z i)) (hz1 : ∀ τ : K →+* ℂ, ∀ i, ‖τ (z i)‖ = 1)
    (e : Fin (2 * M) → ι → ℤ) (he : ∀ i a, (e i a).natAbs ≤ l)
    (j : Fin (2 * M) → ℕ) (hj : ∀ i, j i ≤ J) (U : Fin (2 * M) → K)
    (hU : ∀ i, IsIntegral ℤ ((W : K) ^ (l / 2) * U i))
    (hU1 : ∀ τ : K →+* ℂ, ∀ i, ‖τ (U i)‖ = 1)
    (hval : ∀ k ∈ S, ∀ i, σ k (U i) = value l (σ k ∘ z) (e i) (X : ℂ)⁻¹)
    (hrank : ∀ a : Fin (2 * M) → K,
      (∀ v : ℕ, v < 2 * M → ∑ i, a i *
        (if j i ≤ v then coeff (v - j i) (F l z (e i)) else 0) = 0) → a = 0) : False := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hc : Fintype.card ι = p - 1 := by
    rw [Fintype.card_congr σ, Embeddings.card, IsCyclotomicExtension.Rat.finrank p K,
      Nat.totient_prime hp]
  have hl3 : 3 ≤ l := by omega
  have hlp : l.Prime := by rcases hl with rfl | rfl <;> decide
  have hx : 4 ≤ X := by
    have hp2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (hl3.trans (Nat.le_self_pow (by omega) l)) hX)
  have hxR : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  let g (v : ℕ) (i : Fin (2 * M)) :=
    if j i ≤ v then coeff (v - j i) (F l z (e i)) else 0
  have hgi (v i) : IsIntegral ℤ ((l : K) ^ (v + v / 2) * g v i) := by
    unfold g
    split
    · have hle : v - j i + (v - j i) / 2 ≤ v + v / 2 := by omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
      rw [hr, pow_add, mul_right_comm]
      exact (F_integral_half hlp hl3 hz (e i) _).mul ((isIntegral_natCast _).pow _)
    · rw [mul_zero]
      exact isIntegral_zero
  have hgb (v i) (τ : K →+* ℂ) : ‖τ (g v i)‖ ≤ (2 : ℝ) ^ (v + (p - 1)) := by
    unfold g
    split
    · refine (norm_coeff_F τ hlp.ne_zero (hz1 τ) (he i) _).trans ?_
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · rw [map_zero, norm_zero]
      positivity
  obtain ⟨a, ha, hai, hab, hzero⟩ := small_coefficients hp hp29 hζ hl3 hM g hgi hgb
  let f (v : ℕ) := ∑ i, a i * g v i
  let Z := ∑ i, a i * U i * (X : K)⁻¹ ^ j i
  have hne : ∃ v < 2 * M, f v ≠ 0 := by
    by_contra! h
    exact ha (hrank a h)
  apply series_obstruction hl3 hX hx hW hw hs (by omega) hd hc σ S hS hM hMs hgap f Z hzero hne
  · intro v
    unfold f
    rw [mul_sum]
    apply IsIntegral.sum
    intro i _
    rw [mul_left_comm]
    exact (hai i).mul (hgi v i)
  · intro τ v
    unfold f
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin (2 * M), ((p - 1 : ℕ) : ℝ) * (l : ℝ) ^ (3 * M) *
          2 ^ (v + (p - 1)) := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [map_mul, norm_mul]
        exact mul_le_mul (hab τ i) (hgb v i τ) (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  · have hX0 : (X : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold Z
    rw [mul_sum]
    apply IsIntegral.sum
    intro i _
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    convert ((hai i).mul (hU i)).mul ((isIntegral_natCast (R := ℤ) (B := K) X).pow
      (J - j i)) using 1
    rw [pow_sub₀ _ hX0 (hj i), inv_pow]
    ring
  · intro τ
    unfold Z
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin (2 * M), ((p - 1 : ℕ) : ℝ) * (l : ℝ) ^ (3 * M) := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [map_mul, map_mul, map_pow, map_inv₀, map_natCast, norm_mul, norm_mul,
          hU1, mul_one, norm_pow, norm_inv, Complex.norm_natCast]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hxR).le)).trans (hab τ i)
      _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rfl
  · intro k hk
    have h : ∀ i, HasSum (fun n ↦ σ k (coeff n (F l z (e i))) * σ k (X : K)⁻¹ ^ n)
        (σ k (U i)) := by
      intro i
      rw [hval k hk i, map_inv₀, map_natCast]
      apply hasSum_F
      intro u
      rw [norm_mul, hz1, one_mul, norm_inv, Complex.norm_natCast]
      exact inv_lt_one_of_one_lt₀ hxR
    have hsum := sum_combination (σ k) (X : K)⁻¹ a U j
      (fun i n ↦ coeff n (F l z (e i))) h
    simpa only [map_inv₀, map_natCast] using hsum

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
