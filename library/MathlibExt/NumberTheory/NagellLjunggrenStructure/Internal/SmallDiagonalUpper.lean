/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallDiagonalKernel
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallDiagonalPhase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset NumberField InfinitePlace
open scoped NumberField

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Small

variable {L : Type*} [Field L] [NumberField L] {r X h m : ℕ}

private theorem residual_bound {A v w : Fin (h + 1) → ℂ} {c : ℂ}
    (hA : ∀ i, ‖A i‖ ≤ (h.factorial : ℝ)) (hw : ∑ i, A i * w i = 0)
    (hv : ∀ i, ‖v i - c * w i‖ ≤ 3 / (X : ℝ)) :
    ‖∑ i, A i * v i‖ ≤ 3 * ((h + 1).factorial : ℝ) / X := by
  have h0 : ∑ i, A i * (c * w i) = 0 := by
    simp_rw [mul_left_comm (A _) c]
    rw [← mul_sum, hw, mul_zero]
  have hEq : ∑ i, A i * v i = ∑ i, A i * (v i - c * w i) := by
    simp only [mul_sub, sum_sub_distrib, h0, sub_zero]
  rw [hEq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (h + 1), (h.factorial : ℝ) * (3 / X) := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [norm_mul]
      exact mul_le_mul (hA i) (hv i) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
      ring

private theorem norm_bound [IsCyclotomicExtension {r} ℚ L] (hr : r.Prime) {b : ℝ}
    (H : L) (he : ∀ w : InfinitePlace L, ‖w.embedding H‖ ≤ b) :
    |(Algebra.norm ℚ H : ℝ)| ≤ b ^ (r - 1) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  rw [← Rat.cast_abs, ← prod_eq_abs_norm]
  calc
    _ ≤ ∏ w : InfinitePlace L, b ^ w.mult := by
      refine prod_le_prod₀ ?_ ?_
      · intro w _
        rw [← norm_embedding_eq]
        positivity
      · intro w _
        rw [← norm_embedding_eq]
        exact pow_le_pow_left₀ (norm_nonneg _) (he w) _
    _ = _ := by
      rw [prod_pow_eq_pow_sum, sum_mult_eq, IsCyclotomicExtension.Rat.finrank r L,
        Nat.totient_prime hr]

-- One homogeneous row at each complex place cancels all the leading phases there.
public theorem diagonal_upper [IsCyclotomicExtension {r} ℚ L] (hr : r.Prime) (hr7 : 7 ≤ r)
    (hrh : r = 2 * h + 1) (hx : 256 ≤ X) (a : Fin (h + 1) → Fin h → ℕ)
    (hsum : ∀ i, ∑ j, a i j ≤ r)
    (hmod : ∀ i, (∑ j, a i j * (j.val + 1)) ≡ (∑ j, a 0 j * (j.val + 1)) [MOD r])
    {ζ : L} (hz : IsPrimitiveRoot ζ r) (u : Fin h → L)
    (hu : ∀ j, u j ^ r = ζ ^ (m * (j.val + 1)) *
      (((X : L) - ζ ^ (j.val + 1)) / ((X : L) - (ζ ^ (j.val + 1))⁻¹))) :
    ∃ A : Fin (h + 1) → 𝓞 L, A ≠ 0 ∧
      (∀ (ψ : L →+* ℂ) i, ‖ψ (A i : L)‖ ≤ (h.factorial : ℝ)) ∧
      |(Algebra.norm ℚ (∑ i, (A i : L) * ∏ j, u j ^ a i j) : ℝ)| ≤
        (3 * ((h + 1).factorial : ℝ) / X) ^ (r - 1) := by
  classical
  have : NeZero r := ⟨hr.ne_zero⟩
  have hcard : Fintype.card (InfinitePlace L) = h := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero L (show 2 < r by omega),
      IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two r L, Nat.totient_prime hr]
    omega
  have hpow (ψ : L →+* ℂ) (j) : ψ (u j) ^ r = ψ ζ ^ (m * (j.val + 1)) *
      (((X : ℂ) - ψ ζ ^ (j.val + 1)) / ((X : ℂ) - (ψ ζ ^ (j.val + 1))⁻¹)) := by
    rw [← map_pow, hu]
    simp only [map_mul, map_pow, map_div₀, map_sub, map_natCast, map_inv₀]
  choose c b hrow using fun w : InfinitePlace L ↦ diagonal_row hr.pos hx a hsum hmod
    (hz.map_of_injective w.embedding.injective) (fun j ↦ w.embedding (u j)) (hpow w.embedding)
  let M : Matrix (InfinitePlace L) (Fin (h + 1)) (𝓞 L) := Matrix.of fun w i ↦ hz.toInteger ^ b w i
  obtain ⟨A, hA, hbound, hker⟩ := diagonal_kernel hcard M
  have hbig (ψ : L →+* ℂ) (i) : ‖ψ (A i : L)‖ ≤ (h.factorial : ℝ) := by
    refine hbound (ψ.comp (algebraMap (𝓞 L) L)) ?_ i
    intro w k
    change ‖(ψ.comp (algebraMap (𝓞 L) L)) (hz.toInteger ^ b w k)‖ = 1
    rw [map_pow, norm_pow]
    change ‖ψ ζ‖ ^ b w k = 1
    rw [Complex.norm_eq_one_of_pow_eq_one (hz.map_of_injective ψ.injective).pow_eq_one
      hr.ne_zero, one_pow]
  refine ⟨A, hA, hbig, ?_⟩
  apply norm_bound hr
  intro w
  let ψ := w.embedding
  have he : ∑ i, ψ (A i : L) * ψ ζ ^ b w i = 0 := by
    have he' := congrArg (ψ.comp (algebraMap (𝓞 L) L)) (hker w)
    simp only [map_sum, map_mul, M, Matrix.of_apply, map_pow, map_zero] at he'
    exact he'
  rw [map_sum]
  simp only [map_mul, map_prod, map_pow]
  exact residual_bound (hbig ψ) he (hrow w)

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Small
