/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Tactic.Positivity

open scoped NumberField
open Finset NumberField

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {ι K : Type*} [Field K] [NumberField K] [Fintype ι]

private theorem norm_lower (σ : ι ≃ (K →+* ℂ)) {x : K} (hx : IsIntegral ℤ x) (hne : x ≠ 0) :
    1 ≤ ∏ i, ‖σ i x‖ := by
  let a : 𝓞 K := ⟨x, hx⟩
  have ha : a ≠ 0 := fun h ↦ hne (congrArg (algebraMap (𝓞 K) K) h |>.trans (map_zero _))
  have hnorm : (↑(Algebra.norm ℤ a) : ℂ) = ∏ i, σ i x := by
    calc
      _ = algebraMap ℚ ℂ (Algebra.norm ℚ (a : K)) := by rw [← Algebra.coe_norm_int, map_intCast]
      _ = ∏ τ : K →ₐ[ℚ] ℂ, τ x := Algebra.norm_eq_prod_embeddings ℚ ℂ _
      _ = _ := (Fintype.prod_equiv (σ.trans (RingHom.equivRatAlgHom K ℂ))
        (fun i ↦ σ i x) (fun τ ↦ τ x) (fun _ ↦ rfl)).symm
  have hp : 0 < |Algebra.norm ℤ a| := abs_pos.mpr (Algebra.norm_ne_zero_iff.mpr ha)
  rw [← norm_prod, ← hnorm, Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast (show 1 ≤ |Algebra.norm ℤ a| by omega)

-- Use the bound B everywhere and the saving X^n at the selected embeddings.
public theorem vanish_scaled (σ : ι ≃ (K →+* ℂ)) (S : Finset ι) {x : K} {C B X n : ℕ}
    (hC : 0 < C) (hi : IsIntegral ℤ ((C : K) * x)) (hb : ∀ i, ‖σ i x‖ ≤ B)
    (hs : ∀ i ∈ S, ‖σ i x‖ * (X : ℝ) ^ n ≤ B)
    (hsize : (C * B) ^ Fintype.card ι < X ^ (n * S.card)) : x = 0 := by
  classical
  by_contra hne
  have hlow := norm_lower σ hi (mul_ne_zero (Nat.cast_ne_zero.mpr hC.ne') hne)
  have hweight : (∏ i : ι, if i ∈ S then (X : ℝ) ^ n else 1) = (X : ℝ) ^ (n * S.card) := by
    rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const, pow_mul]
  have hu : (X : ℝ) ^ (n * S.card) ≤ ((C : ℝ) * B) ^ Fintype.card ι := by
    calc
      _ ≤ (∏ i, ‖σ i ((C : K) * x)‖) * (X : ℝ) ^ (n * S.card) :=
        le_mul_of_one_le_left (by positivity) hlow
      _ = ∏ i, ‖σ i ((C : K) * x)‖ * (if i ∈ S then (X : ℝ) ^ n else 1) := by
        rw [← hweight, prod_mul_distrib]
      _ ≤ ∏ _i : ι, (C : ℝ) * B := by
        refine prod_le_prod₀ (fun i _ ↦ by split <;> positivity) ?_
        intro i _
        rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        split
        · exact hs i ‹_›
        · rw [mul_one]; exact hb i
      _ = _ := by rw [prod_const, card_univ]
  exact hsize.not_ge (by exact_mod_cast hu)

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
