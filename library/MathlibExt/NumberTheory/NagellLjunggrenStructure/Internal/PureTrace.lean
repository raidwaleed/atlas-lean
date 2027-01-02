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
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Linarith

open scoped NumberField
open NumberField Module Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {K I A : Type*} [Field K] [NumberField K] [Fintype I] {d : ℕ}

-- Use integral traces against a rational basis rather than inverting a coordinate matrix.
private theorem trace_bound (hd : finrank ℚ K = d) (x : 𝓞 K) {B : ℕ}
    (h : ∀ σ : K →+* ℂ, ‖σ (x : K)‖ ≤ B) : |Algebra.trace ℤ _ x| ≤ (d : ℤ) * B := by
  have he : (↑(Algebra.trace ℤ _ x) : ℂ) = ∑ σ : K →ₐ[ℚ] ℂ, σ (x : K) := by
    rw [← trace_eq_sum_embeddings, ← Algebra.coe_trace_int, map_intCast]
  have hle : ‖(↑(Algebra.trace ℤ _ x) : ℂ)‖ ≤ (d : ℝ) * B := by
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _σ : K →ₐ[ℚ] ℂ, (B : ℝ) := sum_le_sum (fun σ _ ↦ h σ.toRingHom)
      _ = _ := by rw [sum_const, card_univ, AlgHom.card, hd, nsmul_eq_mul]
  rw [Complex.norm_intCast, ← Int.cast_abs] at hle
  exact_mod_cast hle

omit [Fintype I] in
public theorem trace_box (b : Basis I ℚ K) (hd : finrank ℚ K = d)
    (hi : ∀ j, IsIntegral ℤ (b j)) (hb : ∀ (σ : K →+* ℂ) j, ‖σ (b j)‖ = 1)
    {B : ℕ} (f : A → K) (hf : ∀ a, IsIntegral ℤ (f a))
    (hB : ∀ a (σ : K →+* ℂ), ‖σ (f a)‖ ≤ B) :
    ∃ g : A → I → Fin (2 * (d * B) + 1), ∀ a c, g a = g c → f a = f c := by
  let x (a : A) (j : I) : 𝓞 K := ⟨f a * b j, (hf a).mul (hi j)⟩
  let t (a : A) (j : I) := Algebra.trace ℤ _ (x a j)
  have hsize (a : A) (j : I) : |t a j| ≤ (↑(d * B) : ℤ) := by
    rw [Nat.cast_mul]
    apply trace_bound hd (x a j)
    intro σ
    change ‖σ (f a * b j)‖ ≤ _
    rw [map_mul, norm_mul, hb, mul_one]
    exact hB a σ
  let g (a : A) (j : I) : Fin (2 * (d * B) + 1) :=
    ⟨(t a j + ↑(d * B)).toNat, by have := abs_le.mp (hsize a j); omega⟩
  refine ⟨g, ?_⟩
  intro a c he
  have htr : Algebra.traceForm ℚ K (f a) = Algebra.traceForm ℚ K (f c) := by
    apply b.ext
    intro j
    have hg : (g a j).val = (g c j).val := congrArg Fin.val (congrFun he j)
    have ht : t a j = t c j := by
      dsimp [g] at hg
      have := abs_le.mp (hsize a j)
      have := abs_le.mp (hsize c j)
      omega
    have hq := congrArg (fun i : ℤ ↦ (i : ℚ)) ht
    change (↑(Algebra.trace ℤ _ (x a j)) : ℚ) = ↑(Algebra.trace ℤ _ (x c j)) at hq
    rw [Algebra.coe_trace_int, Algebra.coe_trace_int] at hq
    exact hq
  exact (LinearMap.ker_eq_bot.mp
    (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mp (traceForm_nondegenerate ℚ K))) htr

-- Each input coefficient uses a full box in the power basis. Differences have the same bound.
public theorem basis_box (b : Basis I ℚ K) (hd : Fintype.card I = d)
    (hi : ∀ j, IsIntegral ℤ (b j)) (hb : ∀ (σ : K →+* ℂ) j, ‖σ (b j)‖ = 1) (H : ℕ) :
    ∃ w : (I → Fin (H + 1)) → K, Function.Injective w ∧ (∀ x, IsIntegral ℤ (w x)) ∧
      (∀ x (σ : K →+* ℂ), ‖σ (w x)‖ ≤ (d : ℝ) * H) ∧
      (∀ x y (σ : K →+* ℂ), ‖σ (w x - w y)‖ ≤ (d : ℝ) * H) := by
  let w (x : I → Fin (H + 1)) := ∑ j, ((x j).val : K) * b j
  have hw (x y : I → Fin (H + 1)) (σ : K →+* ℂ) : ‖σ (w x - w y)‖ ≤ (d : ℝ) * H := by
    unfold w
    rw [← sum_sub_distrib, map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : I, (H : ℝ) := by
        apply sum_le_sum
        intro j _
        rw [← sub_mul, map_mul, map_sub, map_natCast, map_natCast, norm_mul, hb, mul_one]
        have hxy : |((x j).val : ℤ) - (y j).val| ≤ (H : ℤ) := by
          have hx := (x j).isLt
          have hy := (y j).isLt
          rw [abs_le]
          omega
        have he : ((x j).val : ℂ) - (y j).val = (↑(((x j).val : ℤ) - (y j).val) : ℂ) := by
          push_cast
          rfl
        rw [he, Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast hxy
      _ = _ := by rw [sum_const, card_univ, hd, nsmul_eq_mul]
  refine ⟨w, ?_, ?_, ?_, hw⟩
  · intro x y he
    have hzero : ∑ j, (((x j).val : ℚ) - (y j).val) • b j = 0 := by
      simp only [Algebra.smul_def, map_sub, map_natCast, sub_mul, sum_sub_distrib]
      exact sub_eq_zero.mpr he
    funext j
    apply Fin.ext
    exact_mod_cast sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp b.linearIndependent) _ hzero j)
  · exact fun x ↦ IsIntegral.sum _ (fun j _ ↦ (isIntegral_natCast _).mul (hi j))
  · intro x σ
    have h0 : w 0 = 0 := by simp [w]
    simpa only [h0, sub_zero] using hw x 0 σ

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
