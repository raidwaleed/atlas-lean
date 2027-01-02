/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureTrace
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureHeightBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Module NumberField

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {K I : Type*} [Field K] [NumberField K] {p d M l H B : ℕ}

private theorem count_boxes [Fintype I] [DecidableEq I] (hd : Fintype.card I = d) (hd0 : 0 < d)
    (hM : 0 < M) (hsize : 2 * (d * (2 * M * (d * H * B))) + 1 ≤ H ^ 2) :
    Fintype.card (Fin M → I → Fin (2 * (d * (2 * M * (d * H * B))) + 1)) <
      Fintype.card (Fin (2 * M) → I → Fin (H + 1)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, hd, ← pow_mul]
  rw [show d * (2 * M) = 2 * (d * M) by ring, pow_mul (H + 1) 2]
  exact Nat.pow_lt_pow_left (hsize.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _)
    (by decide))) (Nat.mul_pos hd0 hM).ne'

-- An integral matrix with twice as many columns as rows has a small kernel vector.
private theorem small_kernel [Fintype I] (b : Basis I ℚ K) (hd : Fintype.card I = d)
    (hi : ∀ j, IsIntegral ℤ (b j)) (hb : ∀ (σ : K →+* ℂ) j, ‖σ (b j)‖ = 1)
    (hd0 : 0 < d) (hM : 0 < M) (hsize : 2 * (d * (2 * M * (d * H * B))) + 1 ≤ H ^ 2)
    (f : Fin M → Fin (2 * M) → K) (hf : ∀ v i, IsIntegral ℤ (f v i))
    (hB : ∀ v i (σ : K →+* ℂ), ‖σ (f v i)‖ ≤ B) :
    ∃ a : Fin (2 * M) → K, a ≠ 0 ∧ (∀ i, IsIntegral ℤ (a i)) ∧
      (∀ (σ : K →+* ℂ) i, ‖σ (a i)‖ ≤ (d : ℝ) * H) ∧ ∀ v, ∑ i, a i * f v i = 0 := by
  classical
  obtain ⟨w, hw, hwI, hwB, hwD⟩ := basis_box b hd hi hb H
  let y (v : Fin M) (x : Fin (2 * M) → I → Fin (H + 1)) := ∑ i, w (x i) * f v i
  have hY (v : Fin M) (x : Fin (2 * M) → I → Fin (H + 1)) : IsIntegral ℤ (y v x) :=
    IsIntegral.sum _ fun i _ ↦ (hwI (x i)).mul (hf v i)
  have hR (v : Fin M) (x : Fin (2 * M) → I → Fin (H + 1)) (σ : K →+* ℂ) :
      ‖σ (y v x)‖ ≤ (↑(2 * M * (d * H * B) : ℕ) : ℝ) := by
    unfold y
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin (2 * M), (d : ℝ) * H * B := by
        refine sum_le_sum ?_
        intro i _
        rw [map_mul, norm_mul]
        exact mul_le_mul (hwB _ σ) (hB v i σ) (norm_nonneg _) (by positivity)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
  have hdim : finrank ℚ K = d := (finrank_eq_card_basis b).trans hd
  choose g hg using fun v ↦ trace_box b hdim hi hb (y v) (hY v) (hR v)
  obtain ⟨x, z, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x v ↦ g v x) (count_boxes hd hd0 hM hsize)
  refine ⟨fun i ↦ w (x i) - w (z i), ?_, fun i ↦ (hwI _).sub (hwI _),
    fun σ i ↦ hwD _ _ σ, ?_⟩
  · intro hzero
    exact hne (funext fun i ↦ hw (sub_eq_zero.mp (congrFun hzero i)))
  · intro v
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (hg v x z (congrFun heq v))

-- Apply the trace pigeonhole to the first M rows after clearing their denominators.
public theorem small_coefficients [IsCyclotomicExtension {p} ℚ K] (hp : p.Prime) (hp29 : 29 ≤ p)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hl : 3 ≤ l) (hM : 2 * (p - 1) ≤ M)
    (f : ℕ → Fin (2 * M) → K)
    (hf : ∀ v i, IsIntegral ℤ ((l : K) ^ (v + v / 2) * f v i))
    (hb : ∀ v i (σ : K →+* ℂ), ‖σ (f v i)‖ ≤ (2 : ℝ) ^ (v + (p - 1))) :
    ∃ a : Fin (2 * M) → K, a ≠ 0 ∧ (∀ i, IsIntegral ℤ (a i)) ∧
      (∀ (σ : K →+* ℂ) i, ‖σ (a i)‖ ≤ ((p - 1 : ℕ) : ℝ) * (l : ℝ) ^ (3 * M)) ∧
      ∀ v : ℕ, v < M → ∑ i, a i * f v i = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let P := hζ.powerBasis ℚ
  have hd : Fintype.card (Fin P.dim) = p - 1 := by
    rw [Fintype.card_fin, ← P.finrank, IsCyclotomicExtension.Rat.finrank p K, Nat.totient_prime hp]
  have hi (i : Fin P.dim) : IsIntegral ℤ (P.basis i) := by
    rw [P.basis_eq_pow, show P.gen = ζ from hζ.powerBasis_gen ℚ]
    exact (hζ.isIntegral hp.pos).pow _
  have hunit (σ : K →+* ℂ) (i : Fin P.dim) : ‖σ (P.basis i)‖ = 1 := by
    rw [P.basis_eq_pow, show P.gen = ζ from hζ.powerBasis_gen ℚ, map_pow, norm_pow,
      Complex.norm_eq_one_of_pow_eq_one (show σ ζ ^ p = 1 by rw [← map_pow, hζ.pow_eq_one, map_one])
        hp.ne_zero, one_pow]
  let g (v : Fin M) (i : Fin (2 * M)) := (l : K) ^ (v.val + v.val / 2) * f v.val i
  have hB (v : Fin M) (i : Fin (2 * M)) (σ : K →+* ℂ) :
      ‖σ (g v i)‖ ≤ (↑(l ^ (M + M / 2) * 2 ^ (M + (p - 1)) : ℕ) : ℝ) := by
    have hv := v.isLt
    have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
    have hpow := hb v.val i σ
    unfold g
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    push_cast
    apply mul_le_mul (pow_le_pow_right₀ hl' (by omega)) (hpow.trans ?_) (norm_nonneg _)
      (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨a, ha, hai, han, he⟩ := small_kernel P.basis hd hi hunit (by omega) (by omega)
    (trace_card_bound (by omega) hM hl) g (fun v i ↦ hf v.val i) hB
  refine ⟨a, ha, hai, ?_, ?_⟩
  · simpa only [Nat.cast_pow] using han
  intro v hv
  have hpw : (l : K) ^ (v + v / 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  apply (mul_eq_zero.mp ?_).resolve_left hpw
  rw [mul_sum]
  simpa only [g, mul_left_comm (a _) ((l : K) ^ (v + v / 2))] using he ⟨v, hv⟩

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
