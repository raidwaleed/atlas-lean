/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FiniteLossySourceConverseComplete

/-!
# Tests for `InformationTheory.finiteLossySourceConverse`
-/

open scoped NNReal ENNReal

namespace InformationTheory.FiniteLossySourceConverseTest

/-- Uniform distribution on `Bool`. -/
private noncomputable def unifBool : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool]
    norm_num [← two_mul, ENNReal.mul_inv_cancel])

/-- Hamming distortion on `Bool`. -/
private def hammingBool (x y : Bool) : ℝ≥0 :=
  if x = y then 0 else 1

private lemma unifBool_apply (b : Bool) : unifBool b = (2 : ℝ≥0∞)⁻¹ := rfl

private lemma shannonEntropy_unifBool : shannonEntropy unifBool = 1 := by
  have h : shannonEntropy unifBool * Real.log 2 = Real.log 2 := by
    rw [shannonEntropy_mul_log_two, Fintype.sum_bool]
    simp only [unifBool_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have hlog : Real.log (2⁻¹ : ℝ) = -Real.log 2 := Real.log_inv 2
    rw [hlog]
    ring
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  exact mul_right_cancel₀ hlog2 (by linarith)

/-- Any channel from `unifBool` with zero Hamming distortion has mutual information $1$. -/
private lemma one_le_finiteRateDistortion_zero :
    (1 : ℝ≥0∞) ≤ finiteRateDistortion unifBool hammingBool 0 := by
  unfold finiteRateDistortion
  refine le_iInf fun W ↦ le_iInf fun hd ↦ ?_
  let q : PMF (Bool × Bool) := unifBool.bind fun x ↦ (W x).map (Prod.mk x)
  have hfst : q.map Prod.fst = unifBool := by
    ext x; simp [q, PMF.map_bind, PMF.map_comp]
  have hdiag : ∀ x y : Bool, x ≠ y → q (x, y) = 0 := by
    intro x y hxy
    have hsum_zero : ∑ p : Bool × Bool, (q p).toReal * (hammingBool p.1 p.2 : ℝ) = 0 :=
      le_antisymm hd (Finset.sum_nonneg fun p _ ↦
        mul_nonneg ENNReal.toReal_nonneg (NNReal.coe_nonneg _))
    have hterm : (q (x, y)).toReal * (hammingBool x y : ℝ) = 0 := by
      have hle := Finset.single_le_sum (s := Finset.univ)
        (f := fun p : Bool × Bool ↦ (q p).toReal * (hammingBool p.1 p.2 : ℝ))
        (fun p _ ↦ mul_nonneg ENNReal.toReal_nonneg (NNReal.coe_nonneg _))
        (Finset.mem_univ (x, y))
      linarith [mul_nonneg (ENNReal.toReal_nonneg (a := q (x, y)))
        (NNReal.coe_nonneg (hammingBool x y))]
    have hne : (hammingBool x y : ℝ) ≠ 0 := by
      simp [hammingBool, hxy]
    have htoReal : (q (x, y)).toReal = 0 := (mul_eq_zero.mp hterm).resolve_right hne
    exact ((ENNReal.toReal_eq_zero_iff (q (x, y))).mp htoReal).resolve_right (q.apply_ne_top _)
  have hdiag_eq : ∀ b : Bool, q (b, b) = (2 : ℝ≥0∞)⁻¹ := by
    intro b
    have h := congr_fun (congr_arg DFunLike.coe hfst) b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, unifBool_apply] at h
    cases b
    · rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at h
      simpa [hdiag false true (by decide)] using h
    · rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at h
      simpa [hdiag true false (by decide)] using h
  have hsnd : q.map Prod.snd = unifBool := by
    ext b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, unifBool_apply]
    cases b
    · rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simpa [hdiag true false (by decide)] using hdiag_eq false
    · rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simpa [hdiag false true (by decide)] using hdiag_eq true
  have hHq : shannonEntropy q = 1 := by
    have h : shannonEntropy q * Real.log 2 = Real.log 2 := by
      rw [shannonEntropy_mul_log_two, Fintype.sum_prod_type, Fintype.sum_bool,
        Fintype.sum_bool, Fintype.sum_bool]
      simp only [hdiag_eq, hdiag true false (by decide), hdiag false true (by decide),
        ENNReal.toReal_zero, zero_mul, add_zero, zero_add, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat]
      have hlog : Real.log (2⁻¹ : ℝ) = -Real.log 2 := Real.log_inv 2
      rw [hlog]
      ring
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    exact mul_right_cancel₀ hlog2 (by linarith)
  have hI : finiteMutualInformation q = 1 := by
    rw [finiteMutualInformation_eq, hfst, hsnd, shannonEntropy_unifBool, hHq]
    ring
  change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (finiteMutualInformation q)
  rw [hI]
  exact le_of_eq (by simp)

/-- Positive nonzero test: for a uniform binary source with Hamming distortion,
$R(0) = 1$ (attained by the identity $1$-block code with $M = 2$), and $R$ is
antitone and convex. -/
example :
    finiteRateDistortion unifBool hammingBool 0 = 1 ∧
    finiteRateDistortion unifBool hammingBool (1 / 2) ≤
      finiteRateDistortion unifBool hammingBool 0 ∧
    finiteRateDistortion unifBool hammingBool (1 / 2) ≤
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * finiteRateDistortion unifBool hammingBool 0 +
        ((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) * finiteRateDistortion unifBool hammingBool 1 := by
  obtain ⟨hanti, hconv, hblk⟩ := finiteLossySourceConverse unifBool hammingBool
  have hle1 : finiteRateDistortion unifBool hammingBool 0 ≤ 1 := by
    let enc : (Fin 1 → Bool) → PMF (Fin 2) := fun x ↦
      PMF.pure (if x 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩)
    let dec : Fin 2 → PMF (Fin 1 → Bool) := fun m ↦
      PMF.pure (fun _ ↦ m.val == 1)
    have hdist :
        (∑ x : Fin 1 → Bool, (∏ i, (unifBool (x i)).toReal) *
          ∑ m : Fin 2, ((enc x) m).toReal *
            ∑ y : Fin 1 → Bool, ((dec m) y).toReal *
              ((∑ i, (hammingBool (x i) (y i) : ℝ)) / (1 : ℕ))) ≤ 0 := by
      refine le_of_eq ?_
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hinner : ∑ m : Fin 2, ((enc x) m).toReal *
          ∑ y : Fin 1 → Bool, ((dec m) y).toReal *
            ((∑ i, (hammingBool (x i) (y i) : ℝ)) / (1 : ℕ)) = 0 := by
        simp only [enc, dec, PMF.pure_apply, Nat.cast_one, div_one, Fin.sum_univ_one]
        rw [Fin.sum_univ_two]
        cases hx : x 0 <;> simp [hammingBool]
        · exact Finset.sum_eq_zero fun y _ ↦ by
            by_cases hy : y = fun _ ↦ false <;> simp [hy]
        · exact Finset.sum_eq_zero fun y _ ↦ by
            by_cases hy : y = fun _ ↦ true <;> simp [hy]
      rw [hinner, mul_zero]
    have hbound := hblk 1 2 (by omega) (by omega) enc dec 0 hdist
    have hlog : Real.logb 2 (2 : ℕ) / (1 : ℕ) = 1 := by simp
    rw [hlog, ENNReal.ofReal_one] at hbound
    exact hbound
  refine ⟨le_antisymm hle1 one_le_finiteRateDistortion_zero,
    hanti (by norm_num), ?_⟩
  have hcv := hconv 0 1 (1 / 2 : ℝ≥0) (by norm_num)
  have harg : ((1 / 2 : ℝ≥0) : ℝ) * 0 + (1 - ((1 / 2 : ℝ≥0) : ℝ)) * 1 = 1 / 2 := by
    norm_num
  rw [harg] at hcv
  exact hcv

/-- Genuine negative boundary test: without the distortion-budget hypothesis, the
converse bound fails for $n = 1, M = 1, D = 0$ on a uniform binary source, since
$\log_2(1) / 1 = 0 < 1 = R(0)$. -/
example :
    ¬ (finiteRateDistortion unifBool hammingBool 0 ≤
      ENNReal.ofReal (Real.logb 2 (1 : ℕ) / (1 : ℕ))) := by
  have hzero : ENNReal.ofReal (Real.logb 2 (1 : ℕ) / (1 : ℕ)) = 0 := by
    simp
  rw [hzero]
  intro hle
  have h10 : (1 : ℝ≥0∞) ≤ 0 := le_trans one_le_finiteRateDistortion_zero hle
  norm_num at h10

end InformationTheory.FiniteLossySourceConverseTest
