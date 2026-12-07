/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.RealJordanFormComplete
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace MathlibExtTest.LinearAlgebra.RealJordanFormComplete

open WantedExt.LinearAlgebra.RealJordanFormWanted
open scoped Matrix

private theorem powerNullity_zero_zero :
    powerNullity (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 = 0 := by
  unfold powerNullity
  rw [pow_zero, map_one]
  have h : LinearMap.ker (1 : Module.End ℝ (Fin 2 → ℝ)) = ⊥ := LinearMap.ker_id
  rw [h, finrank_bot]

private theorem powerNullity_zero_pos {k : ℕ} (hk : k ≠ 0) :
    powerNullity (0 : Matrix (Fin 2) (Fin 2) ℝ) k = 2 := by
  unfold powerNullity
  rw [zero_pow hk, map_zero, LinearMap.ker_zero, finrank_top, Module.finrank_pi_fintype]
  simp

/-- Positive test for `real_jordan_form` on the 90-degree rotation `R = !![0, -1; 1, 0]`:
it has a real Jordan form with a single conjugate-pair block `.pair 0 1 1` and zero real blocks. -/
example :
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    (∃ (r : ℕ) (blocks : Fin r → Block), IsRealForm R blocks) ∧
    ∀ {r : ℕ} (blocks : Fin r → Block), IsRealForm R blocks →
      multiplicity blocks (.pair 0 1 1) = 1 ∧ multiplicity blocks (.real 0 1) = 0 := by
  intro R
  obtain ⟨hex, huniq⟩ := real_jordan_form R
  refine ⟨hex, fun blocks hrf => ?_⟩
  obtain ⟨hreal, hpair, _⟩ := huniq blocks hrf
  -- For `a = 0, b = 1`: `R^2 + 1 = 0`, so `d 0 = 0`, `d 1 = 2`, `d 2 = 2`, giving `2 * mult = 2`.
  have hR2 : (R - (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 +
      (1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R, pow_two]
  have hp := hpair 0 1 1 (by norm_num) (by norm_num)
  dsimp only at hp
  rw [hR2] at hp
  have hd0 : powerNullity (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 = 0 := powerNullity_zero_zero
  have hd1 : powerNullity (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 2 := powerNullity_zero_pos one_ne_zero
  have hd2 : powerNullity (0 : Matrix (Fin 2) (Fin 2) ℝ) 2 = 2 := powerNullity_zero_pos two_ne_zero
  rw [hd0, hd1, hd2] at hp
  -- For `a = 0`: `R` is invertible, so `powerNullity R k = 0` for all `k`.
  have hRinv : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have : R.det = 1 := by simp [R, Matrix.det_fin_two]
    rw [this]; exact isUnit_one
  have hnullR : ∀ k, powerNullity R k = 0 := fun k => by
    obtain ⟨U, hU⟩ := hRinv.pow k
    unfold powerNullity
    rw [← hU]
    have hker : LinearMap.ker (Matrix.toLinAlgEquiv' U.val) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hv' : U.val *ᵥ v = 0 := hv
      have h1 : U.inv *ᵥ (U.val *ᵥ v) = 0 := by simpa using congrArg (U.inv *ᵥ ·) hv'
      simpa [Matrix.mulVec_mulVec] using h1
    rw [hker, finrank_bot]
  have hr := hreal 0 1 (by norm_num)
  dsimp only at hr
  simp only [zero_smul, sub_zero, hnullR] at hr
  omega

/-- Positive test for `real_similarity_of_complex_similarity`: `A = !![0, -1; 1, 0]` and
`B = !![0, 1; -1, 0]` are similar over `ℂ` (via `P = !![I, 0; 0, -I]`), hence similar over `ℝ`. -/
example :
    ∃ P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ,
      (!![(0 : ℝ), -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * P.val =
        P.val * !![(0 : ℝ), 1; -1, 0] := by
  apply real_similarity_of_complex_similarity
  let P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    { val := !![Complex.I, 0; 0, -Complex.I]
      inv := !![-Complex.I, 0; 0, Complex.I]
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] }
  refine ⟨P, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]

/-- Negative boundary test for `real_jordan_form`: for `R = !![0, -1; 1, 0]` at `k = 0` (violating
`0 < k` while `IsRealForm R blocks` holds), the real-block nullity recurrence
`2 * d 0 = d (0 - 1) + d 1 + multiplicity blocks (.pair 0 1 0)` fails (`0 ≠ 2`), and similarly
`real_similarity_of_complex_similarity` fails without complex similarity (`0` and `1` in `M₂(ℝ)`
are not similar over `ℝ`). -/
example :
    (∀ P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ,
      (0 : Matrix (Fin 2) (Fin 2) ℝ) * P.val ≠ P.val * (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let d := powerNullity ((R - (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 +
      (1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    2 * d 0 ≠ d (0 - 1) + d (0 + 1) := by
  refine ⟨?_, ?_⟩
  · intro P hP
    rw [zero_mul, mul_one] at hP
    have h0 : P.val = 0 := hP.symm
    have h1 := P.val_inv
    rw [h0, zero_mul] at h1
    have h01 := congrFun (congrFun h1 0) 0
    simp at h01
  · intro R d
    have hR2 : (R - (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 +
        (1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [R, pow_two]
    have hd0 : d 0 = 0 := by dsimp only [d]; rw [hR2]; exact powerNullity_zero_zero
    have hd1 : d 1 = 2 := by dsimp only [d]; rw [hR2]; exact powerNullity_zero_pos one_ne_zero
    rw [Nat.zero_sub, hd0, hd1]
    norm_num

end MathlibExtTest.LinearAlgebra.RealJordanFormComplete
