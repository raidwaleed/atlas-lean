/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.NumberTheory.Modular

/-!
# Growth on the upper half-plane

The size `2 cosh d(z, i) = (1 + |z|²) / Im z` of a point of the upper half-plane, and families of
functions bounded, uniformly in the family, by a constant times a power of the size (`UMod`). In the
comments of these files such a family, or a single function of this kind, is called moderate or of
moderate growth, and a bound by a power of the size always allows a constant factor.
-/

open UpperHalfPlane ModularGroup

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

@[expose] public section

-- The size `2 cosh d(z, i)` of a point `z` of the upper half-plane.
noncomputable def size (z : ℍ) : ℝ := 2 * Real.cosh (dist z UpperHalfPlane.I)

-- A family of functions on the upper half-plane is moderate if one constant times one power of the
-- size bounds all of them.
def UMod {ι : Type*} (f : ι → ℍ → ℂ) : Prop :=
  ∃ C : ℝ, ∃ m : ℕ, ∀ i z, ‖f i z‖ ≤ C * size z ^ m

end

public section

-- The size of `z` is `(1 + |z|²) / Im z`.
lemma size_eq (z : ℍ) : size z = (1 + Complex.normSq z) / z.im := by
  have hz : z.im ≠ 0 := z.im_ne_zero
  rw [size, cosh_dist', Complex.normSq_apply]
  simp only [I_re, I_im, sub_zero, coe_re, coe_im]
  field_simp
  ring

-- The size is at least `2`.
lemma two_le_size (z : ℍ) : 2 ≤ size z := by
  have := Real.one_le_cosh (dist z UpperHalfPlane.I)
  rw [size]; linarith

-- The size is positive.
lemma size_pos (z : ℍ) : 0 < size z := two_pos.trans_le (two_le_size z)

-- The size is at least `1`.
lemma one_le_size (z : ℍ) : 1 ≤ size z := one_le_two.trans (two_le_size z)

-- The size is nonnegative.
lemma size_nonneg (z : ℍ) : 0 ≤ size z := (size_pos z).le

-- The powers of the size are at least `1`.
lemma one_le_size_pow (z : ℍ) (m : ℕ) : 1 ≤ size z ^ m := one_le_pow₀ (one_le_size z)

-- The powers of the size increase with the exponent.
lemma size_pow_le_size_pow (z : ℍ) {m n : ℕ} (h : m ≤ n) : size z ^ m ≤ size z ^ n :=
  pow_le_pow_right₀ (one_le_size z) h

-- The size is at least `1 / Im z`.
lemma inv_im_le_size (z : ℍ) : z.im⁻¹ ≤ size z := by
  rw [size_eq, inv_eq_one_div]
  gcongr
  linarith [Complex.normSq_nonneg (z : ℂ)]

-- The square of `|z|` in terms of the real and the imaginary part.
lemma normSq_eq (z : ℍ) : Complex.normSq (z : ℂ) = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.normSq_apply]; simp [sq]

-- The size is at least the imaginary part.
lemma im_le_size (z : ℍ) : z.im ≤ size z := by
  rw [size_eq, le_div_iff₀ z.im_pos, normSq_eq]
  nlinarith [sq_nonneg z.re]

-- The size is at least `|z|`.
lemma norm_le_size (z : ℍ) : ‖(z : ℂ)‖ ≤ size z := by
  rw [size_eq, le_div_iff₀ z.im_pos, Complex.normSq_eq_norm_sq]
  have h : z.im ≤ ‖(z : ℂ)‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
  nlinarith [norm_nonneg (z : ℂ), sq_nonneg (‖(z : ℂ)‖ - 1)]

-- The size is at least `|Re z|`.
lemma abs_re_le_size (z : ℍ) : |z.re| ≤ size z :=
  (Complex.abs_re_le_norm _).trans (norm_le_size z)

private lemma two_cosh_add_le (a b : ℝ) :
    2 * Real.cosh (a + b) ≤ 2 * Real.cosh a * (2 * Real.cosh b) := by
  have h1 := Real.cosh_add a b
  have h2 := Real.cosh_sub a b
  have h3 := Real.cosh_pos (a - b)
  nlinarith

-- The size of `z` is at most the product of `2 cosh d(z, w)` and the size of `w`.
lemma size_le_mul_size (z w : ℍ) : size z ≤ 2 * Real.cosh (dist z w) * size w := by
  refine le_trans ?_ (two_cosh_add_le (dist z w) (dist w UpperHalfPlane.I))
  rw [size]
  have h := dist_triangle z w UpperHalfPlane.I
  have : Real.cosh (dist z UpperHalfPlane.I) ≤ Real.cosh (dist z w + dist w UpperHalfPlane.I) :=
    Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity)]
      exact h)
  linarith

-- The size is invariant under the inversion `z ↦ -1/z`.
lemma size_S_smul (z : ℍ) : size (S • z) = size z := by
  rw [size, size]
  congr 2
  have h : (S • UpperHalfPlane.I : ℍ) = UpperHalfPlane.I := by
    ext
    rw [modular_S_smul]
    simp [Complex.inv_I]
  calc dist (S • z) UpperHalfPlane.I = dist (S • z) (S • UpperHalfPlane.I) := by rw [h]
    _ = dist z UpperHalfPlane.I := by
      have := dist_smul (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) S) z UpperHalfPlane.I
      exact this

-- The square of `|z + n|` in terms of the real and the imaginary part.
lemma normSq_T_zpow_smul (z : ℍ) (n : ℤ) :
    Complex.normSq ((T ^ n • z : ℍ) : ℂ) = (z.re + n) ^ 2 + z.im ^ 2 := by
  rw [normSq_eq, re_T_zpow_smul, im_T_zpow_smul]

-- The size of `z + n` is at most `2 (1 + n²)` times the size of `z`.
lemma size_T_zpow_smul_le (z : ℍ) (n : ℤ) :
    size (T ^ n • z) ≤ size z * (2 * (1 + (n : ℝ) ^ 2)) := by
  rw [size_eq, size_eq, normSq_T_zpow_smul, im_T_zpow_smul, normSq_eq, div_mul_eq_mul_div]
  gcongr ?_ / _
  nlinarith [sq_nonneg (z.re - n), sq_nonneg (z.re * n), sq_nonneg (z.im * n), sq_nonneg z.im]

-- The size of `z + 1` is at most `4` times the size of `z`.
lemma size_T_smul_le (z : ℍ) : size (T • z) ≤ size z * 4 := by
  have := size_T_zpow_smul_le z 1
  norm_num at this ⊢
  exact this

-- In the strip `|Re z| ≤ 1 / 2`, the size is at most `(5 / 4) (1 / Im z) + Im z`.
lemma size_le_of_re {z : ℍ} (h : |z.re| ≤ 1 / 2) : size z ≤ 5 / 4 * z.im⁻¹ + z.im := by
  have h1 : z.re ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp h
    nlinarith
  rw [size_eq, normSq_eq, div_le_iff₀ z.im_pos, add_mul, mul_assoc, inv_mul_cancel₀ z.im_ne_zero]
  nlinarith

namespace UMod

variable {ι κ : Type*} {f g : ι → ℍ → ℂ}

-- The constant in the definition of a moderate family can be chosen nonnegative.
lemma exists_nonneg (hf : UMod f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ i z, ‖f i z‖ ≤ C * size z ^ m := by
  obtain ⟨C, m, h⟩ := hf
  refine ⟨|C|, abs_nonneg C, m, fun i z ↦ (h i z).trans ?_⟩
  gcongr
  · exact pow_nonneg (size_nonneg z) m
  · exact le_abs_self C

-- The exponent in the definition of a moderate family can be any large enough number.
lemma exists_exponent (hf : UMod f) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ i z, ‖f i z‖ ≤ C * size z ^ m := by
  obtain ⟨C, hC, m₀, h⟩ := hf.exists_nonneg
  refine ⟨m₀, fun m hm ↦ ⟨C, hC, fun i z ↦ (h i z).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (size_pow_le_size_pow z hm) hC

private lemma mono (hg : UMod g) (h : ∀ i z, ‖f i z‖ ≤ ‖g i z‖) : UMod f := by
  obtain ⟨C, m, hC⟩ := hg
  exact ⟨C, m, fun i z ↦ (h i z).trans (hC i z)⟩

-- A moderate family stays moderate after a change of the index.
lemma reindex (hf : UMod f) (e : κ → ι) : UMod fun j ↦ f (e j) := by
  obtain ⟨C, m, h⟩ := hf
  exact ⟨C, m, fun j z ↦ h (e j) z⟩

-- A constant function is moderate.
lemma const (c : ℂ) : UMod fun (_ : ι) (_ : ℍ) ↦ c := ⟨‖c‖, 0, fun _ _ ↦ by simp⟩

-- A family of constant functions with bounded values is moderate.
lemma const_bdd {c : ι → ℂ} {B : ℝ} (hc : ∀ i, ‖c i‖ ≤ B) : UMod fun (i : ι) (_ : ℍ) ↦ c i :=
  ⟨B, 0, fun i _ ↦ by simpa using hc i⟩

-- The function `z` is moderate.
lemma id : UMod fun (_ : ι) (z : ℍ) ↦ (z : ℂ) := ⟨1, 1, fun _ z ↦ by simpa using norm_le_size z⟩

-- The sum of two moderate families is moderate.
lemma add (hf : UMod f) (hg : UMod g) : UMod fun i z ↦ f i z + g i z := by
  obtain ⟨C, hC, m, h⟩ := hf.exists_nonneg
  obtain ⟨D, hD, n, h'⟩ := hg.exists_nonneg
  refine ⟨C + D, m + n, fun i z ↦ (norm_add_le _ _).trans ?_⟩
  have h1 : size z ^ m ≤ size z ^ (m + n) := size_pow_le_size_pow z (Nat.le_add_right m n)
  have h2 : size z ^ n ≤ size z ^ (m + n) := size_pow_le_size_pow z (Nat.le_add_left n m)
  calc ‖f i z‖ + ‖g i z‖ ≤ C * size z ^ m + D * size z ^ n := add_le_add (h i z) (h' i z)
    _ ≤ C * size z ^ (m + n) + D * size z ^ (m + n) := by gcongr
    _ = _ := by ring

-- The product of two moderate families is moderate.
lemma mul (hf : UMod f) (hg : UMod g) : UMod fun i z ↦ f i z * g i z := by
  obtain ⟨C, hC, m, h⟩ := hf.exists_nonneg
  obtain ⟨D, hD, n, h'⟩ := hg.exists_nonneg
  refine ⟨C * D, m + n, fun i z ↦ ?_⟩
  rw [norm_mul, pow_add]
  calc ‖f i z‖ * ‖g i z‖ ≤ (C * size z ^ m) * (D * size z ^ n) :=
        mul_le_mul (h i z) (h' i z) (norm_nonneg _)
          (mul_nonneg hC (pow_nonneg (size_nonneg z) m))
    _ = _ := by ring

private lemma neg (hf : UMod f) : UMod fun i z ↦ -f i z := hf.mono fun i z ↦ by simp

-- The difference of two moderate families is moderate.
lemma sub (hf : UMod f) (hg : UMod g) : UMod fun i z ↦ f i z - g i z := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

-- A constant multiple of a moderate family is moderate.
lemma const_mul (hf : UMod f) (c : ℂ) : UMod fun i z ↦ c * f i z := (const c).mul hf

-- The powers of a moderate family are moderate.
lemma pow (hf : UMod f) (n : ℕ) : UMod fun i z ↦ f i z ^ n := by
  induction n with
  | zero => simpa using const (ι := ι) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

-- A finite sum of moderate families is moderate.
lemma sum {α : Type*} (s : Finset α) {F : α → ι → ℍ → ℂ} (h : ∀ a ∈ s, UMod (F a)) :
    UMod fun i z ↦ ∑ a ∈ s, F a i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (ι := ι) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

-- The function `z⁻ⁿ` is moderate.
lemma inv_coe_pow (n : ℕ) : UMod fun (_ : ι) (z : ℍ) ↦ ((z : ℂ) ^ n)⁻¹ := by
  refine ⟨1, n, fun _ z ↦ ?_⟩
  have h : ‖(z : ℂ)‖⁻¹ ≤ size z := by
    rw [← size_S_smul z]
    refine le_trans (le_of_eq ?_) (norm_le_size _)
    rw [modular_S_smul]
    simp
  rw [norm_inv, norm_pow, ← inv_pow, one_mul]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) h n

-- The composition of a moderate family with the inversion `z ↦ -1/z` is moderate.
lemma comp_S (hf : UMod f) : UMod fun i z ↦ f i (S • z) := by
  obtain ⟨C, m, h⟩ := hf
  exact ⟨C, m, fun i z ↦ by simpa only [size_S_smul] using h i (S • z)⟩

-- The composition of a moderate family with the translation `z ↦ z + n` is moderate.
lemma comp_T_zpow (hf : UMod f) (n : ℤ) : UMod fun i z ↦ f i (T ^ n • z) := by
  obtain ⟨C, hC, m, h⟩ := hf.exists_nonneg
  refine ⟨C * (2 * (1 + (n : ℝ) ^ 2)) ^ m, m, fun i z ↦ (h i _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact size_nonneg _
  · rw [mul_comm]; exact size_T_zpow_smul_le z n

-- The composition of a moderate family with the translation `z ↦ z + 1` is moderate.
lemma comp_T (hf : UMod f) : UMod fun i z ↦ f i (T • z) := by
  simpa using hf.comp_T_zpow 1

end UMod

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
