/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal.GaussianSuperposition

/-!
# Radial functions and Gaussians

Derivatives of a radial function `g(|x|²)` are controlled by the derivatives of its profile `g` on
the half-line. The Gaussians `exp(π i z |x|²)`, `z` in the upper half-plane, are Schwartz functions,
and the seminorms of a linear combination of them are controlled by the derivatives of the profile.
-/

open UpperHalfPlane
open MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal
open scoped Real SchwartzMap ContDiff Nat

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

public section

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

-- If `g` is of class `C ^ b` on the closed half-line, the derivative of order `b` of `g(|x|²)` is
-- bounded, up to a power of `1 + |x|`, by the derivatives of `g` of order at most `b` at `|x|²`.
lemma exists_comp_normSq_bound (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ g : ℝ → ℂ, ContDiffOn ℝ b g (Set.Ici 0) → ∀ (x : V) (B : ℝ),
      (∀ i ≤ b, ‖iteratedDerivWithin i g (Set.Ici 0) (‖x‖ ^ 2)‖ ≤ B) →
      ‖iteratedFDeriv ℝ b (fun x : V ↦ g (‖x‖ ^ 2)) x‖ ≤ C * (1 + ‖x‖) ^ d * B := by
  obtain ⟨d, C, hC, h⟩ :=
    (Function.hasTemperateGrowth_norm_sq V).norm_iteratedFDeriv_le_uniform b
  refine ⟨b ! * (1 + C) ^ b, by positivity, d * b, fun g hg x B hB ↦ ?_⟩
  have key := norm_iteratedFDeriv_comp_le' (𝕜 := ℝ) (g := g) (f := fun x : V ↦ ‖x‖ ^ 2) (n := b)
    (N := b) (t := Set.Ici 0) (by rintro _ ⟨y, rfl⟩; exact sq_nonneg ‖y‖) (uniqueDiffOn_Ici 0) hg
    (contDiff_norm_sq ℝ) le_rfl x (C := B) (D := (1 + C) * (1 + ‖x‖) ^ d) (fun i hi ↦ ?_)
    fun i hi hin ↦ ?_
  · refine key.trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul]; ring
  · rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]; exact hB i hi
  · have h1 : 1 ≤ (1 + ‖x‖) ^ d := one_le_pow₀ (by linarith [norm_nonneg x])
    calc _ ≤ C * (1 + ‖x‖) ^ d := h i hin x
      _ ≤ (1 + C) * (1 + ‖x‖) ^ d := by gcongr; linarith
      _ ≤ _ := le_self_pow₀ (by nlinarith) (by omega)

-- For `c > 0`, the function `(1 + r)ⁿ exp(-c r²)` is bounded for `r ≥ 0`.
lemma exists_one_add_pow_mul_exp_le (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ n * Real.exp (-(c * r ^ 2)) ≤ K := by
  refine ⟨n ! * Real.exp (1 + 1 / (4 * c)), by positivity, fun r hr ↦ ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (1 + r) (by linarith) n
  rw [div_le_iff₀ (by positivity)] at h1
  calc _ ≤ (Real.exp (1 + r) * n !) * Real.exp (-(c * r ^ 2)) := by gcongr
    _ = n ! * Real.exp (1 + r - c * r ^ 2) := by rw [sub_eq_add_neg, Real.exp_add (1 + r)]; ring
    _ ≤ _ := by
        gcongr
        have : r - c * r ^ 2 ≤ 1 / (4 * c) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (2 * c * r - 1)]
        linarith

end

/-! ### Profiles of Gaussian sums -/

@[expose] public section

-- The derivative of order `i` of the profile of a linear combination of Gaussians.
noncomputable def prof (c : ℍ →₀ ℂ) (i : ℕ) (t : ℝ) : ℂ :=
  c.sum fun z a ↦ a * ((π * Complex.I * z) ^ i * Complex.exp (π * Complex.I * z * t))

end

public section

private lemma hasDerivAt_cexp (a : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (a * t)) (a * Complex.exp (a * t)) t := by
  have h := ((hasDerivAt_id (t : ℂ)).const_mul a).cexp.comp_ofReal
  simpa [mul_comm] using h

-- The derivative of `prof c i` is `prof c (i + 1)`.
lemma hasDerivAt_prof (c : ℍ →₀ ℂ) (i : ℕ) (t : ℝ) :
    HasDerivAt (prof c i) (prof c (i + 1) t) t := by
  unfold prof
  simp only [Finsupp.sum]
  refine HasDerivAt.fun_sum fun z _ ↦ ?_
  refine (((hasDerivAt_cexp (π * Complex.I * z) t).const_mul _).const_mul _).congr_deriv ?_
  ring

private lemma iteratedDeriv_prof (c : ℍ →₀ ℂ) (i : ℕ) : iteratedDeriv i (prof c 0) = prof c i := by
  induction i with
  | zero => rw [iteratedDeriv_zero]
  | succ i ih => rw [iteratedDeriv_succ, ih]; funext t; exact (hasDerivAt_prof c i t).deriv

-- The profile of a linear combination of Gaussians is smooth.
lemma contDiff_prof (c : ℍ →₀ ℂ) : ContDiff ℝ ∞ (prof c 0) :=
  contDiff_of_differentiable_iteratedDeriv fun i _ ↦ by
    rw [iteratedDeriv_prof]; exact fun t ↦ (hasDerivAt_prof c i t).differentiableAt

private lemma iteratedDerivWithin_prof (c : ℍ →₀ ℂ) (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    iteratedDerivWithin i (prof c 0) (Set.Ici 0) t = prof c i t := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
    ((contDiff_prof c).contDiffAt.of_le (mod_cast le_top)) ht, iteratedDeriv_prof]

-- The derivatives of the profile of one Gaussian.
lemma prof_single (z : ℍ) (a : ℂ) (i : ℕ) (t : ℝ) :
    prof (Finsupp.single z a) i t =
      a * ((π * Complex.I * z) ^ i * Complex.exp (π * Complex.I * z * t)) := by
  rw [prof, Finsupp.sum_single_index (by rw [zero_mul])]

private lemma prof_sub (c c' : ℍ →₀ ℂ) (i : ℕ) (t : ℝ) :
    prof (c - c') i t = prof c i t - prof c' i t :=
  Finsupp.sum_sub_index fun _ _ _ ↦ sub_mul _ _ _

end

/-! ### Gaussian sums as Schwartz functions -/

public section

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

-- A linear combination of Gaussians as a Schwartz function.
noncomputable def gsum (c : ℍ →₀ ℂ) : 𝓢(V, ℂ) where
  toFun x := prof c 0 (‖x‖ ^ 2)
  smooth' := (contDiff_prof c).comp (contDiff_norm_sq ℝ)
  decay' a b := by
    obtain ⟨C, hC, d, h⟩ := exists_comp_normSq_bound V b
    -- it suffices to bound each Gaussian
    have h1 : ∀ z : ℍ, ∃ K : ℝ, ∀ i ≤ b, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ (a + d) *
        ‖(π * Complex.I * z) ^ i * Complex.exp (π * Complex.I * z * (r ^ 2 : ℝ))‖ ≤ K := by
      intro z
      obtain ⟨K, hK, h2⟩ := exists_one_add_pow_mul_exp_le (a + d) (mul_pos Real.pi_pos z.im_pos)
      refine ⟨(1 + ‖(π * Complex.I * z : ℂ)‖) ^ b * K, fun i hi r hr ↦ ?_⟩
      rw [norm_mul, mul_right_comm _ (z : ℂ), norm_cexp_pi_I, norm_pow, coe_im, mul_right_comm π]
      have h3 : ‖(π * Complex.I * z : ℂ)‖ ^ i ≤ (1 + ‖(π * Complex.I * z : ℂ)‖) ^ b :=
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith) i).trans
          (pow_le_pow_right₀ (by linarith [norm_nonneg (π * Complex.I * z : ℂ)]) hi)
      calc _ = ‖(π * Complex.I * z : ℂ)‖ ^ i *
            ((1 + r) ^ (a + d) * Real.exp (-(π * z.im * r ^ 2))) := by ring
        _ ≤ _ := mul_le_mul h3 (h2 r hr) (by positivity) (by positivity)
    choose K hK using h1
    refine ⟨C * ∑ z ∈ c.support, ‖c z‖ * K z, fun x ↦ ?_⟩
    have hx : 0 < (1 + ‖x‖) ^ (a + d) := by have := norm_nonneg x; positivity
    have h2 : ∀ i ≤ b, ‖iteratedDerivWithin i (prof c 0) (Set.Ici 0) (‖x‖ ^ 2)‖ ≤
        (∑ z ∈ c.support, ‖c z‖ * K z) / (1 + ‖x‖) ^ (a + d) := by
      intro i hi
      rw [iteratedDerivWithin_prof c i (sq_nonneg _), le_div_iff₀ hx, mul_comm, prof, Finsupp.sum,
        ← Real.norm_of_nonneg hx.le, ← Complex.norm_real, ← norm_mul, Finset.mul_sum]
      refine norm_sum_le_of_le _ fun z _ ↦ ?_
      have h3 := hK z i hi ‖x‖ (norm_nonneg x)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
      calc _ = ‖c z‖ * ((1 + ‖x‖) ^ (a + d) *
            ‖(π * Complex.I * z) ^ i * Complex.exp (π * Complex.I * z * (‖x‖ ^ 2 : ℝ))‖) := by ring
        _ ≤ _ := by gcongr
    have h3 := h (prof c 0) ((contDiff_prof c).of_le (mod_cast le_top)).contDiffOn x _ h2
    calc _ ≤ (1 + ‖x‖) ^ a * (C * (1 + ‖x‖) ^ d *
          ((∑ z ∈ c.support, ‖c z‖ * K z) / (1 + ‖x‖) ^ (a + d))) := by
          gcongr
          linarith
      _ = _ := by rw [pow_add]; field_simp

-- The value at `x` is the value of the profile at `|x|²`.
lemma gsum_apply (c : ℍ →₀ ℂ) (x : V) : gsum V c x = prof c 0 (‖x‖ ^ 2) := by rfl

-- The Gaussian sum of a difference of coefficients is the difference of the Gaussian sums.
lemma gsum_sub (c c' : ℍ →₀ ℂ) : gsum V (c - c') = gsum V c - gsum V c' := by
  ext x
  rw [sub_apply, gsum_apply, gsum_apply, gsum_apply, prof_sub]

-- A linear combination of Gaussians as a finite sum of multiples of single Gaussians.
lemma gsum_eq_sum (c : ℍ →₀ ℂ) :
    gsum V c = ∑ z ∈ c.support, c z • gsum V (Finsupp.single z 1) := by
  ext x
  rw [sum_apply, gsum_apply, prof, Finsupp.sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [smul_apply, gsum_apply, prof_single, one_mul, smul_eq_mul]

-- The Schwartz seminorms of a Gaussian sum are bounded by weighted sup norms, on the closed
-- half-line, of finitely many derivatives of its profile.
lemma exists_seminorm_gsum_le (a b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ (c : ℍ →₀ ℂ) (B : ℝ),
      (∀ i ≤ b, ∀ t : ℝ, 0 ≤ t → (1 + t) ^ m * ‖prof c i t‖ ≤ B) →
      SchwartzMap.seminorm ℝ a b (gsum V c) ≤ C * B := by
  obtain ⟨C, hC, d, h⟩ := exists_comp_normSq_bound V b
  refine ⟨C * 2 ^ (a + d), by positivity, a + d, fun c B hB ↦ ?_⟩
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0 (Nat.zero_le _) 0 le_rfl)
  refine SchwartzMap.seminorm_le_bound ℝ a b _ (by positivity) fun x ↦ ?_
  have hx := norm_nonneg x
  have h1 : 0 < (1 + ‖x‖ ^ 2) ^ (a + d) := by positivity
  have h2 := h (prof c 0) ((contDiff_prof c).of_le (mod_cast le_top)).contDiffOn x
    (B / (1 + ‖x‖ ^ 2) ^ (a + d)) fun i hi ↦ by
      rw [iteratedDerivWithin_prof c i (sq_nonneg _), le_div_iff₀ h1, mul_comm]
      exact hB i hi _ (sq_nonneg _)
  have h3 : (1 + ‖x‖) ^ (a + d) ≤ 2 ^ (a + d) * (1 + ‖x‖ ^ 2) ^ (a + d) := by
    rw [← mul_pow]
    gcongr
    nlinarith [sq_nonneg (‖x‖ - 1)]
  calc _ ≤ (1 + ‖x‖) ^ a * (C * (1 + ‖x‖) ^ d * (B / (1 + ‖x‖ ^ 2) ^ (a + d))) := by
        gcongr
        · linarith
        · exact h2
    _ = C * (B / (1 + ‖x‖ ^ 2) ^ (a + d)) * (1 + ‖x‖) ^ (a + d) := by rw [pow_add]; ring
    _ ≤ C * (B / (1 + ‖x‖ ^ 2) ^ (a + d)) * (2 ^ (a + d) * (1 + ‖x‖ ^ 2) ^ (a + d)) := by gcongr
    _ = _ := by field_simp

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
