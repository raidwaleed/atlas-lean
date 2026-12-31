/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CKMRVInterpolation.Internal.Periodic
import MathlibExt.Analysis.CKMRVInterpolation.Internal.GrowthRecursion
import MathlibExt.NumberTheory.ModularForms.CuspTiles

/-!
# Solutions of the functional equations near the cusp

A function with `F(z + 2) - 2 F(z + 1) + F(z) = 0` is `ct F + z gr F` with the two functions `ct F`
and `gr F` of period one, its periodic parts. Let `Y` be holomorphic and moderate, and let
`F = Y / Δ ^ N` solve the functional equations with a moderate right-hand side. If the Fourier
coefficients of both periodic parts of `Y` vanish below `N + n₀`, then for `Im z ≥ 1 / 2` the
solution `F` is bounded by a power of the size times `|q| ^ n₀`, which for bounded `Re z` is decay
at the cusp if `n₀ > 0`, its third function grows at most exponentially, and the differences of the
third function are bounded by a power of the size.
-/

open UpperHalfPlane ModularGroup Filter Topology
open scoped Real

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

@[expose] public section

-- The difference `F(z + 1) - F(z)`. It has period one if the second difference of `F` vanishes
-- (`gr_T_smul`).
noncomputable def gr (F : ℍ → ℂ) (z : ℍ) : ℂ := F (T • z) - F z

-- The function `F(z) - z gr F(z)`. It has period one if the second difference of `F` vanishes
-- (`ct_T_smul`).
noncomputable def ct (F : ℍ → ℂ) (z : ℍ) : ℂ := F z - z * gr F z

-- The pairs of a weight and a starting index in the interpolation theorem.
def IsPair (k n₀ : ℕ) : Prop := (k = 4 ∧ n₀ = 1) ∨ (k = 12 ∧ n₀ = 2)

end

public section

-- The weight `k` is even.
lemma IsPair.even {k n₀ : ℕ} (h : IsPair k n₀) : Even k := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

-- Every function `F` is `ct F + z gr F`.
lemma eq_ct_add (F : ℍ → ℂ) (z : ℍ) : F z = ct F z + z * gr F z := by rw [ct]; ring

section

variable {F G : ℍ → ℂ}

-- If the second difference of `F` vanishes, then `gr F` has period one.
lemma gr_T_smul (h : ∀ z, F (T • T • z) - 2 * F (T • z) + F z = 0) (z : ℍ) :
    gr F (T • z) = gr F z := by
  rw [gr, gr]; linear_combination h z

-- If the second difference of `F` vanishes, then `ct F` has period one.
lemma ct_T_smul (h : ∀ z, F (T • T • z) - 2 * F (T • z) + F z = 0) (z : ℍ) :
    ct F (T • z) = ct F z := by
  rw [ct, ct, gr_T_smul h, coe_T_smul, gr]; ring

-- The function `gr F` is additive in `F`.
lemma gr_add (F G : ℍ → ℂ) : gr (fun z ↦ F z + G z) = fun z ↦ gr F z + gr G z := by
  funext z; simp only [gr]; ring

-- The function `gr F` is homogeneous in `F`.
lemma gr_const_mul (c : ℂ) (F : ℍ → ℂ) : gr (fun z ↦ c * F z) = fun z ↦ c * gr F z := by
  funext z; simp only [gr]; ring

-- The function `gr F` of a difference is the difference.
lemma gr_sub (F G : ℍ → ℂ) : gr (fun z ↦ F z - G z) = fun z ↦ gr F z - gr G z := by
  funext z; simp only [gr]; ring

-- The function `ct F` is additive in `F`.
lemma ct_add (F G : ℍ → ℂ) : ct (fun z ↦ F z + G z) = fun z ↦ ct F z + ct G z := by
  funext z; simp only [ct, gr]; ring

-- The function `ct F` is homogeneous in `F`.
lemma ct_const_mul (c : ℂ) (F : ℍ → ℂ) : ct (fun z ↦ c * F z) = fun z ↦ c * ct F z := by
  funext z; simp only [ct, gr]; ring

-- The function `ct F` of a difference is the difference.
lemma ct_sub (F G : ℍ → ℂ) : ct (fun z ↦ F z - G z) = fun z ↦ ct F z - ct G z := by
  funext z; simp only [ct, gr]; ring

-- If `F` is holomorphic, then so is `gr F`.
lemma Hol.gr (hF : Hol F) : Hol (gr F) := hF.comp_T.sub hF

-- If `F` is holomorphic, then so is `ct F`.
lemma Hol.ct (hF : Hol F) : Hol (ct F) := hF.sub (Hol.id.mul hF.gr)

end

section Families

variable {ι : Type*} {F : ι → ℍ → ℂ}

-- If a family is moderate, then so is the family of the `gr F`.
lemma UMod.gr (hF : UMod F) : UMod fun i ↦ Internal.gr (F i) := hF.comp_T.sub hF

-- If a family is moderate, then so is the family of the `ct F`.
lemma UMod.ct (hF : UMod F) : UMod fun i ↦ Internal.ct (F i) := hF.sub (UMod.id.mul hF.gr)

end Families

/-! ### The inverse of the discriminant -/

-- For `Im z ≥ 1 / 2`, the inverse of the discriminant is `O(exp(2 π Im z))`.
lemma exists_inv_discriminant_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
    ‖(ModularForm.discriminant z)⁻¹‖ ≤ D * Real.exp (2 * π * z.im) := by
  obtain ⟨C, hC⟩ := ModularForm.exp_isBigO_discriminant.bound
  rw [Filter.Eventually, UpperHalfPlane.atImInfty_mem] at hC
  obtain ⟨A, hA⟩ := hC
  -- the compact part
  have hK : IsCompact (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Set.Icc (1 / 2 : ℝ) A) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn (fun w : ℂ ↦ ((ModularForm.discriminant ∘ ofComplex) w)⁻¹)
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Set.Icc (1 / 2 : ℝ) A) := by
    refine ((hol_discriminant.inv ModularForm.discriminant_ne_zero).continuousOn).mono ?_
    intro w hw
    rw [Complex.mem_reProdIm] at hw
    change 0 < w.im
    linarith [hw.2.1]
  obtain ⟨E, hE⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨|C| + |E|, by positivity, fun z hz ↦ ?_⟩
  have hexp : 1 ≤ Real.exp (2 * π * z.im) :=
    Real.one_le_exp (by have := z.im_pos; positivity)
  rcases le_or_gt A z.im with h | h
  · have h1 : ‖Real.exp (-2 * π * z.im)‖ ≤ C * ‖ModularForm.discriminant z‖ := hA z h
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have h2 : 0 < ‖ModularForm.discriminant z‖ :=
      norm_pos_iff.mpr (ModularForm.discriminant_ne_zero z)
    rw [norm_inv, inv_le_iff_one_le_mul₀ h2]
    have h3 : 1 = Real.exp (-2 * π * z.im) * Real.exp (2 * π * z.im) := by
      rw [← Real.exp_add]; simp
    calc (1 : ℝ) = Real.exp (-2 * π * z.im) * Real.exp (2 * π * z.im) := h3
      _ ≤ (|C| * ‖ModularForm.discriminant z‖) * Real.exp (2 * π * z.im) := by
          gcongr
          exact h1.trans (by gcongr; exact le_abs_self C)
      _ ≤ _ := by nlinarith [abs_nonneg E, Real.exp_pos (2 * π * z.im), mul_nonneg (mul_nonneg
          (abs_nonneg E) (Real.exp_pos (2 * π * z.im)).le) h2.le]
  · obtain ⟨n, hn⟩ := exists_T_zpow_abs_re_le z
    have h1 : ModularForm.discriminant (T ^ n • z) = ModularForm.discriminant z :=
      T_zpow_smul_of_periodic discriminant_T_smul n z
    have h2 := hE ((T ^ n • z : ℍ) : ℂ) (by
      rw [Complex.mem_reProdIm]
      obtain ⟨h3, h4⟩ := abs_le.mp hn
      refine ⟨⟨?_, h4⟩, ?_⟩
      · rw [coe_re]; linarith
      · rw [coe_im, im_T_zpow_smul]; exact ⟨hz, h.le⟩)
    rw [comp_ofComplex, h1] at h2
    calc _ ≤ E := h2
      _ ≤ (|C| + |E|) * 1 := by linarith [le_abs_self E, abs_nonneg C]
      _ ≤ _ := by gcongr

/-! ### Solutions near the cusp -/

-- Let `k` be even and `ε ^ 2 = 1`, let the `Y i` form a moderate family of holomorphic functions,
-- and let the `F i = Y i / Δ ^ N` solve the functional equations with a moderate family `g` of
-- right-hand sides. If the Fourier coefficients of both periodic parts of every `Y i` vanish below
-- `N + n₀`, then for `Im z ≥ 1 / 2`, up to one power of the size and one constant for the whole
-- family, `F i z` and `F i (z + 1)` are bounded by `|q| ^ n₀`, the third function `U` of `F i` is
-- bounded by `exp(2 π N Im z)`, and the differences `U(z + 1) - ε U(z)` and `U(z + 2) - U(z)` are
-- bounded.
theorem exists_cusp_bound {ι : Type*} {k N n₀ : ℕ} {ε : ℂ} (hk : Even k) (hε : ε ^ 2 = 1)
    {g Y : ι → ℍ → ℂ} (hh : ∀ i, Hol (Y i)) (hY : UMod Y) (hg : UMod g)
    (hs : ∀ i z, SolAt k ε (g i) (fun z ↦ Y i z / ModularForm.discriminant z ^ N) z)
    (hv : ∀ i, ∀ n < N + n₀, qc n (gr (Y i)) = 0 ∧ qc n (ct (Y i)) = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ m : ℕ, ∀ i z, 1 / 2 ≤ z.im →
      ‖Y i z / ModularForm.discriminant z ^ N‖ ≤
        A * size z ^ m * Real.exp (-2 * π * n₀ * z.im) ∧
      ‖Y i (T • z) / ModularForm.discriminant (T • z) ^ N‖ ≤
        A * size z ^ m * Real.exp (-2 * π * n₀ * z.im) ∧
      ‖third k (fun z ↦ Y i z / ModularForm.discriminant z ^ N) z‖ ≤
        A * size z ^ m * Real.exp (π * (2 * N : ℕ) * z.im) ∧
      ‖third k (fun z ↦ Y i z / ModularForm.discriminant z ^ N) (T • z) -
        ε * third k (fun z ↦ Y i z / ModularForm.discriminant z ^ N) z‖ ≤ A * size z ^ m ∧
      ‖third k (fun z ↦ Y i z / ModularForm.discriminant z ^ N) (T • T • z) -
        third k (fun z ↦ Y i z / ModularForm.discriminant z ^ N) z‖ ≤ A * size z ^ m := by
  set F : ι → ℍ → ℂ := fun i z ↦ Y i z / ModularForm.discriminant z ^ N with hF
  have hΔ : ∀ z, ModularForm.discriminant z ^ N ≠ 0 := fun z ↦
    pow_ne_zero N (ModularForm.discriminant_ne_zero z)
  -- the periodic parts
  have hshift : ∀ i z, Y i (T • T • z) - 2 * Y i (T • z) + Y i z = 0 := by
    intro i z
    have h1 := (hs i z).shift
    simp only [discriminant_T_smul] at h1
    have h2 := hΔ z
    field_simp at h1
    linear_combination h1
  obtain ⟨C₁, hC₁, h₁⟩ := hY.gr.exists_exp_decay (fun i ↦ (hh i).gr)
    (fun i z ↦ gr_T_smul (hshift i) z) (p := N + n₀) fun i n hn ↦ (hv i n hn).1
  obtain ⟨C₂, hC₂, h₂⟩ := hY.ct.exists_exp_decay (fun i ↦ (hh i).ct)
    (fun i z ↦ ct_T_smul (hshift i) z) (p := N + n₀) fun i n hn ↦ (hv i n hn).2
  obtain ⟨D, hD, hDb⟩ := exists_inv_discriminant_bound
  -- the third function multiplied by the power of the discriminant
  have hT : UMod fun i z ↦ ((z : ℂ) ^ (k + 12 * N))⁻¹ * Y i (T • S • z) :=
    (UMod.inv_coe_pow _).mul hY.comp_T.comp_S
  obtain ⟨C₃, hC₃, m₃, h₃⟩ := hT.exists_nonneg
  obtain ⟨C₄, hC₄, m₄, h₄⟩ := (hg.thirdDefect k ε).exists_nonneg
  have hε1 : ‖ε‖ = 1 := by
    have h : ‖ε‖ ^ 2 = 1 := by rw [← norm_pow, hε, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ε) two_ne_zero).mp h
  set A₀ := (C₂ + 2 * C₁) * D ^ N with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  -- decay of the solution
  have hinv : ∀ z : ℍ, 1 / 2 ≤ z.im →
      ‖(ModularForm.discriminant z ^ N)⁻¹‖ ≤ D ^ N * Real.exp (2 * π * N * z.im) := by
    intro z hz
    rw [← inv_pow, norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hDb z hz) N).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hexp : ∀ z : ℍ, Real.exp (-2 * π * (N + n₀ : ℕ) * z.im) * Real.exp (2 * π * N * z.im) =
      Real.exp (-2 * π * n₀ * z.im) := by
    intro z; rw [← Real.exp_add]; congr 1; push_cast; ring
  have hF1 : ∀ i z, 1 / 2 ≤ z.im → ‖F i z‖ ≤ A₀ * size z * Real.exp (-2 * π * n₀ * z.im) ∧
      ‖F i (T • z)‖ ≤ A₀ * size z * Real.exp (-2 * π * n₀ * z.im) := by
    intro i z hz
    have e1 := h₁ i z hz
    have e2 := h₂ i z hz
    have e3 := hinv z hz
    have hs1 := one_le_size z
    have hnz := norm_le_size z
    set q := Real.exp (-2 * π * (N + n₀ : ℕ) * z.im) with hq
    have hq0 : 0 < q := Real.exp_pos _
    constructor
    · have h5 : ‖Y i z‖ ≤ (C₂ + 2 * C₁) * size z * q := by
        rw [eq_ct_add (Y i) z]
        calc _ ≤ ‖ct (Y i) z‖ + ‖(z : ℂ)‖ * ‖gr (Y i) z‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul])
          _ ≤ C₂ * q + size z * (C₁ * q) := by gcongr
          _ ≤ C₂ * size z * q + 2 * C₁ * size z * q := by
              have h6 : C₂ * q ≤ C₂ * size z * q := by
                have : C₂ ≤ C₂ * size z := le_mul_of_one_le_right hC₂ hs1
                gcongr
              have h7 : 0 ≤ C₁ * size z * q := by positivity
              nlinarith
          _ = _ := by ring
      simp only [hF]
      rw [div_eq_mul_inv, norm_mul]
      calc _ ≤ ((C₂ + 2 * C₁) * size z * q) * (D ^ N * Real.exp (2 * π * N * z.im)) := by gcongr
        _ = A₀ * size z * (q * Real.exp (2 * π * N * z.im)) := by rw [hA₀]; ring
        _ = _ := by rw [hq, hexp]
    · have h5 : ‖Y i (T • z)‖ ≤ (C₂ + 2 * C₁) * size z * q := by
        have h6 : Y i (T • z) = ct (Y i) z + (z + 1) * gr (Y i) z := by rw [ct, gr]; ring
        rw [h6]
        calc _ ≤ ‖ct (Y i) z‖ + ‖(z : ℂ) + 1‖ * ‖gr (Y i) z‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul])
          _ ≤ C₂ * q + (2 * size z) * (C₁ * q) := by
              have h7 : ‖(z : ℂ) + 1‖ ≤ 2 * size z :=
                (norm_add_le _ _).trans (by rw [norm_one]; linarith)
              gcongr
          _ ≤ C₂ * size z * q + 2 * C₁ * size z * q := by
              have h6 : C₂ * q ≤ C₂ * size z * q := by
                have : C₂ ≤ C₂ * size z := le_mul_of_one_le_right hC₂ hs1
                gcongr
              nlinarith
          _ = _ := by ring
      simp only [hF]
      rw [discriminant_T_smul, div_eq_mul_inv, norm_mul]
      calc _ ≤ ((C₂ + 2 * C₁) * size z * q) * (D ^ N * Real.exp (2 * π * N * z.im)) := by gcongr
        _ = A₀ * size z * (q * Real.exp (2 * π * N * z.im)) := by rw [hA₀]; ring
        _ = _ := by rw [hq, hexp]
  -- growth of the third function
  have hU : ∀ i z, 1 / 2 ≤ z.im → ‖third k (F i) z‖ ≤
      C₃ * D ^ N * size z ^ m₃ * Real.exp (π * (2 * N : ℕ) * z.im) := by
    intro i z hz
    have h5 : third k (F i) z = (((z : ℂ) ^ (k + 12 * N))⁻¹ * Y i (T • S • z)) *
        (ModularForm.discriminant z ^ N)⁻¹ := by
      have hz0 : (z : ℂ) ≠ 0 := ne_zero z
      have h6 := hΔ z
      simp only [third, hF, discriminant_T_smul, discriminant_S_smul, pow_add, mul_pow, ← pow_mul]
      field_simp
    rw [h5, norm_mul]
    calc _ ≤ (C₃ * size z ^ m₃) * (D ^ N * Real.exp (2 * π * N * z.im)) := by
          have := pow_nonneg (size_nonneg z) m₃
          exact mul_le_mul (h₃ i z) (hinv z hz) (norm_nonneg _) (by positivity)
      _ = _ := by
          rw [show 2 * π * N * z.im = π * (2 * N : ℕ) * z.im by push_cast; ring]; ring
  -- the differences of the third function
  have hsT : ∀ i z, third k (F i) (T • z) = 2 * F i z + ε * third k (F i) z +
      thirdDefect k ε (g i) z := fun i z ↦ third_T_smul hk hε z (hs i _) (hs i z)
  set m := 1 + m₃ + m₄ with hm
  set A := 4 * A₀ + C₃ * D ^ N + C₄ * (1 + 4 ^ m₄) with hA
  have hA0 : 0 ≤ A := by positivity
  have hmono : ∀ (z : ℍ) {n : ℕ} {c : ℝ}, 0 ≤ c → n ≤ m → c ≤ A →
      c * size z ^ n ≤ A * size z ^ m := by
    intro z n c hc hn hcA
    exact mul_le_mul hcA (size_pow_le_size_pow z hn) (pow_nonneg (size_nonneg z) n) hA0
  have p1 : 0 ≤ C₃ * D ^ N := by positivity
  have p2 : 0 ≤ C₄ * (1 + 4 ^ m₄) := by positivity
  refine ⟨A, hA0, m, fun i z hz ↦ ?_⟩
  have hs1 := one_le_size z
  have hs0 := size_nonneg z
  have hsm : size z ≤ size z ^ m := by
    calc size z = size z ^ 1 := (pow_one _).symm
      _ ≤ _ := size_pow_le_size_pow z (by omega)
  have hsm4 : size z ^ m₄ ≤ size z ^ m := size_pow_le_size_pow z (by omega)
  have hle1 : Real.exp (-2 * π * n₀ * z.im) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ 2 * π * n₀ * z.im := by have := z.im_pos; positivity
    linarith
  obtain ⟨f1, f2⟩ := hF1 i z hz
  have g1 : ‖F i z‖ ≤ A₀ * size z ^ m := f1.trans (by
    calc A₀ * size z * Real.exp (-2 * π * n₀ * z.im) ≤ A₀ * size z * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr)
  have g2 : ‖F i (T • z)‖ ≤ A₀ * size z ^ m := f2.trans (by
    calc A₀ * size z * Real.exp (-2 * π * n₀ * z.im) ≤ A₀ * size z * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr)
  have g3 : ‖thirdDefect k ε (g i) z‖ ≤ C₄ * size z ^ m := (h₄ i z).trans (by gcongr)
  have g4 : ‖thirdDefect k ε (g i) (T • z)‖ ≤ C₄ * 4 ^ m₄ * size z ^ m := by
    refine (h₄ i _).trans ?_
    calc C₄ * size (T • z) ^ m₄ ≤ C₄ * (size z * 4) ^ m₄ := by
          gcongr
          · exact size_nonneg _
          · exact size_T_smul_le z
      _ = C₄ * 4 ^ m₄ * size z ^ m₄ := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  have hsm0 : 0 ≤ size z ^ m := pow_nonneg hs0 m
  have hAA : A₀ ≤ A := by rw [hA]; linarith
  refine ⟨f1.trans ?_, f2.trans ?_, (hU i z hz).trans ?_, ?_, ?_⟩
  · gcongr
  · gcongr
  · have := hmono z p1 (show m₃ ≤ m by omega) (by rw [hA]; linarith)
    gcongr
  · rw [hsT]
    have h5 : 2 * F i z + ε * third k (F i) z + thirdDefect k ε (g i) z - ε * third k (F i) z =
        2 * F i z + thirdDefect k ε (g i) z := by ring
    rw [h5]
    calc _ ≤ 2 * ‖F i z‖ + ‖thirdDefect k ε (g i) z‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_ofNat])
      _ ≤ 2 * (A₀ * size z ^ m) + C₄ * size z ^ m := by gcongr
      _ = (2 * A₀ + C₄) * size z ^ m := by ring
      _ ≤ _ := by
          gcongr
          rw [hA]
          have : 0 ≤ C₄ * 4 ^ m₄ := by positivity
          linarith
  · rw [hsT i (T • z), hsT i z]
    have h5 : 2 * F i (T • z) + ε * (2 * F i z + ε * third k (F i) z + thirdDefect k ε (g i) z) +
        thirdDefect k ε (g i) (T • z) - third k (F i) z =
        2 * F i (T • z) + ε * (2 * F i z) + ε * thirdDefect k ε (g i) z +
          thirdDefect k ε (g i) (T • z) := by
      linear_combination third k (F i) z * hε
    rw [h5]
    calc _ ≤ 2 * ‖F i (T • z)‖ + 2 * ‖F i z‖ + ‖thirdDefect k ε (g i) z‖ +
          ‖thirdDefect k ε (g i) (T • z)‖ := by
          refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
          refine (norm_add_le _ _).trans ?_
          refine add_le_add ((norm_add_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_)
          · rw [norm_mul, norm_mul, norm_mul, hε1, Complex.norm_ofNat, one_mul]
          · rw [norm_mul, hε1, one_mul]
      _ ≤ 2 * (A₀ * size z ^ m) + 2 * (A₀ * size z ^ m) + C₄ * size z ^ m +
          C₄ * 4 ^ m₄ * size z ^ m := by gcongr
      _ = (4 * A₀ + C₄ * (1 + 4 ^ m₄)) * size z ^ m := by ring
      _ ≤ _ := by
          gcongr
          rw [hA]; linarith

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
