/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticPackingPolynomialsClassification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for `MathlibExt.NumberTheory.QuadraticPackingPolynomialsClassification` -/

namespace MathlibExtTest.NumberTheory.QuadraticPackingPolynomialsClassification

open MetaMathlibExt

private noncomputable def slopeTwelveSevenths (x y : ℝ) : ℝ :=
  6 * (x - y / 2) * (x - y / 2 - 3 / 2) + x + y + 2

private theorem qpp_twelve_sevenths :
    IsQuadraticPackingPolynomial (sectorLatticePoints ((12 : ℝ) / 7)) slopeTwelveSevenths := by
  apply (isQuadraticPackingPolynomial_image_shear_iff (1 / 2)).mp
  norm_num only [Nat.cast_ofNat]
  convert isQuadraticPackingPolynomial_sheared_example_twelve_sevenths using 1
  funext x y
  dsimp only [slopeTwelveSevenths]
  ring

-- Positive test 1: `quadraticPackingPolynomial_sector_form` recovers exact integer coefficients.
example : ∃ A B C D E F : ℤ,
    (∀ x y, slopeTwelveSevenths x y = (A : ℝ) / 2 * x * (x - 1) + B * x * y +
      (C : ℝ) / 2 * y * (y - 1) + D * x + E * y + F) ∧
    A = 12 ∧ B = -6 ∧ C = 3 ∧ D = -2 ∧ E = 7 ∧ F = 2 := by
  obtain ⟨A, B, C, D, E, F, hform, -, -, -⟩ :=
    quadraticPackingPolynomial_sector_form (by norm_num : (0 : ℝ) < 12 / 7) qpp_twelve_sevenths
  have h00 := hform 0 0
  have h10 := hform 1 0
  have hm10 := hform (-1) 0
  have h01 := hform 0 1
  have h0m1 := hform 0 (-1)
  have h11 := hform 1 1
  norm_num [slopeTwelveSevenths] at h00 h10 hm10 h01 h0m1 h11
  have hF : F = 2 := by exact_mod_cast h00.symm
  have hD : D = -2 := by
    have : (D : ℝ) = -2 := by linarith
    exact_mod_cast this
  have hA : A = 12 := by
    have : (A : ℝ) = 12 := by linarith
    exact_mod_cast this
  have hE : E = 7 := by
    have : (E : ℝ) = 7 := by linarith
    exact_mod_cast this
  have hC : C = 3 := by
    have : (C : ℝ) = 3 := by linarith
    exact_mod_cast this
  have hB : B = -6 := by
    have : (B : ℝ) = -6 := by linarith
    exact_mod_cast this
  exact ⟨A, B, C, D, E, F, hform, hA, hB, hC, hD, hE, hF⟩

-- Positive test 2: `quadraticPackingPolynomial_first_step_value` on the slope-12/7 example.
example :
    slopeTwelveSevenths (3 / 2 + 1 / 2 * staircaseFirstHeight 7 12 3)
        (staircaseFirstHeight 7 12 3) = 5 ∧
      staircaseFirstHeight 7 12 3 = 1 ∧
      ∀ x y, slopeTwelveSevenths (x + 1 / 2 * y) y = 6 * x * (x - 1) - 2 * x + 3 / 2 * y + 2 := by
  have h := quadraticPackingPolynomial_first_step_value (m := 7) (n := 12) (k := 3)
    (by decide) (by decide) (by decide) qpp_twelve_sevenths (by decide)
    consecutiveStepDifference_example_twelve_sevenths
  dsimp only at h
  have hg : (Nat.gcd (7 - 1) 12 : ℝ) = 6 := by norm_num
  have h00 : slopeTwelveSevenths 0 0 = 2 := by norm_num [slopeTwelveSevenths]
  have hy3 : staircaseFirstHeight 7 12 3 = 1 := by
    have he := h.2 1 0
    rw [hg, h00] at he
    norm_num [slopeTwelveSevenths] at he
    have : (staircaseFirstHeight 7 12 3 : ℝ) = 1 := by linarith
    exact_mod_cast this
  refine ⟨?_, hy3, fun x y => ?_⟩
  · have hstep := h.1
    rw [hg, h00] at hstep
    norm_num at hstep ⊢
    exact hstep
  · have he := h.2 x y
    rw [hg, h00, hy3] at he
    norm_num at he ⊢
    linarith [he]

-- Negative test 1: No quadratic packing polynomial exists on the sector of slope 3/2.
example : ¬ ∃ P : ℝ → ℝ → ℝ,
    IsQuadraticPackingPolynomial (sectorLatticePoints (3 / 2)) P := by
  rintro ⟨P, hP⟩
  obtain ⟨A, B, C, _, _, _, _, hA, hdisc, hα⟩ :=
    quadraticPackingPolynomial_sector_form (by norm_num : (0 : ℝ) < 3 / 2) hP
  have hne : (1 - (B : ℝ)) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hα
    norm_num at hα
  have hZ : 3 * (1 - B) = 2 * A := by
    have hR : (3 : ℝ) * (1 - B) = 2 * A := by
      have hmul := (div_eq_div_iff (by norm_num : (2 : ℝ) ≠ 0) hne).mp hα
      linarith
    exact_mod_cast hR
  have h3A : (3 : ℤ) ∣ A := ⟨A - (1 - B), by linarith⟩
  obtain ⟨k, rfl⟩ := h3A
  have hB : B = 1 - 2 * k := by omega
  rw [hB] at hdisc
  have hk_dvd : k ∣ 1 := ⟨4 - 4 * k + 3 * C, by linarith [hdisc]⟩
  have hk_eq : k = 1 := by
    have hle : k ≤ 1 := Int.le_of_dvd (by decide) hk_dvd
    omega
  subst hk_eq
  omega

-- Negative test 2: Step difference k = 2 is impossible on the sector of slope 12/7.
example : ¬ ∃ P : ℝ → ℝ → ℝ,
    IsQuadraticPackingPolynomial (sectorLatticePoints ((12 : ℝ) / 7)) P ∧
      consecutiveStepDifference 7 12 P = ((2 : ℕ) : ℝ) := by
  rintro ⟨P, hP, hkP⟩
  have h := quadraticPackingPolynomial_first_step_value (m := 7) (n := 12) (k := 2)
    (by decide) (by decide) (by decide) hP (by decide) hkP
  dsimp only at h
  have hg : (Nat.gcd (7 - 1) 12 : ℝ) = 6 := by norm_num
  have hmem10 : ((1 : ℝ), (0 : ℝ)) ∈ sectorStaircase 7 12 2 := by
    refine ⟨⟨1, 0, by simp, by norm_num, by norm_num⟩, ?_⟩
    norm_num [show Nat.gcd (7 - 1) 12 = 6 by decide]
  have hy2 : staircaseFirstHeight 7 12 2 = 0 :=
    Nat.sInf_eq_zero.mpr (Or.inl ⟨1, by simpa using hmem10⟩)
  have hhalf := h.2 (1 / 2) 1
  rw [hg, hy2] at hhalf
  norm_num at hhalf
  have hmem11 : ((1 : ℝ), (1 : ℝ)) ∈ sectorLatticePoints ((12 : ℝ) / 7) :=
    ⟨1, 1, by simp, by norm_num, by norm_num⟩
  obtain ⟨N₁, hN₁⟩ := hP.exists_nat_eq hmem11
  obtain ⟨N₀, hN₀⟩ := hP.exists_nat_eq (zero_mem_sectorLatticePoints ((12 : ℝ) / 7))
  dsimp only at hN₁ hN₀
  have hbad : 2 * (N₁ : ℝ) = 2 * (N₀ : ℝ) + 1 := by linarith
  have hbadZ : 2 * N₁ = 2 * N₀ + 1 := by exact_mod_cast hbad
  omega

-- Negative test 3: Positivity `0 < α` is essential; for `α = -1`, Cantor pairing packs `I(-1)`
-- yet violates `α = A / (1 - B)`.
private def cantorNat (u v : ℕ) : ℕ :=
  (u + v) * (u + v + 1) / 2 + v

private theorem two_dvd_mul_succ (s : ℕ) : 2 ∣ s * (s + 1) := by
  induction s with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + s + 1, ?_⟩
    linarith

private theorem cantorNat_cast (u v : ℕ) :
    (cantorNat u v : ℝ) = ((u + v : ℕ) : ℝ) * (((u + v : ℕ) : ℝ) + 1) / 2 + v := by
  obtain ⟨k, hk⟩ := two_dvd_mul_succ (u + v)
  have hdiv : (u + v) * (u + v + 1) / 2 = k := by
    rw [hk, Nat.mul_div_cancel_left _ (by decide)]
  have hkR : (2 : ℝ) * k = ((u + v : ℕ) : ℝ) * (((u + v : ℕ) : ℝ) + 1) := by
    exact_mod_cast hk.symm
  dsimp [cantorNat]
  rw [hdiv, Nat.cast_add, ← hkR]
  ring

private theorem cantorNat_inj {u₁ v₁ u₂ v₂ : ℕ} (h : cantorNat u₁ v₁ = cantorNat u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨k₁, hk₁⟩ := two_dvd_mul_succ (u₁ + v₁)
  obtain ⟨k₂, hk₂⟩ := two_dvd_mul_succ (u₂ + v₂)
  have hd₁ : (u₁ + v₁) * (u₁ + v₁ + 1) / 2 = k₁ := by
    rw [hk₁, Nat.mul_div_cancel_left _ (by decide)]
  have hd₂ : (u₂ + v₂) * (u₂ + v₂ + 1) / 2 = k₂ := by
    rw [hk₂, Nat.mul_div_cancel_left _ (by decide)]
  have heq : (u₁ + v₁) * (u₁ + v₁ + 1) + 2 * v₁ = (u₂ + v₂) * (u₂ + v₂ + 1) + 2 * v₂ := by
    dsimp [cantorNat] at h
    rw [hd₁, hd₂] at h
    omega
  have hs : u₁ + v₁ = u₂ + v₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmul : (u₁ + v₁ + 1) * (u₁ + v₁ + 2) ≤ (u₂ + v₂) * (u₂ + v₂ + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    · have hmul : (u₂ + v₂ + 1) * (u₂ + v₂ + 2) ≤ (u₁ + v₁) * (u₁ + v₁ + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith
  rw [hs] at heq
  omega

private theorem cantorNat_surj (N : ℕ) : ∃ u v : ℕ, cantorNat u v = N := by
  induction N with
  | zero => exact ⟨0, 0, rfl⟩
  | succ N ih =>
    obtain ⟨u, v, rfl⟩ := ih
    cases u with
    | zero =>
      refine ⟨v + 1, 0, ?_⟩
      obtain ⟨k, hk⟩ := two_dvd_mul_succ v
      dsimp [cantorNat]
      have h1 : (v + 1 + 0) * (v + 1 + 0 + 1) = 2 * (k + v + 1) := by linarith
      have h2 : (0 + v) * (0 + v + 1) = 2 * k := by linarith
      have hd₁ : (v + 1 + 0) * (v + 1 + 0 + 1) / 2 = k + v + 1 := by
        rw [h1, Nat.mul_div_cancel_left _ (by decide)]
      have hd₂ : (0 + v) * (0 + v + 1) / 2 = k := by
        rw [h2, Nat.mul_div_cancel_left _ (by decide)]
      rw [hd₁, hd₂]
    | succ u =>
      refine ⟨u, v + 1, ?_⟩
      dsimp [cantorNat]
      have hs : u + (v + 1) = u + 1 + v := by omega
      rw [hs]
      omega

example :
    IsQuadraticPackingPolynomial (sectorLatticePoints (-1)) (fun x y => x * (x - 1) / 2 + y) ∧
      ¬ ∃ A B C D E F : ℤ,
        (∀ x y, x * (x - 1) / 2 + y = (A : ℝ) / 2 * x * (x - 1) + B * x * y +
          (C : ℝ) / 2 * y * (y - 1) + D * x + E * y + F) ∧
        0 < A ∧ B ^ 2 = A * C ∧ (-1 : ℝ) = (A : ℝ) / (1 - B) := by
  constructor
  · refine ⟨⟨1 / 2, 0, 0, -1 / 2, 1, 0, Or.inl (by norm_num), fun x y => by ring⟩, ?_⟩
    have hval (u v : ℕ) :
        (-((u + v : ℕ) : ℝ)) * (-((u + v : ℕ) : ℝ) - 1) / 2 + v = cantorNat u v := by
      rw [cantorNat_cast]
      ring
    constructor
    · rintro _ ⟨x, y, rfl, hy, hxy⟩
      have hy0 : 0 ≤ y := by exact_mod_cast hy
      have hu0 : 0 ≤ -x - y := by
        have hR : (0 : ℝ) ≤ -x - y := by linarith
        exact_mod_cast hR
      let u := (-x - y).toNat
      let v := y.toNat
      have hx : (x : ℝ) = -((u + v : ℕ) : ℝ) := by
        have hZ : x = -((u + v : ℕ) : ℤ) := by
          have huZ : (u : ℤ) = -x - y := Int.toNat_of_nonneg hu0
          have hvZ : (v : ℤ) = y := Int.toNat_of_nonneg hy0
          omega
        exact_mod_cast hZ
      have hy' : (y : ℝ) = v := by exact_mod_cast (Int.toNat_of_nonneg hy0).symm
      refine ⟨cantorNat u v, ?_⟩
      dsimp only
      rw [hx, hy', hval]
    constructor
    · rintro _ ⟨x₁, y₁, rfl, hy₁, hxy₁⟩ _ ⟨x₂, y₂, rfl, hy₂, hxy₂⟩ heq
      have hy10 : 0 ≤ y₁ := by exact_mod_cast hy₁
      have hy20 : 0 ≤ y₂ := by exact_mod_cast hy₂
      have hu10 : 0 ≤ -x₁ - y₁ := by exact_mod_cast (by linarith : (0 : ℝ) ≤ -x₁ - y₁)
      have hu20 : 0 ≤ -x₂ - y₂ := by exact_mod_cast (by linarith : (0 : ℝ) ≤ -x₂ - y₂)
      let u₁ := (-x₁ - y₁).toNat; let v₁ := y₁.toNat
      let u₂ := (-x₂ - y₂).toNat; let v₂ := y₂.toNat
      have hx₁ : (x₁ : ℝ) = -((u₁ + v₁ : ℕ) : ℝ) := by
        exact_mod_cast (show x₁ = -((u₁ + v₁ : ℕ) : ℤ) by
          have := Int.toNat_of_nonneg hu10; have := Int.toNat_of_nonneg hy10; omega)
      have hx₂ : (x₂ : ℝ) = -((u₂ + v₂ : ℕ) : ℝ) := by
        exact_mod_cast (show x₂ = -((u₂ + v₂ : ℕ) : ℤ) by
          have := Int.toNat_of_nonneg hu20; have := Int.toNat_of_nonneg hy20; omega)
      have hy₁' : (y₁ : ℝ) = v₁ := by exact_mod_cast (Int.toNat_of_nonneg hy10).symm
      have hy₂' : (y₂ : ℝ) = v₂ := by exact_mod_cast (Int.toNat_of_nonneg hy20).symm
      dsimp only at heq
      rw [hx₁, hx₂, hy₁', hy₂', hval, hval, Nat.cast_inj] at heq
      obtain ⟨hu_eq, hv_eq⟩ := cantorNat_inj heq
      rw [hx₁, hx₂, hy₁', hy₂', hu_eq, hv_eq]
    · rintro _ ⟨N, rfl⟩
      obtain ⟨u, v, rfl⟩ := cantorNat_surj N
      refine ⟨(-((u + v : ℕ) : ℝ), (v : ℝ)), ?_, ?_⟩
      · refine ⟨-((u + v : ℕ) : ℤ), (v : ℤ), by simp, by positivity, ?_⟩
        push_cast
        linarith [show (0 : ℝ) ≤ (u : ℝ) by positivity]
      · exact hval u v
  · rintro ⟨A, B, _, _, _, _, hform, -, -, hα⟩
    have h00 := hform 0 0
    have h10 := hform 1 0
    have hm10 := hform (-1) 0
    have h01 := hform 0 1
    have h11 := hform 1 1
    norm_num at h00 h10 hm10 h01 h11
    have hA : (A : ℝ) = 1 := by linarith
    have hB : (B : ℝ) = 0 := by linarith
    rw [hA, hB] at hα
    norm_num at hα

end MathlibExtTest.NumberTheory.QuadraticPackingPolynomialsClassification
