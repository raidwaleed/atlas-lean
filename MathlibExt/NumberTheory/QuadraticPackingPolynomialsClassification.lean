/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import MathlibExt.NumberTheory.QuadraticPackingPolynomials
import MathlibExt.NumberTheory.QuadraticPackingPolynomialRationalForm
import MathlibExt.NumberTheory.QuadraticPackingPolynomialsShearedCriterion
import all MathlibExt.NumberTheory.QuadraticPackingPolynomialsStaircaseCongruence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification of quadratic packing polynomials on sectors

Every quadratic packing polynomial on a positive real sector `I(α)` takes integer values on the
entire integer lattice, has parabolic leading part `(A / 2) x (x - 1) + B x y + (C / 2) y (y - 1)`
with `A > 0` and `B ^ 2 = A * C`, and forces the sector slope to satisfy `α = A / (1 - B)`.
In particular, the slope `α` is rational. For a coprime rational slope `n / m` with positive
step difference `k`, the first-step value on the `k`-th staircase is `P 0 0 + k`, and the sheared
polynomial has linear coefficient `n / l - (k * l - n) / 2 - staircaseFirstHeight m n k`.

## References

- Madeline Brandt and Kåre Schou Gjaldbæk, *Classification of Quadratic Packing Polynomials on
  Sectors of R^2*, INTEGERS 25 (2025), Article A81, pp. 1–23, Theorem 1 and Lemma 1.
-/

namespace MetaMathlibExt

namespace QuadraticPackingClassification

private theorem integral_values_real {α : ℝ} (hα : 0 < α) {P : ℝ → ℝ → ℝ}
    (hP : IsQuadraticPackingPolynomial (sectorLatticePoints α) P) (x y : ℤ) :
    ∃ z : ℤ, (z : ℝ) = P x y := by
  obtain ⟨a, b, c, d, e, f, -, h⟩ := hP.1
  obtain ⟨u, hu⟩ := exists_nat_gt (2 / α)
  have huR : (2 : ℝ) < α * u := by rwa [div_lt_iff₀ hα, mul_comm] at hu
  obtain ⟨t₀, ht₀⟩ := exists_nat_gt (max (-y : ℝ) ((y : ℝ) - α * x))
  let t : ℤ := max (t₀ : ℤ) 1
  have ht_pos : 0 < t := by omega
  have ht_y : -(y : ℝ) < t := by
    have h1 : -(y : ℝ) < t₀ := (le_max_left _ _).trans_lt ht₀
    have h2 : (t₀ : ℝ) ≤ t := by exact_mod_cast (le_max_left (t₀ : ℤ) 1)
    exact lt_of_lt_of_le h1 h2
  have ht_cone : (y : ℝ) - α * x < t := by
    have h1 : (y : ℝ) - α * x < t₀ := (le_max_right _ _).trans_lt ht₀
    have h2 : (t₀ : ℝ) ≤ t := by exact_mod_cast (le_max_left (t₀ : ℤ) 1)
    exact lt_of_lt_of_le h1 h2
  have H (j : ℤ) (hj : 1 ≤ j) :
      ∃ w : ℕ, (w : ℝ) = P (x + (j * t : ℤ) * u) (y + (j * t : ℤ)) := by
    have hjt : (t : ℝ) ≤ (j : ℝ) * t := by
      exact_mod_cast le_mul_of_one_le_left ht_pos.le hj
    have hy0 : 0 ≤ (y : ℝ) + (j : ℝ) * t := by linarith
    have hcone : (y : ℝ) + (j : ℝ) * t ≤ α * ((x : ℝ) + (j : ℝ) * t * u) := by
      have h1 : (t : ℝ) ≤ (j : ℝ) * t * (α * u - 1) := by nlinarith [huR]
      linarith
    have hmem : ((↑(x + j * t * u) : ℝ), (↑(y + j * t) : ℝ)) ∈ sectorLatticePoints α := by
      refine ⟨x + j * t * u, y + j * t, rfl, ?_, ?_⟩ <;> push_cast <;> linarith
    obtain ⟨w, hw⟩ := hP.exists_nat_eq hmem
    exact ⟨w, by simpa using hw⟩
  obtain ⟨w₁, h₁⟩ := H 1 le_rfl
  obtain ⟨w₂, h₂⟩ := H 2 (by decide)
  obtain ⟨w₃, h₃⟩ := H 3 (by decide)
  refine ⟨3 * (w₁ : ℤ) - 3 * w₂ + w₃, ?_⟩
  push_cast at *
  rw [h₁, h₂, h₃]
  simp only [h]
  ring

private theorem sector_ray_pos {α : ℝ} (hα : 0 < α) {P : ℝ → ℝ → ℝ}
    (hP : IsQuadraticPackingPolynomial (sectorLatticePoints α) P)
    {A B C D E F : ℤ}
    (hform : ∀ x y, P x y = (A : ℝ) / 2 * x * (x - 1) + B * x * y +
      (C : ℝ) / 2 * y * (y - 1) + D * x + E * y + F)
    {u v : ℕ} (hv : 0 < v) (huv : (v : ℝ) ≤ α * u) :
    0 < A ∧ B ^ 2 = A * C ∧ 0 < A * u + B * v := by
  let D' : ℤ := 2 * D - A
  let E' : ℤ := 2 * E - C
  let F' : ℤ := 2 * F
  let H : ℤ := A * u + B * v
  let K : ℤ := A * (u : ℤ) ^ 2 + 2 * B * u * v + C * (v : ℤ) ^ 2
  let J : ℤ := D' * u + E' * v
  have h2P (x y : ℝ) : 2 * P x y =
      A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + D' * x + E' * y + F' := by
    rw [hform]
    dsimp [D', E', F']
    push_cast
    ring
  have hgeom (x y : ℤ) :
      (quadraticPackingPolynomial_staircase_congruence.poly A H K D' J F' x y : ℝ) =
        2 * P (x + (u : ℝ) * y) (v * y) := by
    rw [h2P]
    dsimp [quadraticPackingPolynomial_staircase_congruence.poly, H, K, J]
    push_cast
    ring
  have hmem (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      ((x + (u : ℝ) * y), ((v : ℝ) * y)) ∈ sectorLatticePoints α := by
    refine ⟨x + u * y, v * y, ?_, ?_, ?_⟩
    · push_cast; ring
    · push_cast; positivity
    · push_cast
      have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
      have hyR : (0 : ℝ) ≤ y := by exact_mod_cast hy
      nlinarith [mul_nonneg hα.le hxR, mul_le_mul_of_nonneg_right huv hyR]
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hinj : quadraticPackingPolynomial_staircase_congruence.QuadInjective
      (quadraticPackingPolynomial_staircase_congruence.poly A H K D' J F') := by
    intro x y x' y' hx hy hx' hy' heq
    have hval := congrArg (Int.cast (R := ℝ)) heq
    rw [hgeom, hgeom] at hval
    have he := hP.2.injOn (hmem _ _ hx hy) (hmem _ _ hx' hy')
      (show P _ _ = P _ _ by linarith)
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    have hy'eq := mul_left_cancel₀ hvR h₂
    rw [hy'eq, add_left_inj] at h₁
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast hy'eq⟩
  have hnn (x : ℤ) (hx : 0 ≤ x) :
      0 ≤ quadraticPackingPolynomial_staircase_congruence.poly A H K D' J F' x 0 := by
    obtain ⟨t, ht⟩ := hP.exists_nat_eq (hmem x 0 hx le_rfl)
    have h := hgeom x 0
    dsimp only at ht
    have h0 : 0 ≤ (quadraticPackingPolynomial_staircase_congruence.poly A H K D' J F' x 0 : ℝ) :=
      by rw [h, ← ht]; positivity
    exact_mod_cast h0
  obtain ⟨hA, hH, hdet⟩ :=
    quadraticPackingPolynomial_staircase_congruence.positive_coefficients hinj hnn
  have hAC : A * C = B ^ 2 := by
    dsimp [K, H] at hdet
    have h0 : (A * C - B ^ 2) * (v : ℤ) ^ 2 = 0 := by linear_combination hdet
    have hvZ : (v : ℤ) ≠ 0 := by exact_mod_cast hv.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hvZ))
  exact ⟨hA, hAC.symm, hH⟩

private theorem sector_integral_form {α : ℝ} (hα : 0 < α) {P : ℝ → ℝ → ℝ}
    (hP : IsQuadraticPackingPolynomial (sectorLatticePoints α) P) :
    ∃ A B C D E F : ℤ,
      (∀ x y, P x y = (A : ℝ) / 2 * x * (x - 1) + B * x * y + (C : ℝ) / 2 * y * (y - 1) +
        D * x + E * y + F) ∧
      0 < A ∧ B ^ 2 = A * C := by
  obtain ⟨a, b, c, d, e, f, -, h⟩ := hP.1
  choose z hz using integral_values_real hα hP
  let A := z 1 0 + z (-1) 0 - 2 * z 0 0
  let B := z 1 1 - z 1 0 - z 0 1 + z 0 0
  let C := z 0 1 + z 0 (-1) - 2 * z 0 0
  let D := z 1 0 - z 0 0
  let E := z 0 1 - z 0 0
  let F := z 0 0
  have hA : (A : ℝ) = 2 * a := by simp [A, hz, h]; ring
  have hB : (B : ℝ) = b := by simp [B, hz, h]; ring
  have hC : (C : ℝ) = 2 * c := by simp [C, hz, h]; ring
  have hD : (D : ℝ) = a + d := by simp [D, hz, h]; ring
  have hE : (E : ℝ) = c + e := by simp [E, hz, h]; ring
  have hF : (F : ℝ) = f := by simp [F, hz, h]
  have hform : ∀ x y, P x y = (A : ℝ) / 2 * x * (x - 1) + B * x * y +
      (C : ℝ) / 2 * y * (y - 1) + D * x + E * y + F := by
    intro x y
    rw [hA, hB, hC, hD, hE, hF, h]
    ring
  obtain ⟨u, hu⟩ := exists_nat_gt (1 / α)
  have huv : (1 : ℝ) ≤ α * u := by
    have h1 : 1 < α * u := by rwa [div_lt_iff₀ hα, mul_comm] at hu
    exact h1.le
  obtain ⟨hApos, hdisc, _⟩ := sector_ray_pos hα hP hform (u := u) (v := 1) Nat.one_pos huv
  exact ⟨A, B, C, D, E, F, hform, hApos, hdisc⟩

private theorem delta_pos {α : ℝ} (hα : 0 < α) {P : ℝ → ℝ → ℝ}
    (hP : IsQuadraticPackingPolynomial (sectorLatticePoints α) P)
    {A B C D E F : ℤ}
    (hform : ∀ x y, P x y = (A : ℝ) / 2 * x * (x - 1) + B * x * y +
      (C : ℝ) / 2 * y * (y - 1) + D * x + E * y + F)
    (hA : 0 < A) : 0 < (A : ℝ) + B * α := by
  by_contra! hδ
  have hBneg : B < 0 := by
    by_contra! hB
    have hAR : (0 : ℝ) < A := by exact_mod_cast hA
    have hBR : (0 : ℝ) ≤ B := by exact_mod_cast hB
    nlinarith [mul_nonneg hBR hα.le]
  let a : ℕ := A.toNat
  let b : ℕ := (-B).toNat
  have ha : (a : ℤ) = A := Int.toNat_of_nonneg hA.le
  have hb : (b : ℤ) = -B := Int.toNat_of_nonneg (by omega)
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  rcases lt_or_eq_of_le hδ with hlt | heq
  · have huv : (a : ℝ) ≤ α * b := by
      have haR : (a : ℝ) = A := by exact_mod_cast ha
      have hbR : (b : ℝ) = -B := by exact_mod_cast hb
      rw [haR, hbR]
      linarith
    obtain ⟨_, _, hpos⟩ := sector_ray_pos hα hP hform ha_pos huv
    rw [ha, hb] at hpos
    linarith
  · have hα_rat : α = (a : ℝ) / b := by
      have haR : (a : ℝ) = A := by exact_mod_cast ha
      have hbR : (b : ℝ) = -B := by exact_mod_cast hb
      have hbne : (b : ℝ) ≠ 0 := by exact_mod_cast hb_pos.ne'
      rw [haR, hbR]
      exact (eq_div_iff (by linarith [show (0 : ℝ) < -B by rw [← hbR]; positivity])).mpr
        (by linarith)
    let g := Nat.gcd a b
    let n := a / g
    let m := b / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha_pos
    have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd ha_pos (Nat.gcd_dvd_left a b)) hg
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hb_pos (Nat.gcd_dvd_right a b)) hg
    have hmn : Nat.Coprime m n := (Nat.coprime_div_gcd_div_gcd hg).symm
    have hα_nm : α = (n : ℝ) / m := by
      have ha_eq : (a : ℝ) = n * g := by
        exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
      have hb_eq : (b : ℝ) = m * g := by
        exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
      have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      rw [hα_rat, ha_eq, hb_eq]
      field_simp
    have hPnm : IsQuadraticPackingPolynomial (sectorLatticePoints ((n : ℝ) / m)) P := by
      rwa [← hα_nm]
    obtain ⟨_, D₁, E₁, F₁, hst⟩ :=
      quadraticPackingPolynomial_rational_sector_form hm hn hmn hPnm
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hAn : (A : ℝ) = n := by
      have h1 : P 1 0 + P (-1) 0 - 2 * P 0 0 = (A : ℝ) := by simp only [hform]; ring
      have h2 : P 1 0 + P (-1) 0 - 2 * P 0 0 = (n : ℝ) := by
        simp only [hst]; field_simp [hnR]; ring
      linarith
    have han : a = n := by
      have haR : (a : ℝ) = A := by exact_mod_cast ha
      exact_mod_cast haR.trans hAn
    have hbm : b = m := by
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb_pos.ne'
      have hrat : (a : ℝ) / b = (n : ℝ) / m := hα_rat.symm.trans hα_nm
      rw [han] at hrat
      have hmul : (n : ℝ) * m = (n : ℝ) * b := by field_simp at hrat; exact hrat
      exact_mod_cast (mul_left_cancel₀ hnR hmul).symm
    have hBm : (B : ℝ) = 1 - (m : ℝ) := by
      have h1 : P 1 1 - P 1 0 - P 0 1 + P 0 0 = (B : ℝ) := by simp only [hform]; ring
      have h2 : P 1 1 - P 1 0 - P 0 1 + P 0 0 = 1 - (m : ℝ) := by
        simp only [hst]; field_simp [hnR]; ring
      linarith
    have hbR : (b : ℝ) = -B := by exact_mod_cast hb
    rw [hbm] at hbR
    linarith

private theorem alpha_eq_div_one_sub {α : ℝ} (hα : 0 < α) {P : ℝ → ℝ → ℝ}
    (hP : IsQuadraticPackingPolynomial (sectorLatticePoints α) P)
    {A B C D E F : ℤ}
    (hform : ∀ x y, P x y = (A : ℝ) / 2 * x * (x - 1) + B * x * y +
      (C : ℝ) / 2 * y * (y - 1) + D * x + E * y + F)
    (hA : 0 < A) (hdisc : B ^ 2 = A * C) (hδ : 0 < (A : ℝ) + B * α) :
    α = (A : ℝ) / (1 - B) := by
  let δ : ℝ := (A : ℝ) + B * α
  let μ : ℝ := min (A : ℝ) δ
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hμ : 0 < μ := lt_min hAR hδ
  have hμ_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≤ α * x) :
      μ * x ≤ (A : ℝ) * x + B * y := by
    by_cases hB : (0 : ℝ) ≤ B
    · have h1 : μ * x ≤ (A : ℝ) * x := mul_le_mul_of_nonneg_right (min_le_left _ _) hx
      nlinarith [mul_nonneg hB hy]
    · have hB' : (B : ℝ) ≤ 0 := (not_le.mp hB).le
      have h1 : μ * x ≤ δ * x := mul_le_mul_of_nonneg_right (min_le_right _ _) hx
      have h2 : (B : ℝ) * (α * x) ≤ B * y := mul_le_mul_of_nonpos_left hxy hB'
      dsimp [δ] at h1
      linarith
  let L₁ : ℝ := A * (2 * D - A)
  let L₂ : ℝ := A * (2 * E - C)
  let L₀ : ℝ := 2 * A * F
  have hquad (x y : ℝ) :
      2 * (A : ℝ) * P x y = ((A : ℝ) * x + B * y) ^ 2 + L₁ * x + L₂ * y + L₀ := by
    have hdiscR : (B : ℝ) ^ 2 = (A : ℝ) * C := by exact_mod_cast hdisc
    rw [hform]
    dsimp [L₁, L₂, L₀]
    linear_combination -y ^ 2 * hdiscR
  let C₀ : ℝ := |L₁| / μ + |L₂| * (α / μ) + |L₀| + 1
  have hC₀ : 0 < C₀ := by positivity
  have herr {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ α * x) :
      |2 * (A : ℝ) * P x y - ((A : ℝ) * x + B * y) ^ 2| ≤
        C₀ * (((A : ℝ) * x + B * y) + 1) := by
    have hx : 0 ≤ x := by nlinarith
    have hs : μ * x ≤ (A : ℝ) * x + B * y := hμ_le x y hx hy hxy
    set s := (A : ℝ) * x + B * y
    have hs0 : 0 ≤ s := le_trans (mul_nonneg hμ.le hx) hs
    have hx_le : x ≤ s / μ := (le_div_iff₀ hμ).mpr (by rw [mul_comm]; exact hs)
    have hy_le : y ≤ (α / μ) * s := by
      calc y ≤ α * x := hxy
        _ ≤ α * (s / μ) := mul_le_mul_of_nonneg_left hx_le hα.le
        _ = (α / μ) * s := by ring
    have h1 : |L₁ * x + L₂ * y + L₀| ≤ |L₁| * x + |L₂| * y + |L₀| := by
      calc |L₁ * x + L₂ * y + L₀|
          ≤ |L₁ * x + L₂ * y| + |L₀| := abs_add_le _ _
        _ ≤ |L₁ * x| + |L₂ * y| + |L₀| := by grw [abs_add_le]
        _ = |L₁| * x + |L₂| * y + |L₀| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
    have h2 : |L₁| * x + |L₂| * y + |L₀| ≤ C₀ * (s + 1) := by
      dsimp [C₀]
      have ha₁ : |L₁| * x ≤ (|L₁| / μ) * (s + 1) := by
        calc |L₁| * x ≤ |L₁| * (s / μ) := mul_le_mul_of_nonneg_left hx_le (abs_nonneg _)
          _ = (|L₁| / μ) * s := by ring
          _ ≤ (|L₁| / μ) * (s + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have ha₂ : |L₂| * y ≤ (|L₂| * (α / μ)) * (s + 1) := by
        calc |L₂| * y ≤ |L₂| * ((α / μ) * s) := mul_le_mul_of_nonneg_left hy_le (abs_nonneg _)
          _ = (|L₂| * (α / μ)) * s := by ring
          _ ≤ (|L₂| * (α / μ)) * (s + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have ha₃ : |L₀| ≤ (|L₀| + 1) * (s + 1) := by nlinarith [abs_nonneg L₀]
      linarith
    have hsub : 2 * (A : ℝ) * P x y - s ^ 2 = L₁ * x + L₂ * y + L₀ := by
      rw [hquad x y]
      ring
    rw [hsub]
    exact h1.trans h2
  let K : ℝ := δ / (A * α)
  let E₁ : ℝ := C₀ / (2 * A) + (K / 2 + 1) * (α / δ) + (K / 2 + 2)
  let d_diff : ℝ := α / (2 * A * δ) - 1 / (2 * A)
  have hK : 0 < K := by positivity
  have hE₁ : 0 < E₁ := by positivity
  have hmain : ∀ T : ℕ, C₀ + 1 ≤ (T : ℝ) → |d_diff * (T : ℝ) ^ 2| ≤ E₁ * ((T : ℝ) + 1) := by
    intro T hTC
    let Y_real : ℝ := (α / δ) * T
    let M : ℕ := ⌊Y_real⌋₊
    let L (y : ℕ) : ℝ := (y : ℝ) / α
    let U (y : ℕ) : ℝ := ((T : ℝ) - B * y) / A
    let S : Finset (Σ _ : ℕ, ℕ) :=
      (Finset.range (M + 1)).sigma fun y => Finset.Icc ⌈L y⌉₊ ⌊U y⌋₊
    have hLU {y : ℕ} (hy : y ≤ M) : L y ≤ U y := by
      have hyY : (y : ℝ) ≤ α * T / δ := by
        have h1 : (y : ℝ) ≤ M := by exact_mod_cast hy
        have h2 : (M : ℝ) ≤ Y_real := Nat.floor_le (by positivity)
        have h3 : Y_real = α * T / δ := by dsimp [Y_real]; ring
        linarith
      have hmul : (y : ℝ) * δ ≤ α * T := (le_div_iff₀ hδ).mp hyY
      rw [show L y = (y : ℝ) / α from rfl, show U y = ((T : ℝ) - B * y) / A from rfl,
        div_le_div_iff₀ hα hAR]
      dsimp [δ] at hmul
      linarith
    have hmem_S_iff {p : Σ _ : ℕ, ℕ} :
        p ∈ S ↔ (p.1 : ℝ) ≤ α * p.2 ∧ (A : ℝ) * p.2 + B * p.1 ≤ T := by
      rw [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_Icc]
      constructor
      · rintro ⟨hyM, hxL, hxU⟩
        have hU0 : 0 ≤ U p.1 := (by dsimp [L]; positivity : 0 ≤ L p.1).trans (hLU hyM)
        have hLle : L p.1 ≤ p.2 := Nat.ceil_le.mp hxL
        have hUge : (p.2 : ℝ) ≤ U p.1 := (Nat.le_floor_iff hU0).mp hxU
        have h1 : (p.1 : ℝ) ≤ p.2 * α := (div_le_iff₀ hα).mp hLle
        have h2 : (p.2 : ℝ) * A ≤ T - B * p.1 := (le_div_iff₀ hAR).mp hUge
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        have hLle : L p.1 ≤ p.2 := (div_le_iff₀ hα).mpr (by linarith)
        have hUge : (p.2 : ℝ) ≤ U p.1 := (le_div_iff₀ hAR).mpr (by linarith)
        have hLU' : L p.1 ≤ U p.1 := hLle.trans hUge
        have hmul : (p.1 : ℝ) * A ≤ ((T : ℝ) - B * p.1) * α :=
          (div_le_div_iff₀ hα hAR).mp hLU'
        have hyY : (p.1 : ℝ) ≤ Y_real := by
          dsimp [Y_real]
          have h3 : (p.1 : ℝ) * δ ≤ α * T := by dsimp [δ]; linarith
          have h4 : (p.1 : ℝ) ≤ α * T / δ := (le_div_iff₀ hδ).mpr h3
          linarith [show α * T / δ = α / δ * T by ring]
        exact ⟨Nat.le_floor hyY, Nat.ceil_le.mpr hLle, Nat.le_floor hUge⟩
    let Pnat (p : Σ _ : ℕ, ℕ) : ℕ := ⌊P (p.2 : ℝ) (p.1 : ℝ)⌋₊
    have hlat {p : Σ _ : ℕ, ℕ} (hp : p ∈ S) :
        ((p.2 : ℝ), (p.1 : ℝ)) ∈ sectorLatticePoints α :=
      ⟨p.2, p.1, rfl, Nat.cast_nonneg _, (hmem_S_iff.mp hp).1⟩
    have hPnat {p : Σ _ : ℕ, ℕ} (hp : p ∈ S) :
        (Pnat p : ℝ) = P (p.2 : ℝ) (p.1 : ℝ) := by
      obtain ⟨N, hN⟩ := hP.exists_nat_eq (hlat hp)
      dsimp [Pnat]
      rw [← hN, Nat.floor_natCast]
    have hPnat_inj : Set.InjOn Pnat (S : Set (Σ _ : ℕ, ℕ)) := by
      intro p hp q hq heq
      have h1 : P (p.2 : ℝ) (p.1 : ℝ) = P (q.2 : ℝ) (q.1 : ℝ) := by
        rw [← hPnat hp, ← hPnat hq, heq]
      obtain ⟨hx, hy⟩ := Prod.mk.inj (hP.2.injOn (hlat hp) (hlat hq) h1)
      have hx' : p.2 = q.2 := Nat.cast_injective hx
      have hy' : p.1 = q.1 := Nat.cast_injective hy
      cases p
      cases q
      simp only at hx' hy'
      subst hx'
      subst hy'
      rfl
    have hcard_img : (S.image Pnat).card = S.card := Finset.card_image_of_injOn hPnat_inj
    have hV_nonneg : 0 ≤ ((T : ℝ) ^ 2 - C₀ * ((T : ℝ) + 1)) / (2 * A) := by
      have hnum : 0 ≤ (T : ℝ) ^ 2 - C₀ * ((T : ℝ) + 1) := by nlinarith
      exact div_nonneg hnum (by positivity)
    let V_nat : ℕ := ⌊((T : ℝ) ^ 2 - C₀ * ((T : ℝ) + 1)) / (2 * A)⌋₊
    have hV_sub : Finset.range V_nat ⊆ S.image Pnat := by
      intro N hN
      have hNlt : (N : ℝ) < V_nat := by exact_mod_cast Finset.mem_range.mp hN
      have hNbound : (N : ℝ) < ((T : ℝ) ^ 2 - C₀ * ((T : ℝ) + 1)) / (2 * A) :=
        hNlt.trans_le (Nat.floor_le hV_nonneg)
      have hN2A : 2 * (A : ℝ) * N < (T : ℝ) ^ 2 - C₀ * ((T : ℝ) + 1) := by
        have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * A)).mp hNbound
        linarith
      obtain ⟨q, hq, hqval⟩ := hP.2.surjOn (Set.mem_range_self N)
      obtain ⟨x, y, rfl, hy, hxy⟩ := hq
      have hx0 : 0 ≤ x := by
        have hxR : (0 : ℝ) ≤ x := by
          by_contra! h
          linarith [mul_neg_of_pos_of_neg hα h]
        exact_mod_cast hxR
      have hy0 : 0 ≤ y := by exact_mod_cast hy
      let x' := x.toNat
      let y' := y.toNat
      have hx' : (x' : ℝ) = x := by exact_mod_cast Int.toNat_of_nonneg hx0
      have hy' : (y' : ℝ) = y := by exact_mod_cast Int.toNat_of_nonneg hy0
      have hxy' : (y' : ℝ) ≤ α * x' := by rwa [hx', hy']
      have hval' : P (x' : ℝ) (y' : ℝ) = N := by rw [hx', hy']; exact hqval
      have hs_le : (A : ℝ) * x' + B * y' ≤ T := by
        by_contra! hgt
        set s := (A : ℝ) * x' + B * y'
        have herr' := herr (Nat.cast_nonneg y') hxy'
        have hlow : s ^ 2 - C₀ * (s + 1) ≤ 2 * (A : ℝ) * P x' y' := by
          linarith [(abs_le.mp herr').1]
        have hmono : (T : ℝ) ^ 2 - C₀ * ((T : ℝ) + 1) ≤ s ^ 2 - C₀ * (s + 1) := by
          have h1 : 0 ≤ (s - T) * (s + T - C₀) := mul_nonneg (by linarith) (by linarith)
          linarith
        linarith
      have hmem' : (⟨y', x'⟩ : Σ _ : ℕ, ℕ) ∈ S := hmem_S_iff.mpr ⟨hxy', hs_le⟩
      refine Finset.mem_image.mpr ⟨⟨y', x'⟩, hmem', ?_⟩
      dsimp [Pnat]
      rw [hval', Nat.floor_natCast]
    have hU_nonneg : 0 ≤ ((T : ℝ) ^ 2 + C₀ * ((T : ℝ) + 1)) / (2 * A) := by positivity
    let U_nat : ℕ := ⌊((T : ℝ) ^ 2 + C₀ * ((T : ℝ) + 1)) / (2 * A)⌋₊ + 1
    have hU_sub : S.image Pnat ⊆ Finset.range U_nat := by
      intro N hN
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hN
      obtain ⟨hxy', hs_le⟩ := hmem_S_iff.mp hp
      set s := (A : ℝ) * p.2 + B * p.1
      have hs0 : 0 ≤ s :=
        le_trans (mul_nonneg hμ.le (Nat.cast_nonneg _))
          (hμ_le p.2 p.1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hxy')
      have herr' := herr (Nat.cast_nonneg p.1) hxy'
      have hup : 2 * (A : ℝ) * P p.2 p.1 ≤ s ^ 2 + C₀ * (s + 1) := by
        linarith [(abs_le.mp herr').2]
      have hupT : 2 * (A : ℝ) * (Pnat p : ℝ) ≤ (T : ℝ) ^ 2 + C₀ * ((T : ℝ) + 1) := by
        rw [hPnat hp]
        have h1 : s ^ 2 + C₀ * (s + 1) ≤ (T : ℝ) ^ 2 + C₀ * ((T : ℝ) + 1) := by nlinarith
        exact hup.trans h1
      have hdiv : (Pnat p : ℝ) ≤ ((T : ℝ) ^ 2 + C₀ * ((T : ℝ) + 1)) / (2 * A) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * A)).mpr (by linarith)
      have hlt : (Pnat p : ℝ) < U_nat := by
        have h1 := Nat.lt_floor_add_one (((T : ℝ) ^ 2 + C₀ * ((T : ℝ) + 1)) / (2 * A))
        dsimp only [U_nat]
        push_cast
        linarith
      exact Finset.mem_range.mpr (by exact_mod_cast hlt)
    have hcard_low : ((T : ℝ) ^ 2 - C₀ * ((T : ℝ) + 1)) / (2 * A) - 1 ≤ (S.card : ℝ) := by
      have h1 : (V_nat : ℝ) ≤ (S.card : ℝ) := by
        have hle := Finset.card_le_card hV_sub
        rw [Finset.card_range, hcard_img] at hle
        exact_mod_cast hle
      have h2 := Nat.lt_floor_add_one (((T : ℝ) ^ 2 - C₀ * ((T : ℝ) + 1)) / (2 * A))
      change ((T : ℝ) ^ 2 - C₀ * ((T : ℝ) + 1)) / (2 * A) < (V_nat : ℝ) + 1 at h2
      linarith
    have hcard_up : (S.card : ℝ) ≤ ((T : ℝ) ^ 2 + C₀ * ((T : ℝ) + 1)) / (2 * A) + 1 := by
      have h1 : (S.card : ℝ) ≤ (U_nat : ℝ) := by
        have hle := Finset.card_le_card hU_sub
        rw [Finset.card_range, hcard_img] at hle
        exact_mod_cast hle
      have h2 : (U_nat : ℝ) ≤ ((T : ℝ) ^ 2 + C₀ * ((T : ℝ) + 1)) / (2 * A) + 1 := by
        dsimp [U_nat]
        push_cast
        linarith [Nat.floor_le hU_nonneg]
      exact h1.trans h2
    have hS_card : (S.card : ℝ) =
        ∑ y ∈ Finset.range (M + 1), ((Finset.Icc ⌈L y⌉₊ ⌊U y⌋₊).card : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
    have hIcc_lo : ∀ y ∈ Finset.range (M + 1),
        U y - L y - 1 ≤ ((Finset.Icc ⌈L y⌉₊ ⌊U y⌋₊).card : ℝ) := by
      intro y hy
      have hyM : y ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
      have hL0 : 0 ≤ L y := by dsimp [L]; positivity
      rw [Nat.card_Icc]
      have ha_lt : (⌈L y⌉₊ : ℝ) < L y + 1 := Nat.ceil_lt_add_one hL0
      have hb_lt : U y < (⌊U y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (U y)
      by_cases hab : ⌈L y⌉₊ ≤ ⌊U y⌋₊ + 1
      · rw [Nat.cast_sub hab]
        push_cast
        linarith
      · have hle : ⌊U y⌋₊ + 1 ≤ ⌈L y⌉₊ := by omega
        have hzero : ⌊U y⌋₊ + 1 - ⌈L y⌉₊ = 0 := by omega
        rw [hzero, Nat.cast_zero]
        have hleR : (⌊U y⌋₊ : ℝ) + 1 ≤ ⌈L y⌉₊ := by exact_mod_cast hle
        linarith
    have hIcc_hi : ∀ y ∈ Finset.range (M + 1),
        ((Finset.Icc ⌈L y⌉₊ ⌊U y⌋₊).card : ℝ) ≤ U y - L y + 1 := by
      intro y hy
      have hyM : y ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
      have hLUy : L y ≤ U y := hLU hyM
      have hU0 : 0 ≤ U y := (by dsimp [L]; positivity : 0 ≤ L y).trans hLUy
      rw [Nat.card_Icc]
      have ha_le : L y ≤ (⌈L y⌉₊ : ℝ) := Nat.le_ceil (L y)
      have hb_le : (⌊U y⌋₊ : ℝ) ≤ U y := Nat.floor_le hU0
      by_cases hab : ⌈L y⌉₊ ≤ ⌊U y⌋₊ + 1
      · rw [Nat.cast_sub hab]
        push_cast
        linarith
      · have hzero : ⌊U y⌋₊ + 1 - ⌈L y⌉₊ = 0 := by omega
        rw [hzero, Nat.cast_zero]
        linarith
    let sum_ideal : ℝ := ∑ y ∈ Finset.range (M + 1), (U y - L y)
    have hsum_lo : sum_ideal - ((M : ℝ) + 1) ≤ (S.card : ℝ) := by
      rw [hS_card]
      have h1 := Finset.sum_le_sum hIcc_lo
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, Nat.cast_add, Nat.cast_one] at h1
      exact h1
    have hsum_hi : (S.card : ℝ) ≤ sum_ideal + ((M : ℝ) + 1) := by
      rw [hS_card]
      have h1 := Finset.sum_le_sum hIcc_hi
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, Nat.cast_add, Nat.cast_one] at h1
      exact h1
    have hUL (y : ℕ) : U y - L y = (T : ℝ) / A - K * y := by
      dsimp [U, L, K, δ]
      field_simp [hAR.ne', hα.ne']
      ring
    have hsum_y : 2 * ∑ y ∈ Finset.range (M + 1), (y : ℝ) = ((M : ℝ) + 1) * M := by
      have h := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two (M + 1))
      push_cast at h
      linarith
    have hKsum : 2 * (K * ∑ y ∈ Finset.range (M + 1), (y : ℝ)) = K * (((M : ℝ) + 1) * M) := by
      rw [← mul_assoc, mul_comm 2 K, mul_assoc, hsum_y]
    have hsum_ideal : 2 * sum_ideal =
        2 * ((M : ℝ) + 1) * ((T : ℝ) / A) - K * (((M : ℝ) + 1) * M) := by
      dsimp [sum_ideal]
      simp_rw [hUL]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
      push_cast
      linarith [hKsum]
    let θ : ℝ := Y_real - M
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (by positivity))
    have hθ1 : θ ≤ 1 := by linarith [Nat.lt_floor_add_one Y_real]
    have hTA : (T : ℝ) / A = K * Y_real := by
      dsimp [K, Y_real]
      field_simp [hAR.ne', hα.ne', hδ.ne']
    have hM_eq : (M : ℝ) = Y_real - θ := by dsimp [θ]; ring
    have hquad_ideal : 2 * sum_ideal = K * (Y_real ^ 2 + Y_real + θ * (1 - θ)) := by
      rw [hsum_ideal, hTA, hM_eq]
      ring
    have hθprod0 : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0 (by linarith)
    have hθprod1 : θ * (1 - θ) ≤ 1 := by nlinarith [sq_nonneg θ]
    have hideal_lo : K / 2 * Y_real ^ 2 ≤ sum_ideal := by
      have h1 : K * Y_real ^ 2 ≤ 2 * sum_ideal := by
        rw [hquad_ideal]
        nlinarith [mul_nonneg hK.le hθprod0]
      linarith
    have hideal_hi : sum_ideal ≤ K / 2 * Y_real ^ 2 + K / 2 * (Y_real + 1) := by
      have h1 : 2 * sum_ideal ≤ K * (Y_real ^ 2 + Y_real + 1) := by
        rw [hquad_ideal]
        nlinarith [mul_le_mul_of_nonneg_left hθprod1 hK.le]
      have h2 : K * (Y_real ^ 2 + Y_real + 1) =
          2 * (K / 2 * Y_real ^ 2 + K / 2 * (Y_real + 1)) := by
        ring
      linarith
    have hmain_coeff : K / 2 * Y_real ^ 2 = α / (2 * A * δ) * (T : ℝ) ^ 2 := by
      dsimp [K, Y_real]
      field_simp [hAR.ne', hα.ne', hδ.ne']
      ring
    have hM1 : (M : ℝ) + 1 ≤ Y_real + 1 := by linarith [hθ0, hM_eq]
    have hS_lo : α / (2 * A * δ) * (T : ℝ) ^ 2 - (Y_real + 1) ≤ (S.card : ℝ) := by
      linarith [hsum_lo, hideal_lo, hmain_coeff, hM1]
    have hS_hi : (S.card : ℝ) ≤
        α / (2 * A * δ) * (T : ℝ) ^ 2 + K / 2 * (Y_real + 1) + (Y_real + 1) := by
      linarith [hsum_hi, hideal_hi, hmain_coeff, hM1]
    have hd_eq : d_diff * (T : ℝ) ^ 2 =
        α / (2 * A * δ) * (T : ℝ) ^ 2 - (T : ℝ) ^ 2 / (2 * A) := by
      dsimp [d_diff]
      ring
    have hC₀_split1 : ((T : ℝ) ^ 2 - C₀ * ((T : ℝ) + 1)) / (2 * A) =
        (T : ℝ) ^ 2 / (2 * A) - C₀ / (2 * A) * ((T : ℝ) + 1) := by ring
    have hC₀_split2 : ((T : ℝ) ^ 2 + C₀ * ((T : ℝ) + 1)) / (2 * A) =
        (T : ℝ) ^ 2 / (2 * A) + C₀ / (2 * A) * ((T : ℝ) + 1) := by ring
    rw [hC₀_split1] at hcard_low
    rw [hC₀_split2] at hcard_up
    have hY_le : Y_real ≤ (α / δ) * ((T : ℝ) + 1) := by
      dsimp [Y_real]
      nlinarith [show (0 : ℝ) ≤ α / δ by positivity]
    have hT1 : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ T by positivity]
    have hbound_E : (K / 2 + 1) * (Y_real + 1) + C₀ / (2 * A) * ((T : ℝ) + 1) + 1 ≤
        E₁ * ((T : ℝ) + 1) := by
      have h1 : (K / 2 + 1) * Y_real ≤ (K / 2 + 1) * ((α / δ) * ((T : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hY_le (by positivity)
      have h2 : (K / 2 + 2) * 1 ≤ (K / 2 + 2) * ((T : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hT1 (by positivity)
      have h3 : (K / 2 + 1) * (Y_real + 1) = (K / 2 + 1) * Y_real + (K / 2 + 1) := by ring
      have h4 : E₁ * ((T : ℝ) + 1) = C₀ / (2 * A) * ((T : ℝ) + 1) +
          (K / 2 + 1) * ((α / δ) * ((T : ℝ) + 1)) + (K / 2 + 2) * ((T : ℝ) + 1) := by
        dsimp [E₁]; ring
      linarith
    apply abs_le.mpr
    constructor
    · linarith [hd_eq, hS_hi, hcard_low, hbound_E]
    · have hK0 : 0 ≤ K / 2 * (Y_real + 1) := by positivity
      linarith [hd_eq, hS_lo, hcard_up, hbound_E, hK0]
  have hd_zero : d_diff = 0 := by
    by_contra hne
    have hε : 0 < |d_diff| := abs_pos.mpr hne
    obtain ⟨T, hTgt⟩ := exists_nat_gt (max (C₀ + 1) (2 * E₁ / |d_diff| + 1))
    have hTC : C₀ + 1 ≤ (T : ℝ) := (le_max_left _ _).trans hTgt.le
    have hTE : 2 * E₁ / |d_diff| + 1 < (T : ℝ) := (le_max_right _ _).trans_lt hTgt
    have hbound := hmain T hTC
    have h1T : (1 : ℝ) ≤ T := by linarith
    have hdiv : 2 * E₁ < (T : ℝ) * |d_diff| := (div_lt_iff₀ hε).mp (by linarith)
    have hsq : E₁ * ((T : ℝ) + 1) ≤ 2 * E₁ * T := by nlinarith
    have hsq2 : 2 * E₁ * (T : ℝ) < |d_diff| * (T : ℝ) ^ 2 := by nlinarith
    have habs : |d_diff * (T : ℝ) ^ 2| = |d_diff| * (T : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    linarith
  have hαδ : α = δ := by
    have h : α / (2 * (A : ℝ) * δ) = 1 / (2 * A) := sub_eq_zero.mp hd_zero
    field_simp [hAR.ne', hδ.ne'] at h
    exact h
  have h1B : (1 : ℝ) - B ≠ 0 := by
    intro h0
    have hA0 : (A : ℝ) = 0 := by
      dsimp [δ] at hαδ
      linarith [show B * α = α by nlinarith]
    exact hAR.ne' hA0
  refine (eq_div_iff h1B).mpr ?_
  dsimp [δ] at hαδ
  linarith

end QuadraticPackingClassification

open QuadraticPackingClassification

@[expose] public section

/-- **Form of a quadratic packing polynomial on a sector (Gjaldbæk).** Let $\alpha > 0$ be a real
number and let $P$ be a quadratic packing polynomial on the lattice sector $I(\alpha)$. Then there
are integers $A, B, C, D, E, F$ with $A > 0$, $B^2 = AC$ and $\alpha = A/(1 - B)$ such that for
all real $x, y$
$$P(x, y) = \tfrac{A}{2} x(x - 1) + Bxy + \tfrac{C}{2} y(y - 1) + Dx + Ey + F.$$
In particular $\alpha$ is rational.

Source: Brandt and Gjaldbæk, *Classification of Quadratic Packing Polynomials on Sectors of
R^2*, INTEGERS 25 (2025), Article A81, Theorem 1 (`integers-2025-A81-thm-1`). -/
public theorem quadraticPackingPolynomial_sector_form {α : ℝ} (hα : 0 < α)
    {P : ℝ → ℝ → ℝ} (hP : IsQuadraticPackingPolynomial (sectorLatticePoints α) P) :
    ∃ A B C D E F : ℤ,
      (∀ x y, P x y = (A : ℝ) / 2 * x * (x - 1) + B * x * y + (C : ℝ) / 2 * y * (y - 1) +
        D * x + E * y + F) ∧
      0 < A ∧ B ^ 2 = A * C ∧ α = (A : ℝ) / (1 - B) := by
  obtain ⟨A, B, C, D, E, F, hform, hA, hdisc⟩ := sector_integral_form hα hP
  have hδ := delta_pos hα hP hform hA
  exact ⟨A, B, C, D, E, F, hform, hA, hdisc, alpha_eq_div_one_sub hα hP hform hA hdisc hδ⟩

/-- **First step value and sheared form of a quadratic packing polynomial.** Let $m, n$ be
coprime positive integers, let $l = \gcd(m - 1, n)$, and let $P$ be a quadratic packing
polynomial on the lattice points $I(n/m)$ of the sector of slope $n/m$ whose step difference
for $m, n$ is a positive integer $k$. Put $F = P(0, 0)$ and
$\hat P(x, y) = P(x + \frac{m - 1}{n} y, y)$, and let $\bar y_k$ be the height of the first step
of the $k$-th staircase of the sector. Then $\hat P(k/(n/l), \bar y_k) = F + k$, and for all
real $x, y$ one has $\hat P(x, y) = \frac{n}{2} x (x - 1) + D x + \frac{k}{n/l} y + F$ with
$D = n/l - (kl - n)/2 - \bar y_k$.

The step difference is taken as a natural number; by Theorem 1 of the source it is an integer
for every quadratic packing polynomial.

Source: Brandt and Gjaldbæk, *Classification of Quadratic Packing Polynomials on Sectors of
R^2*, INTEGERS 25 (2025), Article A81, Lemma 1 (`integers-2025-A81-lem-1`). -/
public theorem quadraticPackingPolynomial_first_step_value {m n k : ℕ} (hm : 0 < m)
    (hn : 0 < n) (hmn : Nat.Coprime m n) {P : ℝ → ℝ → ℝ}
    (hP : IsQuadraticPackingPolynomial (sectorLatticePoints ((n : ℝ) / m)) P)
    (hk : 0 < k) (hkP : consecutiveStepDifference m n P = k) :
    let l : ℝ := Nat.gcd (m - 1) n
    let Phat : ℝ → ℝ → ℝ := fun x y => P (x + ((m : ℝ) - 1) / n * y) y
    Phat (k / (n / l)) (staircaseFirstHeight m n k) = P 0 0 + k ∧
      ∀ x y, Phat x y = (n : ℝ) / 2 * x * (x - 1) +
        (n / l - (k * l - n) / 2 - staircaseFirstHeight m n k) * x + k / (n / l) * y + P 0 0 := by
  dsimp only
  obtain ⟨_, _, hform⟩ := quadraticPackingPolynomial_necessary_form hm hn hmn hP hk hkP
  have hyk := quadraticPackingPolynomial_staircaseFirstHeight hm hn hmn hP hk hkP
  let g := Nat.gcd (m - 1) n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hn
  have hg_dvd : g ∣ n := Nat.gcd_dvd_right _ _
  have hd_pos : 0 < n / g := Nat.div_pos (Nat.le_of_dvd hn hg_dvd) hg_pos
  have hn_eq : (n : ℝ) = ((n / g : ℕ) : ℝ) * (g : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hg_dvd).symm
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hdR : ((n / g : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hdiv : (n : ℝ) / (g : ℝ) = ((n / g : ℕ) : ℝ) := (div_eq_iff hgR).mpr hn_eq
  have hngR : (n : ℝ) / (g : ℝ) ≠ 0 := by rw [hdiv]; exact hdR
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hykR : (staircaseFirstHeight m n k : ℝ) = (n : ℝ) / (g : ℝ) - 1 := by
    rw [hyk, Nat.cast_sub hd_pos, Nat.cast_one, hdiv]
  refine ⟨?_, fun x y => ?_⟩
  · rw [hform, hykR]
    field_simp [hgR, hngR, hnR]
    ring
  · rw [hform x y, hykR]
    field_simp [hgR, hngR, hnR]
    ring

end

end MetaMathlibExt
