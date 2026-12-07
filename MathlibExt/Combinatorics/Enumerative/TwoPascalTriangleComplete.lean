/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.NumberTheory.TrinomialCoefficient
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.ComputeDegree
import MathlibExt.Combinatorics.Enumerative.RiordanArraySum
import MathlibExt.Combinatorics.Enumerative.TrinomialCoefficientRationalSeries

/-!
# The 2-Pascal triangle: Lagrange–Bürmann inversion and Riordan-array formulas

This module completes the formalization of Yassine Otmani's results on the 2-Pascal triangle:
* `MetaMathlibExt.implicit_riordan_sum_inverse`: inversion of an implicit Riordan array sum
  over an arbitrary field, proved via a characteristic-free Lagrange–Bürmann identity lifted from
  the universal integral polynomial ring.
* `MetaMathlibExt.trinomialCoefficient_eq_coeff_sqrt`: extraction of trinomial coefficients along
  lines from the square-root series `S` satisfying `S^2 = 1 - 2X - 3X^2`, `S(0) = 1`.
* `MetaMathlibExt.trinomialCoefficient_eq_coeff_alpha_mul_beta_pow`: representation
  `trinomialCoefficient n k = [t^{2n}] α β^k` from the algebraic Riordan array `(α, β)`.

## References

* Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of Integer
  Sequences 28 (2025), Article 25.3.5, Theorem 6, Theorem 38, and Theorem 47.
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

namespace TwoPascalTriangleComplete

/-! ### Part 1: Characteristic-free Lagrange–Bürmann identity -/

private theorem constantCoeff_subst_zero {R : Type*} [CommRing R] {u : PowerSeries R}
    (hu : constantCoeff u = 0) (p : PowerSeries R) :
    constantCoeff (p.subst u : PowerSeries R) = constantCoeff p := by
  simpa only [constantCoeff_eq, Algebra.algebraMap_self, RingHom.id_apply] using
    constantCoeff_subst_of_constantCoeff_zero hu p

private theorem subst_inv_of_constantCoeff_ne_zero {K : Type*} [Field K] {u p : PowerSeries K}
    (hu : constantCoeff u = 0) (hp : constantCoeff p ≠ 0) :
    p⁻¹.subst u = (p.subst u)⁻¹ := by
  have hu' := HasSubst.of_constantCoeff_zero' hu
  have hp' : constantCoeff (p.subst u : PowerSeries K) ≠ 0 := by
    simpa only [constantCoeff_subst_zero hu] using hp
  apply (eq_inv_iff_mul_eq_one hp').2
  rw [← subst_mul hu', PowerSeries.inv_mul_cancel _ hp, ← coe_substAlgHom hu', map_one]

/-- Derivative of `X * g⁻¹`. -/
private theorem derivative_X_mul_inv {K : Type*} [Field K] {g : PowerSeries K}
    (hg : constantCoeff g ≠ 0) :
    derivative (X * g⁻¹) = (g - X * derivative g) * g⁻¹ ^ 2 := by
  rw [Derivation.leibniz, derivative_X, derivative_inv', smul_eq_mul, smul_eq_mul, mul_one]
  have hmul : g * g⁻¹ ^ 2 = g⁻¹ := by
    rw [pow_two, ← mul_assoc, PowerSeries.mul_inv_cancel g hg, one_mul]
  linear_combination -hmul

/-- Residue vanishing in a `CharZero` integral domain: for any unit `u` of `PowerSeries R`
and `d ≥ 1`, `coeff d (u⁻¹ ^ d + X * derivative u * u⁻¹ ^ (d + 1)) = 0`. -/
private theorem coeff_residue_eq_zero_charZero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (u : (PowerSeries R)ˣ) {d : ℕ} (hd : 0 < d) :
    coeff d (((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) ^ d +
      X * derivative (u : PowerSeries R) *
        ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) ^ (d + 1)) = 0 := by
  let v : PowerSeries R := (u⁻¹ : (PowerSeries R)ˣ)
  have hderiv :
      derivative (v ^ d) = -(d : R) • (derivative (u : PowerSeries R) * v ^ (d + 1)) := by
    rw [derivative_pow]
    have hdv : derivative v = -v ^ 2 * derivative (u : PowerSeries R) := by
      simp [v]
    rw [hdv]
    have hpow : v ^ (d - 1) * v ^ 2 = v ^ (d + 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc (d : PowerSeries R) * v ^ (d - 1) * (-v ^ 2 * derivative (u : PowerSeries R))
        = -(d : PowerSeries R) * (derivative (u : PowerSeries R) * (v ^ (d - 1) * v ^ 2)) := by
          ring
      _ = -(d : R) • (derivative (u : PowerSeries R) * v ^ (d + 1)) := by
          rw [hpow]
          simp [Algebra.smul_def, map_natCast]
  have hX : coeff d (X * derivative (v ^ d)) = (d : R) * coeff d (v ^ d) := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring
  have hmul : (d : R) * coeff d (v ^ d + X * derivative (u : PowerSeries R) * v ^ (d + 1)) = 0 := by
    rw [map_add, mul_add, ← hX, hderiv, neg_smul, mul_neg, mul_smul_comm, map_neg, map_smul,
      smul_eq_mul, ← mul_assoc]
    ring
  exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hd.ne')

/-- If two power series agree on all coefficients `≤ d`, then so do their derivatives up to
`d - 1`, and `X * derivative` up to `d`. -/
private theorem coeff_X_mul_derivative_congr {R : Type*} [CommRing R] {f g : PowerSeries R}
    {d : ℕ} (h : ∀ j ≤ d, coeff j f = coeff j g) :
    coeff d (X * derivative f) = coeff d (X * derivative g) := by
  cases d with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_derivative, h (m + 1) le_rfl]

/-- If two power series with constant term `1` agree on coefficients `≤ d`,
so do their inverses. -/
private theorem coeff_inv_congr {K : Type*} [Field K] {f g : PowerSeries K}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) {d : ℕ}
    (h : ∀ j ≤ d, coeff j f = coeff j g) :
    ∀ j ≤ d, coeff j f⁻¹ = coeff j g⁻¹ := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      rw [coeff_zero_eq_constantCoeff]
      simp [hf, hg]
    | succ m =>
      have hfm : coeff (m + 1) (f * f⁻¹) = 0 := by
        rw [PowerSeries.mul_inv_cancel f (by simp [hf]), coeff_one,
          ite_eq_right (Nat.succ_ne_zero m)]
      have hgm : coeff (m + 1) (g * g⁻¹) = 0 := by
        rw [PowerSeries.mul_inv_cancel g (by simp [hg]), coeff_one,
          ite_eq_right (Nat.succ_ne_zero m)]
      rw [coeff_mul] at hfm hgm
      have h0 : (0, m + 1) ∈ Finset.antidiagonal (m + 1) :=
        Finset.mem_antidiagonal.mpr (zero_add (m + 1))
      rw [← Finset.add_sum_erase _ _ h0] at hfm hgm
      have hrest : ∑ x ∈ (Finset.antidiagonal (m + 1)).erase (0, m + 1),
          coeff x.1 f * coeff x.2 f⁻¹ =
          ∑ x ∈ (Finset.antidiagonal (m + 1)).erase (0, m + 1),
          coeff x.1 g * coeff x.2 g⁻¹ := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ (0, m + 1) := (Finset.mem_erase.mp hx).1
        have hsum : x.1 + x.2 = m + 1 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hx2 : x.2 < m + 1 := by
          by_contra hge
          have h1 : x.1 = 0 := by omega
          have h2 : x.2 = m + 1 := by omega
          exact hne (Prod.ext h1 h2)
        rw [h x.1 (by omega), ih x.2 hx2 (by omega)]
      rw [coeff_zero_eq_constantCoeff, hf, one_mul] at hfm
      rw [coeff_zero_eq_constantCoeff, hg, one_mul] at hgm
      rw [hrest] at hfm
      linear_combination hfm - hgm

/-- If `f` and `g` agree up to degree `d`, so do `f ^ k` and `g ^ k`. -/
private theorem coeff_pow_congr {R : Type*} [CommRing R] {f g : PowerSeries R} {d : ℕ}
    (h : ∀ j ≤ d, coeff j f = coeff j g) (k : ℕ) :
    ∀ j ≤ d, coeff j (f ^ k) = coeff j (g ^ k) := by
  induction k with
  | zero => intro j _; simp
  | succ k ih =>
    intro j hj
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
    rw [ih x.1 (by omega), h x.2 (by omega)]

/-- Characteristic-free residue vanishing over any field `K`:
for `g : PowerSeries K` with `constantCoeff g ≠ 0` and `d ≥ 1`,
`coeff d (derivative (X * g) * g⁻¹ ^ (d + 1)) = 0`. -/
private theorem coeff_residue_eq_zero {K : Type*} [Field K] {g : PowerSeries K}
    (hg : constantCoeff g ≠ 0) {d : ℕ} (hd : 0 < d) :
    coeff d (derivative (X * g) * g⁻¹ ^ (d + 1)) = 0 := by
  -- Normalize `g` to `g₁ = C (g(0)⁻¹) * g` with `constantCoeff g₁ = 1`.
  let c : K := constantCoeff g
  let g₁ : PowerSeries K := C c⁻¹ * g
  have hg₁0 : constantCoeff g₁ = 1 := by
    simp [g₁, c, inv_mul_cancel₀ hg]
  have hscale : derivative (X * g) * g⁻¹ ^ (d + 1) =
      C (c⁻¹ ^ d) * (derivative (X * g₁) * g₁⁻¹ ^ (d + 1)) := by
    have hg_eq : g = C c * g₁ := by
      dsimp only [g₁]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hg, map_one, one_mul]
    have hinv : g⁻¹ = C c⁻¹ * g₁⁻¹ := by
      symm
      apply (eq_inv_iff_mul_eq_one hg).2
      rw [hg_eq]
      calc (C c⁻¹ * g₁⁻¹) * (C c * g₁) = C (c⁻¹ * c) * (g₁⁻¹ * g₁) := by
            rw [map_mul C]; ring
        _ = 1 := by
            rw [inv_mul_cancel₀ hg, map_one, PowerSeries.inv_mul_cancel g₁ (by simp [hg₁0]),
              mul_one]
    have hderiv : derivative (X * g) = C c * derivative (X * g₁) := by
      rw [hg_eq, show X * (C c * g₁) = C c * (X * g₁) by ring, Derivation.leibniz, derivative_C,
        smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    rw [hderiv, hinv, mul_pow, ← map_pow]
    calc C c * derivative (X * g₁) * (C (c⁻¹ ^ (d + 1)) * g₁⁻¹ ^ (d + 1))
        = C (c * c⁻¹ ^ (d + 1)) * (derivative (X * g₁) * g₁⁻¹ ^ (d + 1)) := by
          rw [map_mul C]; ring
      _ = C (c⁻¹ ^ d) * (derivative (X * g₁) * g₁⁻¹ ^ (d + 1)) := by
          rw [pow_succ', ← mul_assoc c, mul_inv_cancel₀ hg, one_mul]
  rw [hscale, coeff_C_mul]
  suffices h0 : coeff d (derivative (X * g₁) * g₁⁻¹ ^ (d + 1)) = 0 by rw [h0, mul_zero]
  -- Lift the degree-`d` truncation of `g₁` to the universal `CharZero` ring
  -- `MvPolynomial (Fin d) ℤ`.
  let R := MvPolynomial (Fin d) ℤ
  have : CharZero R := ⟨fun a b h => by
    have := congrArg (MvPolynomial.eval (0 : Fin d → ℤ)) h
    simpa using this⟩
  let G : PowerSeries R := 1 + ∑ i : Fin d, C (MvPolynomial.X i) * X ^ (i.1 + 1)
  have hG0 : constantCoeff G = 1 := by
    simp only [G, map_add, map_one, map_sum, map_mul, constantCoeff_C, map_pow, constantCoeff_X,
      zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero]
  have hGunit : IsUnit G := by
    rw [isUnit_iff_constantCoeff, hG0]
    exact isUnit_one
  let u : (PowerSeries R)ˣ := hGunit.unit
  have hu_val : (u : PowerSeries R) = G := hGunit.unit_spec
  have hR0 := coeff_residue_eq_zero_charZero u hd
  let φ : R →+* K :=
    MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i : Fin d => coeff (i.1 + 1) g₁)
  have hφ0 : coeff d ((PowerSeries.map φ ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) ^ d +
      X * derivative (PowerSeries.map φ G) *
        (PowerSeries.map φ ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) ^ (d + 1)) = 0 := by
    have h := congrArg φ hR0
    rw [map_zero, ← coeff_map, map_add, map_pow, map_mul, map_mul, map_X, map_pow, hu_val] at h
    have hdm : PowerSeries.map φ (derivative G) = derivative (PowerSeries.map φ G) := by
      ext k
      simp [coeff_derivative]
    rw [hdm] at h
    exact h
  let g₂ : PowerSeries K := PowerSeries.map φ G
  have hg₂0 : constantCoeff g₂ = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hG0, map_one]
  have hinv_map :
      PowerSeries.map φ ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) = g₂⁻¹ := by
    apply (eq_inv_iff_mul_eq_one (by simp [hg₂0])).2
    rw [show g₂ = PowerSeries.map φ (u : PowerSeries R) by rw [hu_val], ← map_mul,
      Units.inv_mul, map_one]
  rw [hinv_map] at hφ0
  have hagree : ∀ j ≤ d, coeff j g₁ = coeff j g₂ := by
    intro j hj
    cases j with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, hg₁0, hg₂0]
    | succ m =>
      have hmd : m < d := by omega
      dsimp only [g₂, G]
      rw [coeff_map, map_add, map_sum, coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add,
        map_sum]
      rw [Finset.sum_eq_single ⟨m, hmd⟩]
      · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one]
        exact (MvPolynomial.eval₂_X (Int.castRingHom K)
          (fun i : Fin d => coeff (i.1 + 1) g₁) ⟨m, hmd⟩).symm
      · intro i _ hne
        have hne' : m ≠ i.1 := fun h => hne (Fin.ext h.symm)
        simp [coeff_C_mul, coeff_X_pow, hne']
      · intro h; exact absurd (Finset.mem_univ _) h
  have hinv_eq : ∀ j ≤ d, coeff j g₁⁻¹ = coeff j g₂⁻¹ :=
    coeff_inv_congr hg₁0 hg₂0 hagree
  have hpow_d : coeff d (g₁⁻¹ ^ d) = coeff d (g₂⁻¹ ^ d) :=
    coeff_pow_congr hinv_eq d d le_rfl
  have hpow_d1 : ∀ j ≤ d, coeff j (g₁⁻¹ ^ (d + 1)) = coeff j (g₂⁻¹ ^ (d + 1)) :=
    coeff_pow_congr hinv_eq (d + 1)
  have hprod : coeff d (X * derivative g₁ * g₁⁻¹ ^ (d + 1)) =
      coeff d (X * derivative g₂ * g₂⁻¹ ^ (d + 1)) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
    rw [coeff_X_mul_derivative_congr (fun j hj => hagree j (by omega)), hpow_d1 x.2 (by omega)]
  have hexp : derivative (X * g₁) * g₁⁻¹ ^ (d + 1) =
      g₁⁻¹ ^ d + X * derivative g₁ * g₁⁻¹ ^ (d + 1) := by
    rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one, add_mul, pow_succ',
      show g₁ * (g₁⁻¹ * g₁⁻¹ ^ d) = (g₁ * g₁⁻¹) * g₁⁻¹ ^ d by ring,
      PowerSeries.mul_inv_cancel g₁ (by simp [hg₁0]), one_mul, add_comm]
  rw [hexp, map_add, hpow_d, hprod, ← map_add]
  exact hφ0

/-- **Lagrange–Bürmann coefficient extraction** over any field `K`:
for `g : PowerSeries K` with `g(0) ≠ 0`, `h = X * g`, and any `B : PowerSeries K`,
`coeff n B = coeff n (B.subst h * derivative h * g⁻¹ ^ (n + 1))`. -/
private theorem coeff_eq_coeff_subst_lagrange {K : Type*} [Field K]
    {g : PowerSeries K} (hg : constantCoeff g ≠ 0) (B : PowerSeries K) (n : ℕ) :
    coeff n B = coeff n (B.subst (X * g) * derivative (X * g) * g⁻¹ ^ (n + 1)) := by
  let h : PowerSeries K := X * g
  have hh0 : constantCoeff h = 0 := by simp [h]
  have hh' := HasSubst.of_constantCoeff_zero' hh0
  have hB : coeff n (B.subst h * derivative h * g⁻¹ ^ (n + 1)) =
      ∑ m ∈ Finset.range (n + 1),
        coeff m B * coeff n (h ^ m * derivative h * g⁻¹ ^ (n + 1)) := by
    rw [mul_assoc, coeff_mul]
    have hsubst (j : ℕ) (hj : j ≤ n) :
        coeff j (B.subst h) = ∑ m ∈ Finset.range (n + 1), coeff m B * coeff j (h ^ m) := by
      rw [coeff_subst' hh']
      simp only [smul_eq_mul]
      refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
      rw [Function.mem_support] at hm
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hmgt : n < m := by omega
      have hzero : coeff j (h ^ m) = 0 := by
        rw [show h ^ m = X ^ m * g ^ m by dsimp only [h]; ring, coeff_X_pow_mul']
        exact ite_eq_right (by omega)
      exact hm (by simp [hzero])
    have h1 : ∑ x ∈ Finset.antidiagonal n,
        coeff x.1 (B.subst h) * coeff x.2 (derivative h * g⁻¹ ^ (n + 1)) =
        ∑ x ∈ Finset.antidiagonal n,
          (∑ m ∈ Finset.range (n + 1), coeff m B * coeff x.1 (h ^ m)) *
            coeff x.2 (derivative h * g⁻¹ ^ (n + 1)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hle : x.1 ≤ n := by have := Finset.mem_antidiagonal.mp hx; omega
      rw [hsubst x.1 hle]
    rw [h1]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc (h ^ m), coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hB, Finset.sum_eq_single n]
  · have hdiag : coeff n (h ^ n * derivative h * g⁻¹ ^ (n + 1)) = 1 := by
      have heq : h ^ n * derivative h * g⁻¹ ^ (n + 1) =
          X ^ n * (derivative h * g⁻¹) := by
        dsimp only [h]
        rw [mul_pow, pow_succ]
        have hcancel : g ^ n * g⁻¹ ^ n = 1 := by
          rw [← mul_pow, PowerSeries.mul_inv_cancel g hg, one_pow]
        calc X ^ n * g ^ n * derivative (X * g) * (g⁻¹ ^ n * g⁻¹)
            = X ^ n * ((g ^ n * g⁻¹ ^ n) * (derivative (X * g) * g⁻¹)) := by ring
          _ = X ^ n * (derivative (X * g) * g⁻¹) := by rw [hcancel, one_mul]
      rw [heq, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff]
      simp [h, Derivation.leibniz, mul_inv_cancel₀ hg]
    rw [hdiag, mul_one]
  · intro m hm hne
    have hlt : m < n := by have := Finset.mem_range.mp hm; omega
    have hoff : coeff n (h ^ m * derivative h * g⁻¹ ^ (n + 1)) = 0 := by
      have heq : h ^ m * derivative h * g⁻¹ ^ (n + 1) =
          X ^ m * (derivative h * g⁻¹ ^ (n - m + 1)) := by
        dsimp only [h]
        rw [mul_pow, show n + 1 = m + (n - m + 1) by omega, pow_add]
        have hcancel : g ^ m * g⁻¹ ^ m = 1 := by
          rw [← mul_pow, PowerSeries.mul_inv_cancel g hg, one_pow]
        calc X ^ m * g ^ m * derivative (X * g) * (g⁻¹ ^ m * g⁻¹ ^ (n - m + 1))
            = X ^ m * ((g ^ m * g⁻¹ ^ m) * (derivative (X * g) * g⁻¹ ^ (n - m + 1))) := by
              ring
          _ = X ^ m * (derivative (X * g) * g⁻¹ ^ (n - m + 1)) := by rw [hcancel, one_mul]
      rw [heq, coeff_X_pow_mul', ite_eq_left hlt.le]
      exact coeff_residue_eq_zero hg (by omega)
    rw [hoff, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

/-! ### Part 2: Helpers for `trinomialCoefficient_eq_coeff_sqrt` and Theorem 6 -/

private theorem eq_of_sq_eq_of_constantCoeff {p q : PowerSeries ℚ}
    (h : p ^ 2 = q ^ 2) (h₀ : constantCoeff p = constantCoeff q) (hq : constantCoeff q ≠ 0) :
    p = q := by
  rcases eq_or_eq_neg_of_sq_eq_sq p q h with hpq | hpq
  · exact hpq
  · rw [hpq, map_neg, neg_eq_iff_add_eq_zero, ← two_mul, mul_eq_zero] at h₀
    exact (hq (h₀.resolve_left two_ne_zero)).elim

private theorem trinomialCoefficient_eq_zero_of_gt (d j : ℕ) (hj : 2 * d < j) :
    trinomialCoefficient d j = 0 := by
  let p : Polynomial ℕ := 1 + Polynomial.X + Polynomial.X ^ 2
  have hdeg : (p ^ d).natDegree ≤ 2 * d := by
    have h1 : p.natDegree ≤ 2 := by dsimp only [p]; compute_degree!
    exact (Polynomial.natDegree_pow_le_of_le d h1).trans (by omega)
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj)

/-- Palindromicity of trinomial coefficients:
`trinomialCoefficient d j = trinomialCoefficient d (2 * d - j)` for `j ≤ 2 * d`. -/
private theorem trinomialCoefficient_symm (d j : ℕ) (hj : j ≤ 2 * d) :
    trinomialCoefficient d j = trinomialCoefficient d (2 * d - j) := by
  have hstep (m k : ℕ) : trinomialCoefficient (m + 1) k =
      trinomialCoefficient m k + (if 1 ≤ k then trinomialCoefficient m (k - 1) else 0) +
        (if 2 ≤ k then trinomialCoefficient m (k - 2) else 0) := by
    change ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (m + 1)).coeff k = _
    rw [pow_succ, mul_add, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_add]
    congr 1
    · congr 1
      cases k with
      | zero => simp
      | succ k => simp [Polynomial.coeff_mul_X]; rfl
    · rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
      · simp
      · simp [Polynomial.coeff_mul_X_pow']
      · obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
        simp [Polynomial.coeff_mul_X_pow]; rfl
  induction d generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ m ih =>
    rw [hstep m j, hstep m (2 * (m + 1) - j)]
    have hA : trinomialCoefficient m j =
        if 2 ≤ 2 * (m + 1) - j then trinomialCoefficient m (2 * (m + 1) - j - 2) else 0 := by
      by_cases h : j ≤ 2 * m
      · rw [ite_eq_left (by omega), show 2 * (m + 1) - j - 2 = 2 * m - j by omega]
        exact ih j h
      · rw [ite_eq_right (by omega)]
        exact trinomialCoefficient_eq_zero_of_gt m j (by omega)
    have hB : (if 1 ≤ j then trinomialCoefficient m (j - 1) else 0) =
        if 1 ≤ 2 * (m + 1) - j then trinomialCoefficient m (2 * (m + 1) - j - 1) else 0 := by
      by_cases h1 : 1 ≤ j <;> by_cases h2 : 1 ≤ 2 * (m + 1) - j
      · rw [ite_eq_left h1, ite_eq_left h2, show 2 * (m + 1) - j - 1 = 2 * m - (j - 1) by omega]
        exact ih (j - 1) (by omega)
      · rw [ite_eq_left h1, ite_eq_right h2]
        exact trinomialCoefficient_eq_zero_of_gt m (j - 1) (by omega)
      · rw [ite_eq_right h1, ite_eq_left h2]
        exact (trinomialCoefficient_eq_zero_of_gt m (2 * (m + 1) - j - 1) (by omega)).symm
      · omega
    have hC : (if 2 ≤ j then trinomialCoefficient m (j - 2) else 0) =
        trinomialCoefficient m (2 * (m + 1) - j) := by
      by_cases h : 2 ≤ j
      · rw [ite_eq_left h, show 2 * (m + 1) - j = 2 * m - (j - 2) by omega]
        exact ih (j - 2) (by omega)
      · rw [ite_eq_right h]
        exact (trinomialCoefficient_eq_zero_of_gt m (2 * (m + 1) - j) (by omega)).symm
    rw [hA, hB, hC]
    ring

private theorem trinomialCoefficient_eq_coeff_powerSeries (d j : ℕ) :
    (trinomialCoefficient d j : ℚ) = coeff j ((1 + X + X ^ 2 : PowerSeries ℚ) ^ d) := by
  have h : (((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℚ) ^ d : Polynomial ℚ) :
      PowerSeries ℚ) = (1 + X + X ^ 2 : PowerSeries ℚ) ^ d := by simp
  rw [← h, Polynomial.coeff_coe]
  change (Nat.castRingHom ℚ)
    (((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ d).coeff j) = _
  rw [← Polynomial.coeff_map]
  simp

end TwoPascalTriangleComplete

open TwoPascalTriangleComplete in
/-- **Inversion of an implicit Riordan array sum.** Write $[t^m]F$ for the coefficient of $t^m$
in a power series $F$ and $F'$ for its formal derivative. Let $K$ be a field and let $f$,
$\psi$, $g$, $b$ be power series over $K$ with $f(0) \ne 0$, $\psi(0) \ne 0$ and $g(0) \ne 0$.
Put $h(t) = t\,g(t)$ and, for $m \in \mathbb{N}$, $a_m = [t^m]\,f(t)\,\psi(t)^m\,b(h(t))$. Then
for every $n \in \mathbb{N}$,

$$[t^n]\,b = \sum_{k=0}^{n} \left([t^{n-k}]\,
\frac{(\psi - t\psi')\,h'}{f\,\psi^{k+1}\,g^{n+1}}\right) a_k.$$

The paper writes the factor $1/g^{n+1}$ as $t^{n+1}/h(t)^{n+1}$ and does not state the
hypothesis $f(0) \ne 0$, which $1/f$ needs.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Theorem 47 (`jis-2025-25.3.5-thm-47`). -/
public theorem implicit_riordan_sum_inverse {K : Type*} [Field K]
    (f ψ g b : PowerSeries K) (hf : constantCoeff f ≠ 0) (hψ : constantCoeff ψ ≠ 0)
    (hg : constantCoeff g ≠ 0) (n : ℕ) :
    let h := X * g
    let a : ℕ → K := fun m => coeff m (f * ψ ^ m * b.subst h)
    coeff n b = ∑ k ∈ Finset.range (n + 1),
      coeff (n - k) ((ψ - X * derivative ψ) * derivative h * (f * ψ ^ (k + 1))⁻¹ *
        g⁻¹ ^ (n + 1)) * a k := by
  intro h a
  let C_ser : PowerSeries K := mk a
  let u : PowerSeries K := X * ψ⁻¹
  have hψinv : constantCoeff ψ⁻¹ ≠ 0 := by
    have h1 := congrArg constantCoeff (PowerSeries.mul_inv_cancel ψ hψ)
    rw [map_mul, map_one] at h1
    exact right_ne_zero_of_mul_eq_one h1
  have hψinv_inv : (ψ⁻¹)⁻¹ = ψ := by
    symm
    apply (eq_inv_iff_mul_eq_one hψinv).2
    exact PowerSeries.mul_inv_cancel ψ hψ
  have hu0 : constantCoeff u = 0 := by simp [u]
  -- By Lagrange-Bürmann for `u = X * ψ⁻¹`,
  -- `C_ser.subst u * (ψ - X * ψ') * ψ⁻¹ = f * b.subst h`.
  have hCu : C_ser.subst u * (ψ - X * derivative ψ) * ψ⁻¹ = f * b.subst h := by
    have hcoeff_eq : ∀ m : ℕ,
        coeff m
          ((C_ser.subst u * (ψ - X * derivative ψ) * ψ⁻¹ - f * b.subst h) * ψ ^ m) = 0 := by
      intro m
      rw [sub_mul, map_sub]
      have hlag := coeff_eq_coeff_subst_lagrange hψinv C_ser m
      rw [hψinv_inv, derivative_X_mul_inv hψ] at hlag
      have hLHS : C_ser.subst u * ((ψ - X * derivative ψ) * ψ⁻¹ ^ 2) * ψ ^ (m + 1) =
          C_ser.subst u * (ψ - X * derivative ψ) * ψ⁻¹ * ψ ^ m := by
        rw [pow_two, pow_succ]
        have hc : ψ⁻¹ * ψ = 1 := PowerSeries.inv_mul_cancel ψ hψ
        calc C_ser.subst u * ((ψ - X * derivative ψ) * (ψ⁻¹ * ψ⁻¹)) * (ψ ^ m * ψ)
            = C_ser.subst u * (ψ - X * derivative ψ) * ψ⁻¹ * (ψ⁻¹ * ψ) * ψ ^ m := by
              ring
          _ = C_ser.subst u * (ψ - X * derivative ψ) * ψ⁻¹ * ψ ^ m := by rw [hc, mul_one]
      rw [hLHS] at hlag
      have hCm : coeff m C_ser = coeff m (f * b.subst h * ψ ^ m) := by
        simp only [C_ser, coeff_mk, a]
        congr 1; ring
      rw [← hlag, hCm, sub_self]
    have hzero : C_ser.subst u * (ψ - X * derivative ψ) * ψ⁻¹ - f * b.subst h = 0 := by
      ext m
      rw [map_zero]
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        have hm := hcoeff_eq m
        rw [coeff_mul] at hm
        have hmem : (m, 0) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (add_zero m)
        rw [← Finset.add_sum_erase _ _ hmem] at hm
        have hrest : ∑ x ∈ (Finset.antidiagonal m).erase (m, 0),
            coeff x.1 (C_ser.subst u * (ψ - X * derivative ψ) * ψ⁻¹ - f * b.subst h) *
              coeff x.2 (ψ ^ m) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hne : x ≠ (m, 0) := (Finset.mem_erase.mp hx).1
          have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
          have hx1 : x.1 < m := by
            by_contra hge
            exact hne (Prod.ext (by omega) (by omega))
          rw [ih x.1 hx1, zero_mul]
        rw [hrest, add_zero, coeff_zero_eq_constantCoeff, map_pow] at hm
        exact (mul_eq_zero.mp hm).resolve_right (pow_ne_zero m hψ)
    exact sub_eq_zero.mp hzero
  -- Rewrite the RHS using `riordan_array_sum_eq_coeff_subst` and finish with Lagrange–Bürmann.
  let d_ser : PowerSeries K :=
    (ψ - X * derivative ψ) * derivative h * f⁻¹ * ψ⁻¹ * g⁻¹ ^ (n + 1)
  have hterm : ∀ k ∈ Finset.range (n + 1),
      coeff (n - k) ((ψ - X * derivative ψ) * derivative h * (f * ψ ^ (k + 1))⁻¹ *
          g⁻¹ ^ (n + 1)) * a k =
        coeff n (d_ser * u ^ k) * coeff k C_ser := by
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hinv_prod : (f * ψ ^ (k + 1))⁻¹ = f⁻¹ * ψ⁻¹ * ψ⁻¹ ^ k := by
      have hne : constantCoeff (f * ψ ^ (k + 1)) ≠ 0 := by
        rw [map_mul, map_pow]; exact mul_ne_zero hf (pow_ne_zero _ hψ)
      symm
      apply (eq_inv_iff_mul_eq_one hne).2
      rw [pow_succ']
      have h1 : f⁻¹ * f = 1 := PowerSeries.inv_mul_cancel f hf
      have h2 : ψ⁻¹ * ψ = 1 := PowerSeries.inv_mul_cancel ψ hψ
      have h3 : ψ⁻¹ ^ k * ψ ^ k = 1 := by rw [← mul_pow, h2, one_pow]
      calc (f⁻¹ * ψ⁻¹ * ψ⁻¹ ^ k) * (f * (ψ * ψ ^ k))
          = (f⁻¹ * f) * (ψ⁻¹ * ψ) * (ψ⁻¹ ^ k * ψ ^ k) := by ring
        _ = 1 := by rw [h1, h2, h3, mul_one, mul_one]
    have hdu : d_ser * u ^ k = X ^ k * ((ψ - X * derivative ψ) * derivative h *
        (f * ψ ^ (k + 1))⁻¹ * g⁻¹ ^ (n + 1)) := by
      dsimp only [d_ser, u]
      rw [mul_pow, hinv_prod]
      ring
    rw [hdu, coeff_X_pow_mul', ite_eq_left hkn]
    simp [C_ser]
  rw [Finset.sum_congr rfl hterm, riordan_array_sum_eq_coeff_subst d_ser u C_ser hu0 n]
  have hprod : d_ser * C_ser.subst u = b.subst h * derivative h * g⁻¹ ^ (n + 1) := by
    have h1 : d_ser * C_ser.subst u =
        derivative h * g⁻¹ ^ (n + 1) * f⁻¹ *
          (C_ser.subst u * (ψ - X * derivative ψ) * ψ⁻¹) := by
      dsimp only [d_ser]; ring
    rw [h1, hCu]
    have hf1 : f⁻¹ * f = 1 := PowerSeries.inv_mul_cancel f hf
    calc derivative h * g⁻¹ ^ (n + 1) * f⁻¹ * (f * b.subst h)
        = (f⁻¹ * f) * (b.subst h * derivative h * g⁻¹ ^ (n + 1)) := by ring
      _ = b.subst h * derivative h * g⁻¹ ^ (n + 1) := by rw [hf1, one_mul]
  rw [hprod]
  exact coeff_eq_coeff_subst_lagrange hg b n

open TwoPascalTriangleComplete in
/-- **Trinomial coefficients along lines from a square-root series.** Write
$\binom{n}{k}_2$ for the trinomial coefficient, the coefficient of $x^k$ in $(1+x+x^2)^n$, and
$[t^m]\,F$ for the coefficient of $t^m$ in a formal power series $F$ over $\mathbb{Q}$. Let $S$
be a power series over $\mathbb{Q}$ with $S^2 = 1 - 2t - 3t^2$ and $S(0) = 1$. For natural
numbers $n, a, b, k$ with $2a \le b$,
$2^{(b-a)k} \binom{n+ak}{n+bk}_2 = [t^{n+bk}]\, S^{-1} (1 - t - S)^{(b-a)k}$.

Equivalently $\binom{n+ak}{n+bk}_2 = [t^n]\, S^{-1}
\left((1 - t - S)^{b-a} / (2^{b-a} t^b)\right)^k$, the paper's form, which allows integers
$a$ and $b$.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Theorem 38 (`jis-2025-25.3.5-thm-38`). -/
public theorem trinomialCoefficient_eq_coeff_sqrt (n a b k : ℕ) (hab : 2 * a ≤ b)
    (S : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hS0 : constantCoeff S = 1) :
    2 ^ ((b - a) * k) * (trinomialCoefficient (n + a * k) (n + b * k) : ℚ) =
      coeff (n + b * k) (S⁻¹ * (1 - X - S) ^ ((b - a) * k)) := by
  let m := n + b * k
  let r := (b - a) * k
  have hrm : r ≤ m := by
    have : b - a ≤ b := Nat.sub_le b a
    have : (b - a) * k ≤ b * k := Nat.mul_le_mul_right k this
    omega
  have hmr : m - r = n + a * k := by
    have hab' : a ≤ b := by omega
    have : (b - a) * k + a * k = b * k := by rw [← add_mul, Nat.sub_add_cancel hab']
    omega
  let P : PowerSeries ℚ := 1 + X + X ^ 2
  have hP0 : constantCoeff P = 1 := by simp [P]
  have hPne : constantCoeff P ≠ 0 := by simp [hP0]
  have hPinv0 : constantCoeff P⁻¹ ≠ 0 := by
    have h1 := congrArg constantCoeff (PowerSeries.mul_inv_cancel P hPne)
    rw [map_mul, map_one] at h1
    exact right_ne_zero_of_mul_eq_one h1
  have hPinv_inv : (P⁻¹)⁻¹ = P := by
    symm
    apply (eq_inv_iff_mul_eq_one hPinv0).2
    exact PowerSeries.mul_inv_cancel P hPne
  let u : PowerSeries ℚ := X * P⁻¹
  have hu0 : constantCoeff u = 0 := by simp [u]
  have hu' := HasSubst.of_constantCoeff_zero' hu0
  have hSu : S.subst u = (1 - X ^ 2) * P⁻¹ := by
    apply eq_of_sq_eq_of_constantCoeff
    · have h1 : (S.subst u) ^ 2 = 1 - 2 * u - 3 * u ^ 2 := by
        rw [← subst_pow hu', hS]
        simp only [← coe_substAlgHom hu', map_sub, map_one, map_mul, map_ofNat, map_pow,
          substAlgHom_X]
      rw [h1]
      apply mul_right_cancel₀ (show P ^ 2 ≠ 0 by
        intro h; have := congrArg constantCoeff h; simp [hP0] at this)
      have hPP : P⁻¹ * P = 1 := PowerSeries.inv_mul_cancel P hPne
      have hP2 : P⁻¹ ^ 2 * P ^ 2 = 1 := by rw [← mul_pow, hPP, one_pow]
      calc (1 - 2 * u - 3 * u ^ 2) * P ^ 2
          = P ^ 2 - 2 * X * (P⁻¹ * P) * P - 3 * X ^ 2 * (P⁻¹ ^ 2 * P ^ 2) := by
            dsimp only [u]; rw [mul_pow]; ring
        _ = P ^ 2 - 2 * X * P - 3 * X ^ 2 := by rw [hPP, hP2, mul_one, mul_one]
        _ = (1 - X ^ 2) ^ 2 := by dsimp only [P]; ring
        _ = ((1 - X ^ 2) * P⁻¹) ^ 2 * P ^ 2 := by rw [mul_pow, mul_assoc, hP2, mul_one]
    · simp [constantCoeff_subst_zero hu0, hS0, hP0]
    · simp [hP0]
  have h1XS : (1 - X - S).subst u = 2 * X ^ 2 * P⁻¹ := by
    have h1 : (1 - X - S).subst u = 1 - u - S.subst u := by
      simp only [← coe_substAlgHom hu', map_sub, map_one, substAlgHom_X]
    rw [h1, hSu]
    have hPP : P * P⁻¹ = 1 := PowerSeries.mul_inv_cancel P hPne
    calc 1 - u - (1 - X ^ 2) * P⁻¹
        = (P - X - (1 - X ^ 2)) * P⁻¹ := by
          dsimp only [u]; symm; rw [sub_mul, sub_mul, hPP]
      _ = 2 * X ^ 2 * P⁻¹ := by dsimp only [P]; ring
  have hdu : derivative u = (1 - X ^ 2) * P⁻¹ ^ 2 := by
    rw [derivative_X_mul_inv hPne]
    have hdP : derivative P = 1 + 2 * X := by
      dsimp only [P]
      rw [map_add, map_add, derivative_one, derivative_X, derivative_X_sq]
      simp [map_ofNat]
    rw [hdP]
    dsimp only [P]
    ring
  have hSinv_du : (S⁻¹).subst u * derivative u = P⁻¹ := by
    have hSne : constantCoeff S ≠ 0 := by simp [hS0]
    rw [subst_inv_of_constantCoeff_ne_zero hu0 hSne, hSu, hdu]
    have h1Xne : constantCoeff (1 - X ^ 2 : PowerSeries ℚ) ≠ 0 := by simp
    have hinv : ((1 - X ^ 2) * P⁻¹)⁻¹ = (1 - X ^ 2)⁻¹ * P := by
      symm
      apply (eq_inv_iff_mul_eq_one (by rw [map_mul]; exact mul_ne_zero h1Xne hPinv0)).2
      calc (1 - X ^ 2)⁻¹ * P * ((1 - X ^ 2) * P⁻¹)
          = ((1 - X ^ 2)⁻¹ * (1 - X ^ 2)) * (P * P⁻¹) := by ring
        _ = 1 := by rw [PowerSeries.inv_mul_cancel _ h1Xne, PowerSeries.mul_inv_cancel P hPne,
            mul_one]
    rw [hinv]
    have h1 : (1 - X ^ 2 : PowerSeries ℚ)⁻¹ * (1 - X ^ 2 : PowerSeries ℚ) = 1 :=
      PowerSeries.inv_mul_cancel (1 - X ^ 2 : PowerSeries ℚ) h1Xne
    have h2 : P * P⁻¹ = 1 := PowerSeries.mul_inv_cancel P hPne
    calc (1 - X ^ 2)⁻¹ * P * ((1 - X ^ 2) * P⁻¹ ^ 2)
        = ((1 - X ^ 2)⁻¹ * (1 - X ^ 2)) * (P * P⁻¹) * P⁻¹ := by rw [pow_two]; ring
      _ = P⁻¹ := by rw [h1, h2, one_mul, one_mul]
  -- Apply Lagrange–Bürmann to `S⁻¹ * (1 - X - S) ^ r` with `u = X * P⁻¹`.
  have hlag := coeff_eq_coeff_subst_lagrange hPinv0 (S⁻¹ * (1 - X - S) ^ r) m
  rw [hPinv_inv, subst_mul hu', subst_pow hu', h1XS] at hlag
  have hsimp : (S⁻¹).subst u * (2 * X ^ 2 * P⁻¹) ^ r * derivative u * P ^ (m + 1) =
      C (2 ^ r : ℚ) * (X ^ (2 * r) * P ^ (m - r)) := by
    rw [mul_pow, mul_pow, ← pow_mul, show C (2 ^ r : ℚ) = (2 : PowerSeries ℚ) ^ r by
      rw [map_pow, map_ofNat]]
    have hPcancel : P⁻¹ * P⁻¹ ^ r * P ^ (m + 1) = P ^ (m - r) := by
      have h1 : P⁻¹ * P⁻¹ ^ r = P⁻¹ ^ (r + 1) := (pow_succ' P⁻¹ r).symm
      rw [h1, show m + 1 = (r + 1) + (m - r) by omega, pow_add P (r + 1), ← mul_assoc,
        ← mul_pow, PowerSeries.inv_mul_cancel P hPne, one_pow, one_mul]
    calc (S⁻¹).subst u * (2 ^ r * X ^ (2 * r) * P⁻¹ ^ r) * derivative u * P ^ (m + 1)
        = 2 ^ r * X ^ (2 * r) * (((S⁻¹).subst u * derivative u) * P⁻¹ ^ r * P ^ (m + 1)) := by
          ring
      _ = 2 ^ r * X ^ (2 * r) * (P⁻¹ * P⁻¹ ^ r * P ^ (m + 1)) := by rw [hSinv_du]
      _ = 2 ^ r * (X ^ (2 * r) * P ^ (m - r)) := by rw [hPcancel]; ring
  change 2 ^ r * (trinomialCoefficient (n + a * k) m : ℚ) = coeff m (S⁻¹ * (1 - X - S) ^ r)
  rw [hlag, hsimp, coeff_C_mul, coeff_X_pow_mul']
  by_cases h2r : 2 * r ≤ m
  · rw [ite_eq_left h2r, ← trinomialCoefficient_eq_coeff_powerSeries, hmr]
    congr 1
    have hsym := trinomialCoefficient_symm (n + a * k) (m - 2 * r) (by omega)
    rw [show 2 * (n + a * k) - (m - 2 * r) = m by omega] at hsym
    exact_mod_cast hsym.symm
  · rw [ite_eq_right h2r, mul_zero]
    rw [trinomialCoefficient_eq_zero_of_gt (n + a * k) m (by omega), Nat.cast_zero, mul_zero]

open TwoPascalTriangleComplete in
/-- **Trinomial coefficients from an algebraic Riordan array.** Write $\binom{n}{k}_2$ for the
trinomial coefficient, the coefficient of $x^k$ in $(1+x+x^2)^n$, and $[t^m]\,F$ for the
coefficient of $t^m$ in a formal power series $F$ over $\mathbb{Q}$. Let $S$ and $Q$ be power
series over $\mathbb{Q}$ with $S^2 = 4 - 3t^2$, $S(0) = 2$, $2Q^2 = 2 - t^2 - tS$ and $Q(0) = 1$,
and put
$$\alpha = \frac{-2\,(2Q + t^2 S - t)}{Q\,(3t^4 + 2tS - t^2 - 4)}, \qquad
\beta = \frac{t\,(t + S)}{2\,(1 - t^2)}.$$
Then $\binom{n}{k}_2 = [t^{2n}]\,\alpha\,\beta^k$ for all natural numbers $n$ and $k$.

In the paper $S = \sqrt{4 - 3t^2}$ and $\sqrt{2}\,Q = \sqrt{2 - t^2 - t\sqrt{4 - 3t^2}}$; since
$\sqrt{8 - 6t^2} = \sqrt{2}\,S$, the factors $\sqrt{2}$ in its formula for $\alpha$ cancel.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Theorem 6 (`jis-2025-25.3.5-thm-6`). -/
public theorem trinomialCoefficient_eq_coeff_alpha_mul_beta_pow (S Q : PowerSeries ℚ)
    (hS : S ^ 2 = 4 - 3 * X ^ 2) (hS0 : constantCoeff S = 2)
    (hQ : 2 * Q ^ 2 = 2 - X ^ 2 - X * S) (hQ0 : constantCoeff Q = 1) (n k : ℕ) :
    let α := -2 * (2 * Q + X ^ 2 * S - X) * (Q * (3 * X ^ 4 + 2 * X * S - X ^ 2 - 4))⁻¹
    let β := X * (X + S) * (2 * (1 - X ^ 2))⁻¹
    (trinomialCoefficient n k : ℚ) = coeff (2 * n) (α * β ^ k) := by
  intro α β
  -- Construct `R = √(1 - X + X^2)` with `constantCoeff R = 1` via `binomialSeries`.
  let P : PowerSeries ℚ := 1 - X + X ^ 2
  have hsub0 : constantCoeff (X ^ 2 - X : PowerSeries ℚ) = 0 := by simp
  have hsub' := HasSubst.of_constantCoeff_zero' hsub0
  let R : PowerSeries ℚ := (binomialSeries ℚ (1 / 2 : ℚ)).subst (X ^ 2 - X)
  have hR : R ^ 2 = P := by
    rw [pow_two, ← subst_mul hsub', ← binomialSeries_add]
    rw [show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num, binomialSeries_nat, pow_one]
    simp only [← coe_substAlgHom hsub', map_add, map_one, substAlgHom_X, P]
    ring
  have hR0 : constantCoeff R = 1 := by
    rw [constantCoeff_subst_zero hsub0, binomialSeries_constantCoeff]
  have hRne_c : constantCoeff R ≠ 0 := by simp [hR0]
  have hRne : R ≠ 0 := fun h => by rw [h, map_zero] at hR0; exact zero_ne_one hR0
  have hRinv0 : constantCoeff R⁻¹ ≠ 0 := by
    have h1 := congrArg constantCoeff (PowerSeries.mul_inv_cancel R hRne_c)
    rw [map_mul, map_one] at h1
    exact right_ne_zero_of_mul_eq_one h1
  have hRinv_inv : (R⁻¹)⁻¹ = R := by
    symm
    apply (eq_inv_iff_mul_eq_one hRinv0).2
    exact PowerSeries.mul_inv_cancel R hRne_c
  let u : PowerSeries ℚ := X * R⁻¹
  have hu0 : constantCoeff u = 0 := by simp [u]
  have hu' := HasSubst.of_constantCoeff_zero' hu0
  have huR : u * R = X := by
    dsimp only [u]; rw [mul_assoc, PowerSeries.inv_mul_cancel R hRne_c, mul_one]
  let s : PowerSeries ℚ := S.subst u
  let q : PowerSeries ℚ := Q.subst u
  have hs : s ^ 2 = 4 - 3 * u ^ 2 := by
    dsimp only [s]; rw [← subst_pow hu', hS]
    simp only [← coe_substAlgHom hu', map_sub, map_ofNat, map_mul, map_pow, substAlgHom_X]
  have hq : 2 * q ^ 2 = 2 - u ^ 2 - u * s := by
    have h := congrArg (PowerSeries.subst u) hQ
    simp only [← coe_substAlgHom hu', map_sub, map_mul, map_ofNat, map_pow, substAlgHom_X] at h
    simpa only [← coe_substAlgHom hu', q, s] using h
  have hsR : s * R = 2 - X := by
    apply eq_of_sq_eq_of_constantCoeff
    · calc (s * R) ^ 2 = s ^ 2 * R ^ 2 := by ring
        _ = 4 * R ^ 2 - 3 * (u * R) ^ 2 := by rw [hs, mul_pow]; ring
        _ = (2 - X) ^ 2 := by rw [hR, huR]; dsimp only [P]; ring
    · simp [s, hR0, constantCoeff_subst_zero hu0, hS0, map_ofNat]
    · norm_num [map_ofNat]
  have hqR : q * R = 1 - X := by
    apply eq_of_sq_eq_of_constantCoeff
    · have htwo : (2 : PowerSeries ℚ) ≠ 0 := fun h => by
        have h' := congrArg (constantCoeff (R := ℚ)) h
        norm_num [map_ofNat] at h'
      apply mul_left_cancel₀ htwo
      calc 2 * (q * R) ^ 2 = (2 * q ^ 2) * R ^ 2 := by ring
        _ = 2 * R ^ 2 - (u * R) ^ 2 - (u * R) * (s * R) := by rw [hq]; ring
        _ = 2 * (1 - X) ^ 2 := by rw [hR, huR, hsR]; dsimp only [P]; ring
    · simp [q, hR0, constantCoeff_subst_zero hu0, hQ0]
    · simp
  have hβu : β.subst u = X * (1 - X)⁻¹ := by
    have hden : constantCoeff (2 * (1 - X ^ 2) : PowerSeries ℚ) ≠ 0 := by norm_num [map_ofNat]
    have hden' : constantCoeff (2 * (1 - u ^ 2)) ≠ 0 := by norm_num [map_ofNat, hu0]
    have hβform : β.subst u = u * (u + s) * (2 * (1 - u ^ 2))⁻¹ := by
      dsimp only [β, s]
      rw [subst_mul hu', subst_inv_of_constantCoeff_ne_zero hu0 hden]
      simp only [← coe_substAlgHom hu', map_add, map_mul, map_sub, map_pow, map_one, map_ofNat,
        substAlgHom_X]
    rw [hβform, eq_comm, eq_mul_inv_iff_mul_eq hden']
    apply mul_right_cancel₀ (pow_ne_zero 2 hRne)
    have hfactor : 2 * (1 - u ^ 2) * R ^ 2 = 2 * (1 - X) := by
      calc 2 * (1 - u ^ 2) * R ^ 2 = 2 * (R ^ 2 - (u * R) ^ 2) := by ring
        _ = 2 * (1 - X) := by rw [hR, huR]; dsimp only [P]; ring
    calc X * (1 - X)⁻¹ * (2 * (1 - u ^ 2)) * R ^ 2
        = 2 * X * ((1 - X)⁻¹ * (1 - X)) := by rw [mul_assoc (X * (1 - X)⁻¹), hfactor]; ring
      _ = 2 * X := by rw [PowerSeries.inv_mul_cancel _ (by simp), mul_one]
      _ = u * (u + s) * R ^ 2 := by
        calc 2 * X = (u * R) * (u * R + s * R) := by rw [huR, hsR]; ring
          _ = u * (u + s) * R ^ 2 := by ring
  let N : PowerSeries ℚ := -2 * (2 * q + u ^ 2 * s - u)
  let D : PowerSeries ℚ := q * (3 * u ^ 4 + 2 * u * s - u ^ 2 - 4)
  have hαform : α.subst u = N * D⁻¹ := by
    have hden : constantCoeff (Q * (3 * X ^ 4 + 2 * X * S - X ^ 2 - 4)) ≠ 0 := by
      norm_num [hQ0, map_ofNat]
    dsimp only [α, N, D, q, s]
    rw [subst_mul hu', subst_inv_of_constantCoeff_ne_zero hu0 hden]
    simp only [← coe_substAlgHom hu', map_add, map_mul, map_sub, map_pow, map_neg, map_ofNat,
      substAlgHom_X]
  have hαu : (2 - X) * (2 * P)⁻¹ * α.subst u = (1 - X)⁻¹ := by
    have hidentity : (2 - X) * (1 - X) * N = (2 * P) * D := by
      have hN : N * R ^ 3 = -2 * (2 * (1 - X) * P + X ^ 2 * (2 - X) - X * P) := by
        calc N * R ^ 3 = -2 * (2 * (q * R) * R ^ 2 + (u * R) ^ 2 * (s * R) - (u * R) * R ^ 2) := by
              dsimp [N]; ring
          _ = _ := by rw [hqR, huR, hsR, hR]
      have hD : D * R ^ 5 =
          (1 - X) * (3 * X ^ 4 + 2 * X * (2 - X) * P - X ^ 2 * P - 4 * P ^ 2) := by
        calc D * R ^ 5 = (q * R) * (3 * (u * R) ^ 4 + 2 * (u * R) * (s * R) * R ^ 2 -
              (u * R) ^ 2 * R ^ 2 - 4 * (R ^ 2) ^ 2) := by dsimp [D]; ring
          _ = _ := by rw [hqR, huR, hsR, hR]
      apply mul_right_cancel₀ (pow_ne_zero 5 hRne)
      calc (2 - X) * (1 - X) * N * R ^ 5 = (2 - X) * (1 - X) * (N * R ^ 3) * R ^ 2 := by ring
        _ = (2 * P) * (D * R ^ 5) := by rw [hN, hD, hR]; dsimp [P]; ring
        _ = (2 * P) * D * R ^ 5 := by ring
    have hP2 : constantCoeff (2 * P) ≠ 0 := by norm_num [P, map_ofNat]
    have hD0 : constantCoeff D ≠ 0 := by
      have hq₀ : constantCoeff q = 1 := by simp [q, constantCoeff_subst_zero hu0, hQ0]
      norm_num [D, hq₀, hu0, map_ofNat]
    rw [hαform, eq_inv_iff_mul_eq_one (by simp)]
    calc (2 - X) * (2 * P)⁻¹ * (N * D⁻¹) * (1 - X)
        = ((2 - X) * (1 - X) * N) * ((2 * P)⁻¹ * D⁻¹) := by ring
      _ = ((2 * P)⁻¹ * (2 * P)) * (D⁻¹ * D) := by rw [hidentity]; ring
      _ = 1 := by rw [PowerSeries.inv_mul_cancel _ hP2, PowerSeries.inv_mul_cancel _ hD0, mul_one]
  -- Compute `derivative u * R ^ (2 * n + 1) = P ^ n * (2 - X) * (2 * P)⁻¹`.
  have hdu : derivative u * R ^ (2 * n + 1) = P ^ n * ((2 - X) * (2 * P)⁻¹) := by
    have hdR : 2 * R * derivative R = -1 + 2 * X := by
      have h1 := congrArg derivative hR
      rw [derivative_pow] at h1
      have h2 : derivative P = -1 + 2 * X := by
        dsimp only [P]
        rw [map_add, map_sub, derivative_one, derivative_X, derivative_X_sq]
        simp [map_ofNat]
      rw [h2] at h1
      simpa [nsmul_eq_mul] using h1
    have h2u : 2 * P * derivative u = (2 - X) * R⁻¹ := by
      rw [derivative_X_mul_inv hRne_c]
      have hRR : R * R⁻¹ = 1 := PowerSeries.mul_inv_cancel R hRne_c
      have hRinv2 : P * R⁻¹ ^ 2 = 1 := by rw [← hR, ← mul_pow, hRR, one_pow]
      calc 2 * P * ((R - X * derivative R) * R⁻¹ ^ 2)
          = (2 * R ^ 2 - X * (2 * R * derivative R)) * R⁻¹ * (P * R⁻¹ ^ 2) := by
            rw [pow_two]
            calc 2 * P * ((R - X * derivative R) * (R⁻¹ * R⁻¹))
                = (2 * (R * R) - X * (2 * R * derivative R)) * R⁻¹ *
                    (P * (R⁻¹ * R⁻¹)) := by
                  have h1 : 2 * R * (R * R⁻¹) = 2 * R := by rw [hRR, mul_one]
                  calc 2 * P * ((R - X * derivative R) * (R⁻¹ * R⁻¹))
                      = (2 * R - 2 * X * derivative R) * (P * (R⁻¹ * R⁻¹)) := by ring
                    _ = (2 * R * (R * R⁻¹) - 2 * X * derivative R * (R * R⁻¹)) *
                        (P * (R⁻¹ * R⁻¹)) := by rw [hRR, mul_one, mul_one]
                    _ = _ := by ring
              _ = _ := by rw [pow_two]
        _ = (2 * P - X * (-1 + 2 * X)) * R⁻¹ := by rw [hR, hdR, hRinv2, mul_one]
        _ = (2 - X) * R⁻¹ := by dsimp only [P]; ring
    have hP2 : constantCoeff (2 * P) ≠ 0 := by norm_num [P, map_ofNat]
    have hdu1 : derivative u = (2 - X) * (2 * P)⁻¹ * R⁻¹ := by
      have h := congrArg (fun x => (2 * P)⁻¹ * x) h2u
      rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hP2, one_mul] at h
      rw [h]; ring
    rw [hdu1, pow_succ, pow_mul, hR]
    have hRR : R⁻¹ * R = 1 := PowerSeries.inv_mul_cancel R hRne_c
    calc (2 - X) * (2 * P)⁻¹ * R⁻¹ * (P ^ n * R)
        = P ^ n * ((2 - X) * (2 * P)⁻¹) * (R⁻¹ * R) := by ring
      _ = P ^ n * ((2 - X) * (2 * P)⁻¹) := by rw [hRR, mul_one]
  -- Finish by Lagrange–Bürmann and `trinomialCoefficient_eq_coeff`.
  have hlag := coeff_eq_coeff_subst_lagrange hRinv0 (α * β ^ k) (2 * n)
  rw [hRinv_inv, subst_mul hu', subst_pow hu', hβu] at hlag
  rw [hlag, show α.subst u * (X * (1 - X)⁻¹) ^ k * derivative u * R ^ (2 * n + 1) =
      α.subst u * (derivative u * R ^ (2 * n + 1)) * (X * (1 - X)⁻¹) ^ k by ring, hdu]
  rw [show α.subst u * (P ^ n * ((2 - X) * (2 * P)⁻¹)) * (X * (1 - X)⁻¹) ^ k =
      P ^ n * ((2 - X) * (2 * P)⁻¹ * α.subst u) * (X * (1 - X)⁻¹) ^ k by ring, hαu]
  exact trinomialCoefficient_eq_coeff n k

end

end MetaMathlibExt
