/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Ring

@[expose] public section

-- Author: @toskua, Meta Muse

namespace MetaMathlibExt

section
/-! # Hermite corollary of Lagrange inversion
-/

private lemma hli_constF (φ F : PowerSeries ℂ)
    (hφ : PowerSeries.coeff 0 φ ≠ 0)
    (hF : F * φ = PowerSeries.X) :
    PowerSeries.constantCoeff F = 0 := by
  have h := congrArg PowerSeries.constantCoeff hF
  rw [map_mul, PowerSeries.constantCoeff_X] at h
  rcases mul_eq_zero.mp h with h0 | h0
  · exact h0
  · exfalso; apply hφ; rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact h0

-- δ-lemma: PowerSeries.coeff r (v^(r+1) * (PowerSeries.X*u)') = δ_{r,0}, where v = u⁻¹
private lemma hli_delta (u : PowerSeries ℂ) (hu : PowerSeries.constantCoeff u ≠ 0) (r : ℕ) :
    PowerSeries.coeff r ((u⁻¹ ^ (r + 1)) * PowerSeries.derivative (PowerSeries.X * u)) =
      if r = 0 then 1 else 0 := by
  have hvr : u⁻¹ ^ (r + 1) * u = u⁻¹ ^ r := by
    rw [pow_succ, mul_assoc, PowerSeries.inv_mul_cancel _ hu, mul_one]
  rw [PowerSeries.derivative.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul,
    mul_one, add_comm _ u, mul_add, hvr, mul_left_comm _ PowerSeries.X, map_add]
  cases r with
  | zero => rw [PowerSeries.coeff_zero_X_mul, add_zero, pow_zero, PowerSeries.coeff_one]
  | succ s =>
    rw [PowerSeries.coeff_succ_X_mul, ite_eq_right (Nat.succ_ne_zero s)]
    -- Compare the coefficient of degree s in the two formulas for (v^(s+1))'.
    have hc := PowerSeries.coeff_derivative (u⁻¹ ^ (s + 1)) s
    have hC : ((s + 1 : ℕ) : PowerSeries ℂ) = PowerSeries.C ((s + 1 : ℕ) : ℂ) :=
      (map_natCast _ _).symm
    rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, mul_assoc, hC,
      PowerSeries.coeff_C_mul, Nat.cast_add, Nat.cast_one, mul_comm] at hc
    have heq := mul_right_cancel₀ (show (s : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero s) hc
    rw [← heq, PowerSeries.derivative_inv', neg_mul, mul_neg, ← mul_assoc, ← pow_add,
      map_neg, neg_add_cancel]

-- inner δ computation
private lemma hli_inner (ψ Φ : PowerSeries ℂ) (hψeq : ψ = PowerSeries.X * Φ)
    (hΦ0 : PowerSeries.constantCoeff Φ ≠ 0) (d N : ℕ) :
    PowerSeries.coeff N ((Φ⁻¹ ^ (N + 1)) * ψ ^ d * PowerSeries.derivative ψ) =
      if d = N then 1 else 0 := by
  rw [(congrArg (· ^ d) hψeq).trans (mul_pow _ _ _)]
  have hrew : (Φ⁻¹ ^ (N + 1)) * (PowerSeries.X ^ d * Φ ^ d) * PowerSeries.derivative ψ
      = PowerSeries.X ^ d * ((Φ⁻¹ ^ (N + 1) * Φ ^ d) * PowerSeries.derivative ψ) := by ring
  rw [hrew, PowerSeries.coeff_X_pow_mul']
  by_cases h : d ≤ N
  · have hexp : Φ⁻¹ ^ (N + 1) * Φ ^ d = Φ⁻¹ ^ (N - d + 1) := by
      rw [← pow_sub_mul_pow Φ⁻¹ (h.trans (Nat.le_succ N)), mul_assoc,
        pow_mul_pow_eq_one d (PowerSeries.inv_mul_cancel _ hΦ0), mul_one, Nat.succ_sub h]
    rw [ite_eq_left h, hexp, hψeq, hli_delta Φ hΦ0]
    simp only [show N - d = 0 ↔ d = N by omega]
  · rw [ite_eq_right h, ite_eq_right (show d ≠ N by omega)]

-- finite expansion of PowerSeries.subst coeffs
private lemma hli_B (ψ S : PowerSeries ℂ)
    (hψ : PowerSeries.HasSubst ψ) (hψ0 : PowerSeries.constantCoeff ψ = 0)
    (b N : ℕ) (hb : b ≤ N) :
    PowerSeries.coeff b (PowerSeries.subst ψ S)
      = ∑ d ∈ Finset.range (N + 1), PowerSeries.coeff d S * PowerSeries.coeff b (ψ ^ d) := by
  rw [PowerSeries.coeff_subst' hψ S b]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro d hd
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra! h
  apply hd
  have hbd : b < d := lt_of_le_of_lt hb h
  exact mul_eq_zero_of_right _ (PowerSeries.coeff_of_lt_order b
    ((ENat.natCast_lt_natCast.mpr hbd).trans_le
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hψ0)))

/-- Coefficient of a product `f * g`, when every coefficient of `g` up to `n` is a fixed finite
linear combination `∑ d ∈ s, c d * coeff k (T d)`: the same combination holds for `f * g`. -/
private lemma hli_coeff_mul_sum {f g : PowerSeries ℂ} {c : ℕ → ℂ} {T : ℕ → PowerSeries ℂ}
    {s : Finset ℕ} {n : ℕ}
    (h : ∀ k ≤ n, PowerSeries.coeff k g = ∑ d ∈ s, c d * PowerSeries.coeff k (T d)) :
    PowerSeries.coeff n (f * g) = ∑ d ∈ s, c d * PowerSeries.coeff n (f * T d) := by
  trans ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
    ∑ d ∈ s, c d * (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 (T d))
  · rw [PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [h p.2 (by omega), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.mul_sum, ← PowerSeries.coeff_mul]

-- Group both fixed factors before expanding the substitution.
private lemma hli_M (ψ S : PowerSeries ℂ)
    (hψ : PowerSeries.HasSubst ψ) (hψ0 : PowerSeries.constantCoeff ψ = 0)
    (A : PowerSeries ℂ) (N : ℕ) :
    PowerSeries.coeff N (A * (PowerSeries.subst ψ S * PowerSeries.derivative ψ))
      = ∑ d ∈ Finset.range (N + 1),
        PowerSeries.coeff d S * PowerSeries.coeff N (A * ψ ^ d * PowerSeries.derivative ψ) := by
  rw [← mul_assoc, mul_right_comm, hli_coeff_mul_sum fun k hk => hli_B ψ S hψ hψ0 k N hk]
  simp only [mul_right_comm A (PowerSeries.derivative ψ)]

-- level identity
private lemma hli_level (g φ ψ Φ : PowerSeries ℂ)
    (hψ : PowerSeries.HasSubst ψ) (hψ0 : PowerSeries.constantCoeff ψ = 0)
    (hΦ : Φ = PowerSeries.subst ψ φ) (hψeq : ψ = PowerSeries.X * Φ)
    (hΦ0 : PowerSeries.constantCoeff Φ ≠ 0) (N : ℕ) :
    PowerSeries.coeff N (PowerSeries.mk fun n => PowerSeries.coeff n (g * φ ^ n))
      = PowerSeries.coeff N (PowerSeries.subst ψ g * (PowerSeries.derivative ψ * Φ⁻¹)) := by
  have hM : (Φ⁻¹ ^ (N + 1)) * PowerSeries.subst ψ (g * φ ^ N) * PowerSeries.derivative ψ
      = PowerSeries.subst ψ g * (PowerSeries.derivative ψ * Φ⁻¹) := by
    rw [PowerSeries.subst_mul hψ, PowerSeries.subst_pow hψ, ← hΦ, pow_succ',
      mul_mul_mul_comm, pow_mul_pow_eq_one N (PowerSeries.inv_mul_cancel _ hΦ0), mul_one]
    ring
  rw [PowerSeries.coeff_mk, ← hM, mul_assoc, hli_M ψ _ hψ hψ0]
  simp only [hli_inner ψ Φ hψeq hΦ0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self N))]

/--
**Hermite's form of Lagrange inversion as a series identity.** Let $\varphi$, $g$, $F$ and $\psi$
be formal power series over $\mathbb{C}$, write $F'$ for the formal derivative of $F$, and write
$h(k)$ for the substitution of a power series $k$ into a power series $h$. Suppose that $\varphi$
has nonzero constant term, that $F\varphi = X$, and that $\psi$ is a two-sided compositional
inverse of $F$, that is, $F(\psi) = X$ and $\psi(F) = X$. Let $H = \sum_{n \ge 0} c_n X^n$,
where $c_n$ is the coefficient of $X^n$ in $g\varphi^n$. Then

$$X\, g(\psi) = H\, \psi\, F'(\psi).$$

The source states this, with $F = X/\varphi$, as $X\, g(\psi) / (\psi\, F'(\psi)) = H$; the
form here is cleared of denominators.

Proves `Wanted` entry `hermite_lagrange_inversion`.

Source: Bakir Farhi, "Some Applications of the Lagrange Inversion Formula
for the k-Fibonacci Numbers," Journal of Integer Sequences 27 (2024),
Article 24.1.1, Corollary (Hermite, label t-her), lines 205–210,
https://cs.uwaterloo.ca/journals/JIS/VOL27/Farhi/farhi35.tex
-/
theorem hermite_lagrange_inversion
    (φ g F ψ : PowerSeries ℂ)
    (hφ : PowerSeries.coeff 0 φ ≠ 0)
    (hF : F * φ = PowerSeries.X)
    (hpsi1 : PowerSeries.subst ψ F = PowerSeries.X)
    (hpsi2 : PowerSeries.subst F ψ = PowerSeries.X) :
    PowerSeries.X * PowerSeries.subst ψ g =
      (PowerSeries.mk (fun n : ℕ => PowerSeries.coeff n (g * φ ^ n)) :
        PowerSeries ℂ) * ψ *
        PowerSeries.subst ψ (PowerSeries.derivative F) := by
  have hφ0 : PowerSeries.constantCoeff φ ≠ 0 := by
    intro hc
    apply hφ
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
  have hF0 : PowerSeries.constantCoeff F = 0 := hli_constF φ F hφ hF
  have hψ0 : PowerSeries.constantCoeff ψ = 0 := by
    simpa only [hpsi2, ← PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_X,
      Algebra.algebraMap_self, RingHom.id_apply] using
      (PowerSeries.constantCoeff_subst_of_constantCoeff_zero hF0 ψ).symm
  have hψ : PowerSeries.HasSubst ψ := PowerSeries.HasSubst.of_constantCoeff_zero' hψ0
  have hψeq : ψ = PowerSeries.X * PowerSeries.subst ψ φ := by
    simpa only [PowerSeries.subst_mul hψ, hpsi1, PowerSeries.subst_X hψ] using
      (congrArg (PowerSeries.subst ψ) hF).symm
  have hΦ0 : PowerSeries.constantCoeff (PowerSeries.subst ψ φ) ≠ 0 := by
    have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hψ0 φ
    rw [Algebra.algebraMap_self, RingHom.id_apply] at h
    rw [PowerSeries.constantCoeff_eq, h]
    exact hφ0
  have hDpsi := congrArg PowerSeries.derivative hpsi1
  rw [PowerSeries.derivative_subst hψ, PowerSeries.derivative_X] at hDpsi
  have hH := PowerSeries.ext (hli_level g φ ψ _ hψ hψ0 rfl hψeq hΦ0)
  rw [hH]
  calc
    _ = PowerSeries.X * PowerSeries.subst ψ g *
        (PowerSeries.subst ψ (PowerSeries.derivative F) * PowerSeries.derivative ψ) *
        ((PowerSeries.subst ψ φ)⁻¹ * PowerSeries.subst ψ φ) := by
      rw [hDpsi, PowerSeries.inv_mul_cancel _ hΦ0, mul_one, mul_one]
    _ = _ := by
      conv_rhs => lhs; rhs; rw [hψeq]
      ring

end

end MetaMathlibExt
