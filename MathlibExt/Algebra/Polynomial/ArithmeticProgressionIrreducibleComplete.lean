/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionAuxiliaryRoot
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionIrreducibleArithProgPolyFloorLamPowEq
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionRootNorm

/-!
# Irreducibility results for arithmetic-progression polynomials

This file completes the formalization of Hiroaki Kakuma, *Irreducibility of Polynomials with
Coefficients in a Positive Arithmetic Progression*, INTEGERS 26 (2026), Article A92:

* `arithProgPoly_floor_lam_pow_eq_of_eight` (Proposition 5, second statement): exact floor at all
  exponents `1 ≤ p ≤ m - 1` when `m ^ 2 * d ^ 2 < 8 * a`.
* `arithProgPoly_irreducible` (Theorem 2): irreducibility of `A_m(x)` in `ℤ[X]` under
  `m ^ 2 * d ^ 2 < 8 * a`.
* `arithProgPoly_four_not_mul_quadratics` (Theorem 4): `A_4(x)` is never a product of two
  quadratics in `ℤ[X]`, proved via the resolvent cubic and Fermat infinite descent on
  `u ^ 4 + 50 * u ^ 2 * v ^ 2 + 125 * v ^ 4 = m ^ 2`.
* `arithProgPoly_two_reducible_iff` (Theorem 3): characterization and exact count `2 ^ (n - 1)` of
  positive integers `a` coprime to `d ≥ 2` for which `A_2(x)` is reducible in `ℤ[X]`, proved via
  factorization in the Eisenstein integers `ℤ[ω]`.
-/

open Polynomial

namespace MetaMathlibExt

/-- **Exact floors at powers of the auxiliary root (all exponents).** Let $m \ge 2$, let $a$, $d$
be positive integers with $m^2 d^2 < 8a$, and let $\lambda > 0$ be a real number with
$a \lambda^{m+2} + (a - d) \lambda^{m+1} - (a + (m + 1)d) \lambda - (a + md) = 0$. Then
$\lfloor a \lambda^p \rfloor = a + pd - 1$ for every integer $p$ with $1 \le p \le m - 1$.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Proposition 5, second statement
(`integers-2026-A92-prop-5`). -/
public theorem arithProgPoly_floor_lam_pow_eq_of_eight {m a d : ℕ} (hm : 2 ≤ m)
    (ha : 0 < a) (hd : 0 < d) (had : m ^ 2 * d ^ 2 < 8 * a) (lam : ℝ) (hlam : 0 < lam)
    (hG : (a : ℝ) * lam ^ (m + 2) + ((a : ℝ) - d) * lam ^ (m + 1) -
      ((a : ℝ) + (m + 1) * d) * lam - ((a : ℝ) + m * d) = 0) (p : ℕ) (hp1 : 1 ≤ p)
    (hpm : p ≤ m - 1) :
    ⌊(a : ℝ) * lam ^ p⌋ = (a : ℤ) + p * d - 1 := by
  have h4 : 4 * (p * (m - p)) ≤ m ^ 2 := by
    zify [show p ≤ m by omega]
    nlinarith [sq_nonneg ((m : ℤ) - 2 * p)]
  have hmul : 4 * (p * (m - p) * d ^ 2) ≤ m ^ 2 * d ^ 2 := by
    calc
      4 * (p * (m - p) * d ^ 2) = 4 * (p * (m - p)) * d ^ 2 := by ring
      _ ≤ m ^ 2 * d ^ 2 := Nat.mul_le_mul_right _ h4
  exact arithProgPoly_floor_lam_pow_eq hm ha hd p hp1 hpm (by omega) lam hlam hG

/-! ### Theorem 2: Irreducibility of `A_m(x)` when `m ^ 2 * d ^ 2 < 8 * a` -/

private theorem multiset_norm_prod_le_pow {lam : ℝ} (hlam : 0 ≤ lam) (s : Multiset ℂ)
    (h : ∀ z ∈ s, ‖z‖ ≤ lam) : ‖s.prod‖ ≤ lam ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    exact mul_le_mul (h z (Multiset.mem_cons_self _ _))
      (ih fun w hw ↦ h w (Multiset.mem_cons_of_mem hw))
      (norm_nonneg _) hlam

private theorem coeff_zero_abs_le_leadingCoeff_mul_pow {g : ℤ[X]} {lam : ℝ} (hlam : 0 < lam)
    (hg : g ≠ 0)
    (hroots : ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ lam) :
    (|g.coeff 0| : ℝ) ≤ (|g.leadingCoeff| : ℝ) * lam ^ g.natDegree := by
  let G : ℂ[X] := g.map (Int.castRingHom ℂ)
  have hGne : G ≠ 0 := by
    intro h0
    apply hg
    ext n
    have := congrArg (fun p : ℂ[X] ↦ p.coeff n) h0
    simpa [G] using this
  have hdegG : G.natDegree = g.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective g
  have hleadG : G.leadingCoeff = (g.leadingCoeff : ℂ) := by
    rw [leadingCoeff, leadingCoeff, hdegG, coeff_map, Int.coe_castRingHom]
  have hlead_ne : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hGne
  let M : ℂ[X] := C G.leadingCoeff⁻¹ * G
  have hMmonic : M.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlead_ne]
  have hMdeg : M.natDegree = g.natDegree := by
    rw [natDegree_C_mul (inv_ne_zero hlead_ne), hdegG]
  have hMsplits : M.Splits := IsAlgClosed.splits M
  have hM0 : M.coeff 0 = (-1) ^ M.natDegree * M.roots.prod :=
    hMsplits.coeff_zero_eq_prod_roots_of_monic hMmonic
  have hcard : M.roots.card = g.natDegree := by
    rw [hMsplits.natDegree_eq_card_roots.symm, hMdeg]
  have hprod_le : ‖M.roots.prod‖ ≤ lam ^ M.roots.card := by
    apply multiset_norm_prod_le_pow hlam.le
    intro z hz
    have hMz : M.eval z = 0 := (mem_roots hMmonic.ne_zero).mp hz
    have hGz : G.eval z = 0 := by
      simp only [M, eval_mul, eval_C] at hMz
      exact (mul_eq_zero.mp hMz).resolve_left (inv_ne_zero hlead_ne)
    apply hroots z
    simpa [G, aeval_def, eval₂_eq_eval_map] using hGz
  have hnormM0 : ‖M.coeff 0‖ ≤ lam ^ g.natDegree := by
    rw [hM0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← hcard]
    exact hprod_le
  have hG0 : ‖G.coeff 0‖ = ‖G.leadingCoeff‖ * ‖M.coeff 0‖ := by
    have : M.coeff 0 = G.leadingCoeff⁻¹ * G.coeff 0 := by simp [M]
    rw [this, norm_mul, norm_inv, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hlead_ne)]
  have h0eq : ‖G.coeff 0‖ = (|g.coeff 0| : ℝ) := by
    rw [show G.coeff 0 = (g.coeff 0 : ℂ) by simp [G], Complex.norm_intCast]
  have hleq : ‖G.leadingCoeff‖ = (|g.leadingCoeff| : ℝ) := by
    rw [hleadG, Complex.norm_intCast]
  rw [← h0eq, ← hleq, hG0]
  exact mul_le_mul_of_nonneg_left hnormM0 (norm_nonneg _)

/-- **Irreducibility of polynomials with coefficients in an arithmetic progression.** Let
$m \ge 2$ and let $a$, $d$ be coprime positive integers with $m^2 d^2 < 8a$. Then the polynomial
$a x^m + (a + d) x^{m-1} + \cdots + (a + (m - 1)d) x + (a + md)$ is irreducible in
$\mathbb{Z}[x]$.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Theorem 2
(`integers-2026-A92-thm-2`). -/
public theorem arithProgPoly_irreducible {m a d : ℕ} (hm : 2 ≤ m) (ha : 0 < a)
    (hd : 0 < d) (hcop : Nat.Coprime a d) (hbig : m ^ 2 * d ^ 2 < 8 * a) :
    Irreducible (∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)) := by
  let f : ℤ[X] := ∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)
  change Irreducible f
  have hcoeff (k : ℕ) (hk : k ≤ m) : f.coeff k = (a : ℤ) + (m - k : ℕ) * (d : ℤ) := by
    simp only [f, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (m - k)]
    · rw [ite_eq_left (by omega : k = m - (m - k))]
    · intro i hi hne
      have hi' : i ≤ m := Finset.mem_range_succ_iff.mp hi
      exact ite_eq_right (by omega)
    · intro hnot
      exact (hnot (Finset.mem_range_succ_iff.mpr (Nat.sub_le ..))).elim
  have hfdeg : f.natDegree = m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le m i)
    · rw [hcoeff m le_rfl, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      exact_mod_cast ha.ne'
  have hfne : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hfdeg
    omega
  have hflead : f.leadingCoeff = a := by
    rw [leadingCoeff, hfdeg, hcoeff m le_rfl, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
  have hf0 : f.coeff 0 = (a : ℤ) + m * d := by
    simpa only [Nat.sub_zero] using hcoeff 0 (Nat.zero_le m)
  have hprim : f.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro c hc
    have hdiv := (C_dvd_iff_dvd_coeff c f).mp hc
    have hca : c ∣ (a : ℤ) := by
      have hm0 := hdiv m
      rw [hcoeff m le_rfl, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at hm0
      exact hm0
    have hcad : c ∣ (a : ℤ) + (d : ℤ) := by
      have hm1 := hdiv (m - 1)
      have hsub : m - (m - 1) = 1 := by omega
      rw [hcoeff (m - 1) (Nat.sub_le ..), hsub, Nat.cast_one, one_mul] at hm1
      exact hm1
    exact hcop.isCoprime.isUnit_of_dvd' hca (by simpa using dvd_sub hcad hca)
  have hda : d ≤ a := by
    by_cases hd1 : d = 1
    · omega
    have hd2' : 2 ≤ d := by omega
    have hm4 : 4 ≤ m ^ 2 := by nlinarith only [hm]
    have h4d2 : 4 * d ^ 2 ≤ m ^ 2 * d ^ 2 := Nat.mul_le_mul_right _ hm4
    have hd2 : 2 * d ≤ d ^ 2 := by nlinarith only [hd2']
    omega
  obtain ⟨⟨lam, ⟨hlam, hG⟩, _⟩, _⟩ := arithProgPoly_eq3_existsUnique_pos hm hd hda
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun g h hgh ↦ ?_⟩
  have hgne : g ≠ 0 := fun h0 ↦ hfne (by simp [hgh, h0])
  have hhne : h ≠ 0 := fun h0 ↦ hfne (by simp [hgh, h0])
  by_contra hnot
  push Not at hnot
  obtain ⟨hgnu, hhnu⟩ := hnot
  have hdeg_sum : g.natDegree + h.natDegree = m := by
    rw [← natDegree_mul hgne hhne, ← hgh, hfdeg]
  have hp1 : 1 ≤ g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hdeg0] at hgh hgnu
    exact hgnu (isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hprim) _ ⟨h, hgh⟩))
  have hq1 : 1 ≤ h.natDegree := by
    by_contra h0
    have hdeg0 : h.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hdeg0] at hgh hhnu
    exact hhnu (isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hprim) _
      ⟨g, hgh.trans (mul_comm ..)⟩))
  let p := g.natDegree
  let q := h.natDegree
  have hpm : p ≤ m - 1 := by omega
  have hqm : q ≤ m - 1 := by omega
  have hlead_mul : |g.leadingCoeff| * |h.leadingCoeff| = (a : ℤ) := by
    rw [← abs_mul, ← leadingCoeff_mul, ← hgh, hflead, abs_of_pos (by exact_mod_cast ha)]
  have h0_mul : |g.coeff 0| * |h.coeff 0| = (a : ℤ) + m * d := by
    rw [← abs_mul, ← mul_coeff_zero, ← hgh, hf0,
      abs_of_pos (by positivity : (0 : ℤ) < (a : ℤ) + m * d)]
  have hroot_g : ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ lam := fun z hz ↦
    (arithProgPoly_root_norm_le hm hd hda lam hlam hG z (by
      change aeval z f = 0; rw [hgh, map_mul, hz, zero_mul])).1
  have hroot_h : ∀ z : ℂ, aeval z h = 0 → ‖z‖ ≤ lam := fun z hz ↦
    (arithProgPoly_root_norm_le hm hd hda lam hlam hG z (by
      change aeval z f = 0; rw [hgh, map_mul, hz, mul_zero])).1
  have hg_bound : (|g.coeff 0| : ℝ) ≤ (|g.leadingCoeff| : ℝ) * lam ^ p :=
    coeff_zero_abs_le_leadingCoeff_mul_pow hlam hgne hroot_g
  have hh_bound : (|h.coeff 0| : ℝ) ≤ (|h.leadingCoeff| : ℝ) * lam ^ q :=
    coeff_zero_abs_le_leadingCoeff_mul_pow hlam hhne hroot_h
  have hfl_p := arithProgPoly_floor_lam_pow_eq_of_eight hm ha hd hbig lam hlam hG p hp1 hpm
  have hfl_q := arithProgPoly_floor_lam_pow_eq_of_eight hm ha hd hbig lam hlam hG q hq1 hqm
  have hle_p : |h.leadingCoeff| * |g.coeff 0| ≤ (a : ℤ) + p * d - 1 := by
    rw [← hfl_p]
    apply Int.le_floor.mpr
    have hmul := mul_le_mul_of_nonneg_left hg_bound
      (show (0 : ℝ) ≤ (|h.leadingCoeff| : ℝ) by positivity)
    have hlm : (|h.leadingCoeff| : ℝ) * (|g.leadingCoeff| : ℝ) = a := by
      have : ((|g.leadingCoeff| * |h.leadingCoeff| : ℤ) : ℝ) = a := by exact_mod_cast hlead_mul
      push_cast at this
      linarith
    have hcast : ((|h.leadingCoeff| * |g.coeff 0| : ℤ) : ℝ) =
        (|h.leadingCoeff| : ℝ) * (|g.coeff 0| : ℝ) := by push_cast; rfl
    rw [hcast]
    calc
      (|h.leadingCoeff| : ℝ) * (|g.coeff 0| : ℝ)
          ≤ (|h.leadingCoeff| : ℝ) * ((|g.leadingCoeff| : ℝ) * lam ^ p) := hmul
      _ = ((|h.leadingCoeff| : ℝ) * (|g.leadingCoeff| : ℝ)) * lam ^ p := by ring
      _ = (a : ℝ) * lam ^ p := by rw [hlm]
  have hle_q : |g.leadingCoeff| * |h.coeff 0| ≤ (a : ℤ) + q * d - 1 := by
    rw [← hfl_q]
    apply Int.le_floor.mpr
    have hmul := mul_le_mul_of_nonneg_left hh_bound
      (show (0 : ℝ) ≤ (|g.leadingCoeff| : ℝ) by positivity)
    have hlm : (|g.leadingCoeff| : ℝ) * (|h.leadingCoeff| : ℝ) = a := by
      have : ((|g.leadingCoeff| * |h.leadingCoeff| : ℤ) : ℝ) = a := by exact_mod_cast hlead_mul
      push_cast at this
      linarith
    have hcast : ((|g.leadingCoeff| * |h.coeff 0| : ℤ) : ℝ) =
        (|g.leadingCoeff| : ℝ) * (|h.coeff 0| : ℝ) := by push_cast; rfl
    rw [hcast]
    calc
      (|g.leadingCoeff| : ℝ) * (|h.coeff 0| : ℝ)
          ≤ (|g.leadingCoeff| : ℝ) * ((|h.leadingCoeff| : ℝ) * lam ^ q) := hmul
      _ = ((|g.leadingCoeff| : ℝ) * (|h.leadingCoeff| : ℝ)) * lam ^ q := by ring
      _ = (a : ℝ) * lam ^ q := by rw [hlm]
  have hap_nn : (0 : ℤ) ≤ (a : ℤ) + p * d - 1 := by
    have : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have : (0 : ℤ) ≤ (p : ℤ) * d := by positivity
    linarith
  have hprod_le : (|h.leadingCoeff| * |g.coeff 0|) * (|g.leadingCoeff| * |h.coeff 0|) ≤
      ((a : ℤ) + p * d - 1) * ((a : ℤ) + q * d - 1) :=
    mul_le_mul hle_p hle_q (by positivity) hap_nn
  have hlhs : (|h.leadingCoeff| * |g.coeff 0|) * (|g.leadingCoeff| * |h.coeff 0|) =
      (a : ℤ) * ((a : ℤ) + m * d) := by
    calc
      _ = (|g.leadingCoeff| * |h.leadingCoeff|) * (|g.coeff 0| * |h.coeff 0|) := by ring
      _ = (a : ℤ) * ((a : ℤ) + m * d) := by rw [hlead_mul, h0_mul]
  have hpq : (p : ℤ) + q = m := by exact_mod_cast hdeg_sum
  have h4pq : 4 * (p : ℤ) * q * (d : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 * (d : ℤ) ^ 2 := by
    have : 4 * (p : ℤ) * q ≤ (m : ℤ) ^ 2 := by nlinarith [sq_nonneg ((p : ℤ) - q)]
    nlinarith [sq_nonneg (d : ℤ)]
  have hbigZ : (m : ℤ) ^ 2 * (d : ℤ) ^ 2 < 8 * (a : ℤ) := by exact_mod_cast hbig
  have hmd : (2 : ℤ) ≤ (m : ℤ) * d := by
    have hmZ : (2 : ℤ) ≤ m := by exact_mod_cast hm
    have hdZ : (1 : ℤ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hrhs : ((a : ℤ) + p * d - 1) * ((a : ℤ) + q * d - 1) =
      (a : ℤ) * ((a : ℤ) + m * d) + (p : ℤ) * q * (d : ℤ) ^ 2 - 2 * a - m * d + 1 := by
    linear_combination ((a : ℤ) * d - d) * hpq
  linarith

/-! ### Theorem 4: The arithmetic-progression quartic is not a product of two quadratics -/

private theorem coprime_mul_eq_125_pow_four {A B v : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hcop : Nat.Coprime A B) (hprod : A * B = 125 * v ^ 4) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a (5 * b) ∧ a * b = v ∧
      A + B = a ^ 4 + 125 * b ^ 4 := by
  have h5prime : Nat.Prime 5 := by decide
  have h5_dvd : 5 ∣ A ∨ 5 ∣ B :=
    h5prime.dvd_mul.mp (hprod ▸ dvd_mul_of_dvd_left (by decide : 5 ∣ 125) _)
  have extract (X Y : ℕ) (hX : 0 < X) (hY : 0 < Y) (hXY : Nat.Coprime X Y)
      (hmul : X * Y = 125 * v ^ 4) (h5X : 5 ∣ X) :
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a (5 * b) ∧ a * b = v ∧
        X = 125 * b ^ 4 ∧ Y = a ^ 4 := by
    have h5nY : ¬ 5 ∣ Y := fun h5Y ↦
      h5prime.not_dvd_one (hXY.gcd_eq_one ▸ Nat.dvd_gcd h5X h5Y)
    have h125_cop : Nat.Coprime 125 Y := by
      have : Nat.Coprime 5 Y := h5prime.coprime_iff_not_dvd.mpr h5nY
      simpa only [show (125 : ℕ) = 5 ^ 3 by norm_num] using this.pow_left 3
    have h125X : 125 ∣ X := h125_cop.dvd_of_dvd_mul_right (hmul ▸ dvd_mul_right 125 _)
    obtain ⟨X', rfl⟩ := h125X
    have hmul' : X' * Y = v ^ 4 := mul_left_cancel₀ (by decide : 125 ≠ 0) (by linarith [hmul])
    have hcop' : Nat.Coprime X' Y := hXY.coprime_dvd_left (dvd_mul_left X' 125)
    have hunit1 : IsUnit (gcd X' Y) := by
      change IsUnit (Nat.gcd X' Y)
      rw [hcop'.gcd_eq_one]
      exact isUnit_one
    have hunit2 : IsUnit (gcd Y X') := by
      change IsUnit (Nat.gcd Y X')
      rw [hcop'.symm.gcd_eq_one]
      exact isUnit_one
    obtain ⟨b, hb⟩ := exists_associated_pow_of_mul_eq_pow hunit1 hmul'
    obtain ⟨a, ha⟩ := exists_associated_pow_of_mul_eq_pow hunit2 (mul_comm X' Y ▸ hmul')
    rw [associated_iff_eq] at ha hb
    have ha0 : 0 < a := by
      by_contra h0
      simp [show a = 0 by omega] at ha
      omega
    have hb0 : 0 < b := by
      by_contra h0
      simp [show b = 0 by omega] at hb
      omega
    have habv : a * b = v := by
      have h4 : (a * b) ^ 4 = v ^ 4 := by rw [mul_pow, ha, hb, mul_comm, hmul']
      exact Nat.pow_left_injective (by norm_num : 4 ≠ 0) h4
    have hcop_ab : Nat.Coprime a b := by
      have : Nat.Coprime (a ^ 4) (b ^ 4) := by rw [ha, hb]; exact hcop'.symm
      exact (Nat.coprime_pow_left_iff (by norm_num) _ _).mp
        ((Nat.coprime_pow_right_iff (by norm_num) _ _).mp this)
    have hcop_a5 : Nat.Coprime a 5 := by
      have : Nat.Coprime (a ^ 4) 5 := by
        rw [ha]
        exact (h5prime.coprime_iff_not_dvd.mpr h5nY).symm
      exact (Nat.coprime_pow_left_iff (by norm_num) _ _).mp this
    exact ⟨a, b, ha0, hb0, hcop_a5.mul_right hcop_ab, habv, by rw [hb], ha.symm⟩
  rcases h5_dvd with h5A | h5B
  · obtain ⟨a, b, ha, hb, hcop', hab, rfl, rfl⟩ := extract A B hA hB hcop hprod h5A
    exact ⟨a, b, ha, hb, hcop', hab, add_comm ..⟩
  · obtain ⟨a, b, ha, hb, hcop', hab, rfl, rfl⟩ :=
      extract B A hB hA hcop.symm (mul_comm A B ▸ hprod) h5B
    exact ⟨a, b, ha, hb, hcop', hab, rfl⟩

private theorem no_quartic_descent :
    ∀ v : ℕ, 0 < v → ∀ u m : ℕ, 0 < u → Nat.Coprime u (5 * v) →
      u ^ 4 + 50 * u ^ 2 * v ^ 2 + 125 * v ^ 4 ≠ m ^ 2 := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro hv u m hu hcop heq
    have hcop_uv : Nat.Coprime u v := hcop.coprime_dvd_right (dvd_mul_left v 5)
    have hcop_u5 : Nat.Coprime u 5 := hcop.coprime_dvd_right (dvd_mul_right 5 v)
    have hu_odd : u % 2 = 1 := by
      by_contra hnot
      have hu2 : u % 2 = 0 := by omega
      have hv2 : v % 2 = 1 := by
        by_contra hv0
        have : 2 ∣ Nat.gcd u v := Nat.dvd_gcd (by omega) (by omega)
        rw [hcop_uv.gcd_eq_one] at this
        omega
      have hmod8 : (u ^ 4 + 50 * u ^ 2 * v ^ 2 + 125 * v ^ 4) % 8 = 5 := by
        obtain ⟨u', rfl⟩ := Nat.dvd_of_mod_eq_zero hu2
        have hv2_mod8 : v ^ 2 % 8 = 1 := by
          have : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
          rcases this with h | h | h | h <;> rw [Nat.pow_mod, h]
        have hv4_mod8 : v ^ 4 % 8 = 1 := by
          rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, Nat.pow_mod, hv2_mod8]
        have h1 : (2 * u') ^ 4 % 8 = 0 := by
          rw [show (2 * u') ^ 4 = 8 * (2 * u' ^ 4) by ring]; omega
        have h2 : (50 * (2 * u') ^ 2 * v ^ 2) % 8 = 0 := by
          rw [show 50 * (2 * u') ^ 2 * v ^ 2 = 8 * (25 * u' ^ 2 * v ^ 2) by ring]; omega
        omega
      have hm_mod8 : m ^ 2 % 8 = 0 ∨ m ^ 2 % 8 = 1 ∨ m ^ 2 % 8 = 4 := by
        have := Nat.mod_lt m (by decide : 0 < 8)
        rw [Nat.pow_mod]
        interval_cases m % 8 <;> decide
      omega
    have hm_lt : m < u ^ 2 + 25 * v ^ 2 := by
      have : m ^ 2 < (u ^ 2 + 25 * v ^ 2) ^ 2 := by nlinarith only [heq, pow_pos hv 4]
      nlinarith only [this]
    have hdiff_nat : (u ^ 2 + 25 * v ^ 2) ^ 2 = m ^ 2 + 500 * v ^ 4 := by
      nlinarith only [heq]
    have hpar : (u ^ 2 + 25 * v ^ 2) % 2 = m % 2 := by
      have hmod2 : (u ^ 2 + 25 * v ^ 2) ^ 2 % 2 = m ^ 2 % 2 := by
        rw [hdiff_nat]; omega
      have hsq_mod2 (n : ℕ) : n ^ 2 % 2 = n % 2 := by
        rw [Nat.pow_mod]
        have : n % 2 < 2 := Nat.mod_lt n (by decide)
        generalize n % 2 = r at this ⊢
        interval_cases r <;> decide
      rw [hsq_mod2, hsq_mod2] at hmod2
      exact hmod2
    let A := (u ^ 2 + 25 * v ^ 2 - m) / 2
    let B := (u ^ 2 + 25 * v ^ 2 + m) / 2
    have hA_pos : 0 < A := by dsimp [A]; omega
    have hB_pos : 0 < B := by dsimp [B]; omega
    have hAB_sum : A + B = u ^ 2 + 25 * v ^ 2 := by dsimp [A, B]; omega
    have hAB_prod : A * B = 125 * v ^ 4 := by
      have h2A : 2 * A = u ^ 2 + 25 * v ^ 2 - m := by dsimp [A]; omega
      have h2B : 2 * B = u ^ 2 + 25 * v ^ 2 + m := by dsimp [B]; omega
      have h4 : (2 * A) * (2 * B) = 500 * v ^ 4 := by
        have hsub : (u ^ 2 + 25 * v ^ 2 - m) * (u ^ 2 + 25 * v ^ 2 + m) + m ^ 2 =
            (u ^ 2 + 25 * v ^ 2) ^ 2 := by
          zify [hm_lt.le]; ring
        rw [h2A, h2B]
        linarith only [hsub, hdiff_nat]
      have h4' : 4 * (A * B) = 4 * (125 * v ^ 4) := by linarith only [h4]
      exact mul_left_cancel₀ (by decide : 4 ≠ 0) h4'
    have hAB_cop : Nat.Coprime A B := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpA : p ∣ A := hpg.trans (Nat.gcd_dvd_left A B)
      have hpB : p ∣ B := hpg.trans (Nat.gcd_dvd_right A B)
      have hp_sum : p ∣ u ^ 2 + 25 * v ^ 2 := hAB_sum ▸ dvd_add hpA hpB
      have hp_prod : p ∣ 125 * v ^ 4 := hAB_prod ▸ dvd_mul_of_dvd_left hpA B
      rcases hp.dvd_mul.mp hp_prod with hp125 | hpv4
      · have hp5 : p ∣ 5 := hp.dvd_of_dvd_pow (show p ∣ 5 ^ 3 by exact hp125)
        have hpeq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp5
        subst hpeq
        have h5u2 : 5 ∣ u ^ 2 :=
          (Nat.dvd_add_left (dvd_mul_of_dvd_left (by decide : 5 ∣ 25) _)).mp hp_sum
        exact hp.not_dvd_one (hcop_u5.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow h5u2) dvd_rfl)
      · have hpv : p ∣ v := hp.dvd_of_dvd_pow hpv4
        have hpu2 : p ∣ u ^ 2 := (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hpv (by decide))
          25)).mp hp_sum
        exact hp.not_dvd_one (hcop_uv.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpu2) hpv)
    obtain ⟨a1, b1, ha1, hb1, hcop1, hab1, hsum1⟩ :=
      coprime_mul_eq_125_pow_four hA_pos hB_pos hAB_cop hAB_prod
    have hu2_eq : (u : ℤ) ^ 2 = (a1 : ℤ) ^ 4 - 25 * (a1 : ℤ) ^ 2 * (b1 : ℤ) ^ 2 +
        125 * (b1 : ℤ) ^ 4 := by
      have h1 : (u : ℤ) ^ 2 + 25 * (v : ℤ) ^ 2 = (a1 : ℤ) ^ 4 + 125 * (b1 : ℤ) ^ 4 := by
        exact_mod_cast hAB_sum.symm.trans hsum1
      have h2 : (a1 : ℤ) * b1 = v := by exact_mod_cast hab1
      linear_combination h1 - 25 * ((v : ℤ) + a1 * b1) * (by linarith : (v : ℤ) - a1 * b1 = 0)
    by_cases hb1_even : b1 % 2 = 0
    · obtain ⟨b2, rfl⟩ := Nat.dvd_of_mod_eq_zero hb1_even
      have hb2_pos : 0 < b2 := by omega
      have hb2_lt : b2 < v := by
        have : 2 * b2 ≤ a1 * (2 * b2) := Nat.le_mul_of_pos_left _ ha1
        omega
      have hcop_a1b1 : Nat.Coprime a1 (2 * b2) := hcop1.coprime_dvd_right (dvd_mul_left _ 5)
      have hcop_a15 : Nat.Coprime a1 5 := hcop1.coprime_dvd_right (dvd_mul_right 5 _)
      have ha1_odd : a1 % 2 = 1 := by
        by_contra h0
        have : 2 ∣ Nat.gcd a1 (2 * b2) := Nat.dvd_gcd (by omega) (dvd_mul_right 2 b2)
        rw [hcop_a1b1.gcd_eq_one] at this
        omega
      have hdiff :
          ((a1 : ℤ) ^ 2 - 50 * (b2 : ℤ) ^ 2) ^ 2 - (u : ℤ) ^ 2 = 500 * (b2 : ℤ) ^ 4 := by
        push_cast at hu2_eq
        linear_combination -hu2_eq
      let X : ℕ := ((a1 : ℤ) ^ 2 - 50 * (b2 : ℤ) ^ 2).natAbs
      have hXsq : (X : ℤ) ^ 2 = ((a1 : ℤ) ^ 2 - 50 * (b2 : ℤ) ^ 2) ^ 2 := Int.natAbs_sq _
      have hX_gt : u < X := by
        have hpos : (0 : ℤ) < 500 * (b2 : ℤ) ^ 4 := by positivity
        have hsq : (u : ℤ) ^ 2 < (X : ℤ) ^ 2 := by linarith only [hXsq, hdiff, hpos]
        have hsqN : u ^ 2 < X ^ 2 := by exact_mod_cast hsq
        nlinarith only [hsqN]
      have hX_odd : X % 2 = 1 := by
        have h1 : ((a1 : ℤ) ^ 2 - 50 * (b2 : ℤ) ^ 2) % 2 = 1 := by
          have : (a1 : ℤ) % 2 = 1 := by exact_mod_cast ha1_odd
          have hsq : ((a1 : ℤ) ^ 2) % 2 = 1 := by rw [sq, Int.mul_emod, this]; norm_num
          omega
        have hXmod : (X : ℤ) % 2 = 1 := by
          dsimp [X]
          rcases Int.natAbs_eq ((a1 : ℤ) ^ 2 - 50 * (b2 : ℤ) ^ 2) with h | h <;> omega
        exact_mod_cast hXmod
      let C := (X - u) / 2
      let D := (X + u) / 2
      have hC_pos : 0 < C := by dsimp [C]; omega
      have hD_pos : 0 < D := by dsimp [D]; omega
      have hCD_sum : C + D = X := by dsimp [C, D]; omega
      have hCD_prod : C * D = 125 * b2 ^ 4 := by
        have h2C : 2 * C = X - u := by dsimp [C]; omega
        have h2D : 2 * D = X + u := by dsimp [D]; omega
        have h4 : ((2 * C : ℕ) : ℤ) * ((2 * D : ℕ) : ℤ) = 500 * (b2 : ℤ) ^ 4 := by
          rw [h2C, h2D]
          zify [hX_gt.le]
          linear_combination hdiff + hXsq
        have h4N : (2 * C) * (2 * D) = 500 * b2 ^ 4 := by exact_mod_cast h4
        have h4' : 4 * (C * D) = 4 * (125 * b2 ^ 4) := by linarith only [h4N]
        exact mul_left_cancel₀ (by decide : 4 ≠ 0) h4'
      have hCD_cop : Nat.Coprime C D := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
        have hpC : p ∣ C := hpg.trans (Nat.gcd_dvd_left C D)
        have hpD : p ∣ D := hpg.trans (Nat.gcd_dvd_right C D)
        have hpX : p ∣ X := hCD_sum ▸ dvd_add hpC hpD
        have hpXZ : (p : ℤ) ∣ (a1 : ℤ) ^ 2 - 50 * (b2 : ℤ) ^ 2 :=
          Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpX)
        have hp_prod : p ∣ 125 * b2 ^ 4 := hCD_prod ▸ dvd_mul_of_dvd_left hpC D
        rcases hp.dvd_mul.mp hp_prod with hp125 | hpb24
        · have hp5 : p ∣ 5 := hp.dvd_of_dvd_pow (show p ∣ 5 ^ 3 by exact hp125)
          have hpeq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp5
          subst hpeq
          have h5a1 : (5 : ℤ) ∣ (a1 : ℤ) ^ 2 := by
            have : (5 : ℤ) ∣ 50 * (b2 : ℤ) ^ 2 := dvd_mul_of_dvd_left (by decide) _
            simpa using dvd_add hpXZ this
          have h5a1N : 5 ∣ a1 ^ 2 := by exact_mod_cast h5a1
          exact hp.not_dvd_one
            (hcop_a15.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow h5a1N) dvd_rfl)
        · have hpb2 : p ∣ b2 := hp.dvd_of_dvd_pow hpb24
          have hpa1 : (p : ℤ) ∣ (a1 : ℤ) ^ 2 := by
            have : (p : ℤ) ∣ 50 * (b2 : ℤ) ^ 2 :=
              dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hpb2) (by decide)) 50
            simpa using dvd_add hpXZ this
          have hpa1N : p ∣ a1 ^ 2 := by exact_mod_cast hpa1
          exact hp.not_dvd_one (hcop_a1b1.gcd_eq_one ▸
            Nat.dvd_gcd (hp.dvd_of_dvd_pow hpa1N) (hpb2.trans (dvd_mul_left b2 2)))
      obtain ⟨c1, d1, hc1, hd1, hcop2, hcd2, hsum2⟩ :=
        coprime_mul_eq_125_pow_four hC_pos hD_pos hCD_cop hCD_prod
      have hX_eq : X = c1 ^ 4 + 125 * d1 ^ 4 := hCD_sum.symm.trans hsum2
      rcases Int.natAbs_eq ((a1 : ℤ) ^ 2 - 50 * (b2 : ℤ) ^ 2) with hpos | hneg
      · have hdesc : c1 ^ 4 + 50 * c1 ^ 2 * d1 ^ 2 + 125 * d1 ^ 4 = a1 ^ 2 := by
          have h1 :
              (a1 : ℤ) ^ 2 - 50 * (b2 : ℤ) ^ 2 = (c1 : ℤ) ^ 4 + 125 * (d1 : ℤ) ^ 4 := by
            have hXZ : (X : ℤ) = (c1 : ℤ) ^ 4 + 125 * (d1 : ℤ) ^ 4 := by exact_mod_cast hX_eq
            exact hpos.trans hXZ
          have h2 : (c1 : ℤ) * d1 = b2 := by exact_mod_cast hcd2
          have hZ : (c1 : ℤ) ^ 4 + 50 * (c1 : ℤ) ^ 2 * (d1 : ℤ) ^ 2 + 125 * (d1 : ℤ) ^ 4 =
              (a1 : ℤ) ^ 2 := by
            linear_combination -h1 - 50 * ((b2 : ℤ) + c1 * d1) *
              (by linarith only [h2] : (b2 : ℤ) - c1 * d1 = 0)
          exact_mod_cast hZ
        have hd1_lt : d1 < v := by
          have : d1 ≤ c1 * d1 := Nat.le_mul_of_pos_left _ hc1
          omega
        exact ih d1 hd1_lt hd1 c1 a1 hc1 hcop2 hdesc
      · have hneg_eq : (a1 : ℤ) ^ 2 + (c1 : ℤ) ^ 4 + 125 * (d1 : ℤ) ^ 4 =
            50 * (c1 : ℤ) ^ 2 * (d1 : ℤ) ^ 2 := by
          have h1 :
              (a1 : ℤ) ^ 2 - 50 * (b2 : ℤ) ^ 2 = -((c1 : ℤ) ^ 4 + 125 * (d1 : ℤ) ^ 4) := by
            have hXZ : (X : ℤ) = (c1 : ℤ) ^ 4 + 125 * (d1 : ℤ) ^ 4 := by exact_mod_cast hX_eq
            exact hneg.trans (congrArg Neg.neg hXZ)
          have h2 : (c1 : ℤ) * d1 = b2 := by exact_mod_cast hcd2
          linear_combination h1 + 50 * ((b2 : ℤ) + c1 * d1) *
            (by linarith only [h2] : (b2 : ℤ) - c1 * d1 = 0)
        have hnegN : a1 ^ 2 + c1 ^ 4 + 125 * d1 ^ 4 = 50 * c1 ^ 2 * d1 ^ 2 := by
          exact_mod_cast hneg_eq
        have hcop_cd : Nat.Coprime c1 d1 := hcop2.coprime_dvd_right (dvd_mul_left d1 5)
        have ha1_mod4 : a1 ^ 2 % 4 = 1 := by
          have : a1 % 4 = 1 ∨ a1 % 4 = 3 := by omega
          rcases this with h | h <;> rw [Nat.pow_mod, h]
        have hnot_both_even : ¬ (c1 % 2 = 0 ∧ d1 % 2 = 0) := by
          rintro ⟨hc, hd⟩
          have : 2 ∣ Nat.gcd c1 d1 := Nat.dvd_gcd (by omega) (by omega)
          rw [hcop_cd.gcd_eq_one] at this
          omega
        have hmod4_sq (n : ℕ) : (n % 2 = 0 → n ^ 2 % 4 = 0 ∧ n ^ 4 % 4 = 0) ∧
            (n % 2 = 1 → n ^ 2 % 4 = 1 ∧ n ^ 4 % 4 = 1) := by
          have := Nat.mod_lt n (by decide : 0 < 4)
          constructor <;> intro h <;> constructor <;> rw [Nat.pow_mod] <;>
            (have : n % 4 = 0 ∨ n % 4 = 2 ∨ n % 4 = 1 ∨ n % 4 = 3 := by omega) <;>
            rcases this with h4 | h4 | h4 | h4 <;> (try omega) <;> rw [h4]
        have hne4 : (a1 ^ 2 + c1 ^ 4 + 125 * d1 ^ 4) % 4 ≠ (50 * c1 ^ 2 * d1 ^ 2) % 4 := by
          by_cases hc : c1 % 2 = 0
          · have hd : d1 % 2 = 1 := by omega
            have ⟨hc2, hc4⟩ := (hmod4_sq c1).1 hc
            have ⟨hd2, hd4⟩ := (hmod4_sq d1).2 hd
            have hr : (50 * c1 ^ 2 * d1 ^ 2) % 4 = 0 := by
              rw [show 50 * c1 ^ 2 * d1 ^ 2 = 50 * d1 ^ 2 * c1 ^ 2 by ring, Nat.mul_mod, hc2]; simp
            omega
          · have hc' : c1 % 2 = 1 := by omega
            have ⟨hc2, hc4⟩ := (hmod4_sq c1).2 hc'
            by_cases hd : d1 % 2 = 0
            · have ⟨hd2, hd4⟩ := (hmod4_sq d1).1 hd
              have hr : (50 * c1 ^ 2 * d1 ^ 2) % 4 = 0 := by
                rw [Nat.mul_mod, hd2]; simp
              omega
            · have hd' : d1 % 2 = 1 := by omega
              have ⟨hd2, hd4⟩ := (hmod4_sq d1).2 hd'
              have hr : (50 * c1 ^ 2 * d1 ^ 2) % 4 = 2 := by
                rw [Nat.mul_mod, Nat.mul_mod 50, hc2, hd2]
              omega
        exact hne4 (congrArg (· % 4) hnegN)
    · -- `b1` is odd: then `a1` must be even (else mod 8 contradiction), and we still descend!
      have hb1_odd : b1 % 2 = 1 := by omega
      have hodd_sq_mod8 (n : ℕ) (hn : n % 2 = 1) : n ^ 2 % 8 = 1 ∧ n ^ 4 % 8 = 1 := by
        have h1 : n ^ 2 % 8 = 1 := by
          have : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
          rcases this with h | h | h | h <;> rw [Nat.pow_mod, h]
        have h2 : n ^ 4 % 8 = 1 := by
          rw [show n ^ 4 = (n ^ 2) ^ 2 by ring, Nat.pow_mod, h1]
        exact ⟨h1, h2⟩
      have ha1_even : a1 % 2 = 0 := by
        by_contra hodd_a
        have ha1_odd : a1 % 2 = 1 := by omega
        have hu8 : ((u : ℤ) ^ 2) % 8 = 1 := by exact_mod_cast (hodd_sq_mod8 u hu_odd).1
        have ha2_8 : ((a1 : ℤ) ^ 2) % 8 = 1 := by exact_mod_cast (hodd_sq_mod8 a1 ha1_odd).1
        have ha4_8 : ((a1 : ℤ) ^ 4) % 8 = 1 := by exact_mod_cast (hodd_sq_mod8 a1 ha1_odd).2
        have hb2_8 : ((b1 : ℤ) ^ 2) % 8 = 1 := by exact_mod_cast (hodd_sq_mod8 b1 hb1_odd).1
        have hb4_8 : ((b1 : ℤ) ^ 4) % 8 = 1 := by exact_mod_cast (hodd_sq_mod8 b1 hb1_odd).2
        have hprod8 : ((a1 : ℤ) ^ 2 * (b1 : ℤ) ^ 2) % 8 = 1 := by
          rw [Int.mul_emod, ha2_8, hb2_8]; norm_num
        have hcongr := congrArg (· % 8) hu2_eq
        rw [hu8, show (25 : ℤ) * (a1 : ℤ) ^ 2 * (b1 : ℤ) ^ 2 =
            25 * ((a1 : ℤ) ^ 2 * (b1 : ℤ) ^ 2) by ring,
          Int.add_emod, Int.sub_emod, Int.mul_emod 25, Int.mul_emod 125,
          ha4_8, hprod8, hb4_8] at hcongr
        norm_num at hcongr
      obtain ⟨a2, rfl⟩ := Nat.dvd_of_mod_eq_zero ha1_even
      have ha2_pos : 0 < a2 := by omega
      have hcop_a1b1 : Nat.Coprime (2 * a2) b1 := hcop1.coprime_dvd_right (dvd_mul_left _ 5)
      have hcop_a15 : Nat.Coprime (2 * a2) 5 := hcop1.coprime_dvd_right (dvd_mul_right 5 _)
      have hdiff : (8 * (a2 : ℤ) ^ 2 - 25 * (b1 : ℤ) ^ 2) ^ 2 - (2 * (u : ℤ)) ^ 2 =
          125 * (b1 : ℤ) ^ 4 := by
        push_cast at hu2_eq
        linear_combination -4 * hu2_eq
      let Y : ℕ := (8 * (a2 : ℤ) ^ 2 - 25 * (b1 : ℤ) ^ 2).natAbs
      have hYsq : (Y : ℤ) ^ 2 = (8 * (a2 : ℤ) ^ 2 - 25 * (b1 : ℤ) ^ 2) ^ 2 := Int.natAbs_sq _
      have hY_gt : 2 * u < Y := by
        have hpos : (0 : ℤ) < 125 * (b1 : ℤ) ^ 4 := by positivity
        have hsq : (2 * (u : ℤ)) ^ 2 < (Y : ℤ) ^ 2 := by linarith only [hYsq, hdiff, hpos]
        have hsqN : (2 * u) ^ 2 < Y ^ 2 := by exact_mod_cast hsq
        nlinarith only [hsqN]
      let C := Y - 2 * u
      let D := Y + 2 * u
      have hC_pos : 0 < C := by dsimp [C]; omega
      have hD_pos : 0 < D := by dsimp [D]; omega
      have hCD_sum : C + D = 2 * Y := by dsimp [C, D]; omega
      have hCD_prod : C * D = 125 * b1 ^ 4 := by
        have hZ : (C : ℤ) * (D : ℤ) = 125 * (b1 : ℤ) ^ 4 := by
          dsimp [C, D]
          zify [hY_gt.le]
          linear_combination hdiff + hYsq
        exact_mod_cast hZ
      have hCD_cop : Nat.Coprime C D := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
        have hpC : p ∣ C := hpg.trans (Nat.gcd_dvd_left C D)
        have hpD : p ∣ D := hpg.trans (Nat.gcd_dvd_right C D)
        have hp2Y : p ∣ 2 * Y := hCD_sum ▸ dvd_add hpC hpD
        have hp_prod : p ∣ 125 * b1 ^ 4 := hCD_prod ▸ dvd_mul_of_dvd_left hpC D
        have hp_ne2 : p ≠ 2 := by
          rintro rfl
          have hodd_prod : (125 * b1 ^ 4) % 2 = 1 := by
            have hb4 : b1 ^ 4 % 2 = 1 := by rw [Nat.pow_mod, hb1_odd]
            rw [Nat.mul_mod, hb4]
          obtain ⟨q, hq⟩ := hp_prod
          omega
        have hpY : p ∣ Y := (hp.dvd_mul.mp hp2Y).resolve_left fun h2 ↦
          hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
        have hpYZ : (p : ℤ) ∣ 8 * (a2 : ℤ) ^ 2 - 25 * (b1 : ℤ) ^ 2 :=
          Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpY)
        rcases hp.dvd_mul.mp hp_prod with hp125 | hpb14
        · have hp5 : p ∣ 5 := hp.dvd_of_dvd_pow (show p ∣ 5 ^ 3 by exact hp125)
          have hpeq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp5
          subst hpeq
          have h5a : (5 : ℤ) ∣ 8 * (a2 : ℤ) ^ 2 := by
            have : (5 : ℤ) ∣ 25 * (b1 : ℤ) ^ 2 := dvd_mul_of_dvd_left (by decide) _
            simpa using dvd_add hpYZ this
          have h5aN : 5 ∣ 8 * a2 ^ 2 := by exact_mod_cast h5a
          have h5a2 : 5 ∣ a2 := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h5aN).resolve_left (by decide))
          exact hp.not_dvd_one (hcop_a15.gcd_eq_one ▸
            Nat.dvd_gcd (h5a2.trans (dvd_mul_left a2 2)) dvd_rfl)
        · have hpb1 : p ∣ b1 := hp.dvd_of_dvd_pow hpb14
          have hpa : (p : ℤ) ∣ 8 * (a2 : ℤ) ^ 2 := by
            have : (p : ℤ) ∣ 25 * (b1 : ℤ) ^ 2 :=
              dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hpb1) (by decide)) 25
            simpa using dvd_add hpYZ this
          have hpaN : p ∣ 8 * a2 ^ 2 := by exact_mod_cast hpa
          have hpa2 : p ∣ a2 := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hpaN).resolve_left fun h8 ↦
            hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
              (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by exact h8))))
          exact hp.not_dvd_one (hcop_a1b1.gcd_eq_one ▸
            Nat.dvd_gcd (hpa2.trans (dvd_mul_left a2 2)) hpb1)
      obtain ⟨c1, d1, hc1, hd1, hcop2, hcd2, hsum2⟩ :=
        coprime_mul_eq_125_pow_four hC_pos hD_pos hCD_cop hCD_prod
      have h2Y_eq : 2 * Y = c1 ^ 4 + 125 * d1 ^ 4 := hCD_sum.symm.trans hsum2
      rcases Int.natAbs_eq (8 * (a2 : ℤ) ^ 2 - 25 * (b1 : ℤ) ^ 2) with hpos | hneg
      · have hdesc : c1 ^ 4 + 50 * c1 ^ 2 * d1 ^ 2 + 125 * d1 ^ 4 = (4 * a2) ^ 2 := by
          have h1 : 2 * (8 * (a2 : ℤ) ^ 2 - 25 * (b1 : ℤ) ^ 2) =
              (c1 : ℤ) ^ 4 + 125 * (d1 : ℤ) ^ 4 := by
            have hYZ : 2 * (Y : ℤ) = (c1 : ℤ) ^ 4 + 125 * (d1 : ℤ) ^ 4 := by
              exact_mod_cast h2Y_eq
            linarith only [hpos, hYZ]
          have h2 : (c1 : ℤ) * d1 = b1 := by exact_mod_cast hcd2
          have hZ : (c1 : ℤ) ^ 4 + 50 * (c1 : ℤ) ^ 2 * (d1 : ℤ) ^ 2 + 125 * (d1 : ℤ) ^ 4 =
              (4 * (a2 : ℤ)) ^ 2 := by
            linear_combination -h1 - 50 * ((b1 : ℤ) + c1 * d1) *
              (by linarith only [h2] : (b1 : ℤ) - c1 * d1 = 0)
          exact_mod_cast hZ
        have hd1_lt : d1 < v := by
          have h1 : d1 ≤ c1 * d1 := Nat.le_mul_of_pos_left _ hc1
          have h2 : b1 < (2 * a2) * b1 := by nlinarith only [ha2_pos, hb1]
          omega
        exact ih d1 hd1_lt hd1 c1 (4 * a2) hc1 hcop2 hdesc
      · have hneg_eq : 16 * (a2 : ℤ) ^ 2 + (c1 : ℤ) ^ 4 + 125 * (d1 : ℤ) ^ 4 =
            50 * (c1 : ℤ) ^ 2 * (d1 : ℤ) ^ 2 := by
          have h1 : 2 * (8 * (a2 : ℤ) ^ 2 - 25 * (b1 : ℤ) ^ 2) =
              -((c1 : ℤ) ^ 4 + 125 * (d1 : ℤ) ^ 4) := by
            have hYZ : 2 * (Y : ℤ) = (c1 : ℤ) ^ 4 + 125 * (d1 : ℤ) ^ 4 := by
              exact_mod_cast h2Y_eq
            linarith only [hneg, hYZ]
          have h2 : (c1 : ℤ) * d1 = b1 := by exact_mod_cast hcd2
          linear_combination h1 + 50 * ((b1 : ℤ) + c1 * d1) *
            (by linarith only [h2] : (b1 : ℤ) - c1 * d1 = 0)
        have hnegN : 16 * a2 ^ 2 + c1 ^ 4 + 125 * d1 ^ 4 = 50 * c1 ^ 2 * d1 ^ 2 := by
          exact_mod_cast hneg_eq
        have hc1_odd : c1 % 2 = 1 := by
          have h := congrArg (· % 2) hcd2
          rw [hb1_odd, Nat.mul_mod] at h
          by_contra hc
          have hc0 : c1 % 2 = 0 := by omega
          simp [hc0] at h
        have hd1_odd : d1 % 2 = 1 := by
          have h := congrArg (· % 2) hcd2
          rw [hb1_odd, Nat.mul_mod] at h
          by_contra hd'
          have hd0 : d1 % 2 = 0 := by omega
          simp [hd0] at h
        have ⟨hc2, hc4⟩ := hodd_sq_mod8 c1 hc1_odd
        have ⟨hd2, hd4⟩ := hodd_sq_mod8 d1 hd1_odd
        have hmod8_r : (50 * c1 ^ 2 * d1 ^ 2) % 8 = 2 := by
          rw [Nat.mul_mod, Nat.mul_mod 50, hc2, hd2]
        have hmod8_l : (16 * a2 ^ 2 + c1 ^ 4 + 125 * d1 ^ 4) % 8 = 6 := by
          rw [Nat.add_mod, Nat.add_mod (16 * a2 ^ 2), Nat.mul_mod 16, Nat.mul_mod 125, hc4, hd4]
          norm_num
        have hcongr := congrArg (· % 8) hnegN
        rw [hmod8_l, hmod8_r] at hcongr
        exact absurd hcongr (by decide)

/-- **The arithmetic-progression quartic is not a product of two quadratics.** Let $a$, $d$ be
coprime integers with $0 < d \le a$. Then the polynomial
$a x^4 + (a + d) x^3 + (a + 2d) x^2 + (a + 3d) x + (a + 4d)$ is not the product of two
polynomials of degree $2$ in $\mathbb{Z}[x]$.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Theorem 4
(`integers-2026-A92-thm-4`). -/
public theorem arithProgPoly_four_not_mul_quadratics {a d : ℕ} (hd : 0 < d) (had : d ≤ a)
    (hcop : Nat.Coprime a d) :
    ¬ ∃ g h : ℤ[X], g.natDegree = 2 ∧ h.natDegree = 2 ∧
      ∑ i ∈ Finset.range 5, C ((a : ℤ) + i * d) * X ^ (4 - i) = g * h := by
  have _ := had
  have _ := hcop
  rintro ⟨g, h, hg, hh, heq⟩
  let b2 := g.coeff 2
  let b1 := g.coeff 1
  let b0 := g.coeff 0
  let c2 := h.coeff 2
  let c1 := h.coeff 1
  let c0 := h.coeff 0
  have hg_gt (k : ℕ) (hk : 2 < k) : g.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hh_gt (k : ℕ) (hk : 2 < k) : h.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hsum_coeff (k : ℕ) (hk : k ≤ 4) :
      (∑ i ∈ Finset.range 5, C ((a : ℤ) + i * d) * X ^ (4 - i)).coeff k =
        (a : ℤ) + (4 - k : ℕ) * (d : ℤ) := by
    simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (4 - k)]
    · rw [ite_eq_left (by omega : k = 4 - (4 - k))]
    · intro i hi hne
      have hi' : i ≤ 4 := Finset.mem_range_succ_iff.mp hi
      exact ite_eq_right (by omega)
    · intro hnot
      exact (hnot (Finset.mem_range_succ_iff.mpr (Nat.sub_le ..))).elim
  have hcoeff4 : b2 * c2 = a := by
    have := congrArg (fun p : ℤ[X] ↦ p.coeff 4) heq
    rw [hsum_coeff 4 le_rfl, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
    simp [Finset.sum_range_succ, hg_gt, hh_gt] at this
    dsimp [b2, c2]; exact this.symm
  have hcoeff3 : b2 * c1 + b1 * c2 = (a : ℤ) + d := by
    have := congrArg (fun p : ℤ[X] ↦ p.coeff 3) heq
    rw [hsum_coeff 3 (by decide), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
    simp [Finset.sum_range_succ, hg_gt, hh_gt] at this
    dsimp [b2, b1, c2, c1]; linarith
  have hcoeff2 : b2 * c0 + b1 * c1 + b0 * c2 = (a : ℤ) + 2 * d := by
    have := congrArg (fun p : ℤ[X] ↦ p.coeff 2) heq
    rw [hsum_coeff 2 (by decide), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
    simp [Finset.sum_range_succ] at this
    dsimp [b2, b1, b0, c2, c1, c0]; linarith
  have hcoeff1 : b1 * c0 + b0 * c1 = (a : ℤ) + 3 * d := by
    have := congrArg (fun p : ℤ[X] ↦ p.coeff 1) heq
    rw [hsum_coeff 1 (by decide), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
    simp [Finset.sum_range_succ] at this
    dsimp [b1, b0, c1, c0]; linarith
  have hcoeff0 : b0 * c0 = (a : ℤ) + 4 * d := by
    have := congrArg (fun p : ℤ[X] ↦ p.coeff 0) heq
    rw [hsum_coeff 0 (by decide), mul_coeff_zero] at this
    dsimp [b0, c0]; simpa using this.symm
  let S : ℤ := (a : ℤ) + 2 * d
  let r : ℤ := b0 * c2 - b2 * c0
  let z : ℤ := 2 * S - (b2 * c0 + b0 * c2)
  have hr2 : r ^ 2 = z ^ 2 - 4 * S * z + 16 * (d : ℤ) ^ 2 := by
    dsimp [r, z, S]
    have h40 : b2 * c2 * (b0 * c0) = (a : ℤ) * ((a : ℤ) + 4 * d) := by rw [hcoeff4, hcoeff0]
    linear_combination -4 * h40
  have hcubic : z ^ 3 - 5 * S * z ^ 2 + (5 * S ^ 2 + 15 * (d : ℤ) ^ 2) * z -
      20 * (d : ℤ) ^ 2 * S = 0 := by
    have h1 : b1 * r = b0 * ((a : ℤ) + d) - b2 * ((a : ℤ) + 3 * d) := by
      dsimp [r]; linear_combination b0 * hcoeff3 - b2 * hcoeff1
    have h2 : -c1 * r = c0 * ((a : ℤ) + d) - c2 * ((a : ℤ) + 3 * d) := by
      dsimp [r]; linear_combination c0 * hcoeff3 - c2 * hcoeff1
    have hprod : (-b1 * c1) * r ^ 2 =
        (b0 * ((a : ℤ) + d) - b2 * ((a : ℤ) + 3 * d)) *
          (c0 * ((a : ℤ) + d) - c2 * ((a : ℤ) + 3 * d)) := by
      calc
        (-b1 * c1) * r ^ 2 = (b1 * r) * (-c1 * r) := by ring
        _ = _ := by rw [h1, h2]
    have hy : -b1 * c1 = S - z := by dsimp [S, z]; linear_combination -hcoeff2
    rw [hy, hr2] at hprod
    have hsub : b2 * c0 + b0 * c2 = 2 * S - z := by dsimp [z]; ring
    have hrhs : (b0 * ((a : ℤ) + d) - b2 * ((a : ℤ) + 3 * d)) *
        (c0 * ((a : ℤ) + d) - c2 * ((a : ℤ) + 3 * d)) =
        ((a : ℤ) + 4 * d) * ((a : ℤ) + d) ^ 2 + (a : ℤ) * ((a : ℤ) + 3 * d) ^ 2 -
          (2 * S - z) * ((a : ℤ) + d) * ((a : ℤ) + 3 * d) := by
      linear_combination ((a : ℤ) + d) ^ 2 * hcoeff0 + ((a : ℤ) + 3 * d) ^ 2 * hcoeff4 -
        ((a : ℤ) + d) * ((a : ℤ) + 3 * d) * hsub
    rw [hrhs] at hprod
    dsimp [S] at hprod ⊢
    linear_combination -hprod
  have hS_pos : 0 < S := by dsimp [S]; omega
  have hd_pos : (0 : ℤ) < d := by exact_mod_cast hd
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0] at hcubic
    nlinarith only [hcubic, hS_pos, hd_pos]
  have hquart : 5 * r ^ 4 + (10 * z ^ 2 - 80 * (d : ℤ) ^ 2) * r ^ 2 + z ^ 4 = 0 := by
    have h4Sz : 4 * S * z = z ^ 2 + 16 * (d : ℤ) ^ 2 - r ^ 2 := by linarith only [hr2]
    linear_combination 16 * z * hcubic -
      (5 * (4 * S * z + z ^ 2 + 16 * (d : ℤ) ^ 2 - r ^ 2) -
        4 * (5 * z ^ 2 + 20 * (d : ℤ) ^ 2)) * h4Sz
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0] at hquart
    have : z ^ 4 = 0 := by linarith only [hquart]
    exact hz_ne (eq_zero_of_pow_eq_zero this)
  have h5_dvd_z : (5 : ℤ) ∣ z := by
    have h5z3 : z ^ 3 % 5 = 0 := by
      have :
          z ^ 3 = 5 * (S * z ^ 2 - S ^ 2 * z - 3 * (d : ℤ) ^ 2 * z + 4 * (d : ℤ) ^ 2 * S) := by
        linarith only [hcubic]
      omega
    have hmod : z % 5 = 0 := by
      have hpow : z ^ 3 % 5 = (z % 5) ^ 3 % 5 := by
        simp [pow_succ, Int.mul_emod]
      have h0 : 0 ≤ z % 5 := Int.emod_nonneg z (by decide)
      have h5 : z % 5 < 5 := Int.emod_lt_of_pos z (by decide)
      rw [h5z3] at hpow
      generalize z % 5 = r5 at hpow h0 h5 ⊢
      interval_cases r5 <;> first | rfl | norm_num at hpow
    exact Int.dvd_of_emod_eq_zero hmod
  obtain ⟨t, ht⟩ := h5_dvd_z
  have ht_ne : t ≠ 0 := fun ht0 ↦ hz_ne (by simp [ht, ht0])
  let rn := r.natAbs
  let tn := t.natAbs
  have hrn_pos : 0 < rn := Int.natAbs_pos.mpr hr_ne
  have htn_pos : 0 < tn := Int.natAbs_pos.mpr ht_ne
  have hnat_eq : rn ^ 4 + 50 * tn ^ 2 * rn ^ 2 + 125 * tn ^ 4 = 16 * d ^ 2 * rn ^ 2 := by
    have hZ : (rn : ℤ) ^ 4 + 50 * (tn : ℤ) ^ 2 * (rn : ℤ) ^ 2 + 125 * (tn : ℤ) ^ 4 =
        16 * (d : ℤ) ^ 2 * (rn : ℤ) ^ 2 := by
      have hreq : (rn : ℤ) ^ 2 = r ^ 2 := Int.natAbs_sq r
      have hteq : (tn : ℤ) ^ 2 = t ^ 2 := Int.natAbs_sq t
      have hreq4 : (rn : ℤ) ^ 4 = r ^ 4 := by
        rw [show (rn : ℤ) ^ 4 = ((rn : ℤ) ^ 2) ^ 2 by ring, hreq]; ring
      have hteq4 : (tn : ℤ) ^ 4 = t ^ 4 := by
        rw [show (tn : ℤ) ^ 4 = ((tn : ℤ) ^ 2) ^ 2 by ring, hteq]; ring
      rw [hreq4, hteq4, hreq, hteq]
      rw [ht] at hquart
      linarith only [hquart]
    exact_mod_cast hZ
  have hrn_dvd : rn ∣ 5 * tn ^ 2 := by
    have hrn2_dvd : rn ^ 2 ∣ 125 * tn ^ 4 := by
      have hle : rn ^ 2 + 50 * tn ^ 2 ≤ 16 * d ^ 2 := by
        have : rn ^ 2 * (rn ^ 2 + 50 * tn ^ 2) ≤ rn ^ 2 * (16 * d ^ 2) := by
          nlinarith only [hnat_eq]
        exact le_of_mul_le_mul_left this (pow_pos hrn_pos 2)
      refine ⟨16 * d ^ 2 - (rn ^ 2 + 50 * tn ^ 2), ?_⟩
      zify [hle]
      nlinarith only [hnat_eq]
    rw [← Nat.factorization_le_iff_dvd hrn_pos.ne' (by positivity)]
    intro p
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hrn_pos.ne') (by positivity)).mpr
      hrn2_dvd p
    have hf1 : (125 * tn ^ 4).factorization p = 3 * (5 : ℕ).factorization p +
        4 * tn.factorization p := by
      rw [Nat.factorization_mul (by decide) (pow_ne_zero 4 htn_pos.ne'), Finsupp.add_apply,
        show (125 : ℕ) = 5 ^ 3 by norm_num, Nat.factorization_pow, Nat.factorization_pow,
        Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    have hf2 : (5 * tn ^ 2).factorization p = (5 : ℕ).factorization p +
        2 * tn.factorization p := by
      rw [Nat.factorization_mul (by decide) (pow_ne_zero 2 htn_pos.ne'), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hf1] at hle
    rw [hf2]
    have h5p : (5 : ℕ).factorization p ≤ 1 := by
      rw [Nat.Prime.factorization (by decide : Nat.Prime 5)]
      by_cases hp5 : p = 5 <;> simp [hp5]
    omega
  obtain ⟨k, hk⟩ := hrn_dvd
  have hk_pos : 0 < k := by
    by_contra h0
    simp [show k = 0 by omega] at hk
    omega
  have hrk_eq : rn ^ 2 + 10 * rn * k + 5 * k ^ 2 = (4 * d) ^ 2 := by
    have hmul : rn ^ 2 * (rn ^ 2 + 10 * rn * k + 5 * k ^ 2) = rn ^ 2 * (4 * d) ^ 2 := by
      calc
        _ = rn ^ 4 + 10 * rn ^ 2 * (rn * k) + 5 * (rn * k) ^ 2 := by ring
        _ = rn ^ 4 + 10 * rn ^ 2 * (5 * tn ^ 2) + 5 * (5 * tn ^ 2) ^ 2 := by rw [← hk]
        _ = rn ^ 4 + 50 * tn ^ 2 * rn ^ 2 + 125 * tn ^ 4 := by ring
        _ = 16 * d ^ 2 * rn ^ 2 := hnat_eq
        _ = rn ^ 2 * (4 * d) ^ 2 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hrn_pos.ne') hmul
  set g0 := Nat.gcd rn k
  have hg0_pos : 0 < g0 := Nat.gcd_pos_of_pos_left k hrn_pos
  have hr1_dvd : g0 ∣ rn := Nat.gcd_dvd_left rn k
  have hk1_dvd : g0 ∣ k := Nat.gcd_dvd_right rn k
  obtain ⟨r1, hr1⟩ := hr1_dvd
  obtain ⟨k1, hk1⟩ := hk1_dvd
  have hr1_pos : 0 < r1 := by nlinarith only [hr1, hrn_pos]
  have hk1_pos : 0 < k1 := by nlinarith only [hk1, hk_pos]
  have hcop_rk : Nat.Coprime r1 k1 := by
    have h := Nat.gcd_mul_left g0 r1 k1
    rw [← hr1, ← hk1] at h
    exact Nat.coprime_iff_gcd_eq_one.mpr
      (mul_left_cancel₀ hg0_pos.ne' (by simpa [g0] using h.symm))
  have hg0_dvd_tn : g0 ∣ tn := by
    have hmul : g0 ^ 2 ∣ 5 * tn ^ 2 := by
      refine ⟨r1 * k1, ?_⟩
      calc
        5 * tn ^ 2 = rn * k := hk
        _ = g0 ^ 2 * (r1 * k1) := by rw [hr1, hk1]; ring
    rw [← Nat.factorization_le_iff_dvd hg0_pos.ne' htn_pos.ne']
    intro p
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hg0_pos.ne') (by positivity)).mpr
      hmul p
    have hf2 : (5 * tn ^ 2).factorization p = (5 : ℕ).factorization p +
        2 * tn.factorization p := by
      rw [Nat.factorization_mul (by decide) (pow_ne_zero 2 htn_pos.ne'), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hf2] at hle
    have h5p : (5 : ℕ).factorization p ≤ 1 := by
      rw [Nat.Prime.factorization (by decide : Nat.Prime 5)]
      by_cases hp5 : p = 5 <;> simp [hp5]
    omega
  obtain ⟨t1, ht1⟩ := hg0_dvd_tn
  have ht1_pos : 0 < t1 := by nlinarith only [ht1, htn_pos]
  have h5t1 : 5 * t1 ^ 2 = r1 * k1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg0_pos.ne')
    calc
      g0 ^ 2 * (5 * t1 ^ 2) = 5 * (g0 * t1) ^ 2 := by ring
      _ = 5 * tn ^ 2 := by rw [← ht1]
      _ = rn * k := hk
      _ = g0 ^ 2 * (r1 * k1) := by rw [hr1, hk1]; ring
  have hg0_dvd_4d : g0 ∣ 4 * d := by
    have hsq : g0 ^ 2 ∣ (4 * d) ^ 2 := by
      refine ⟨r1 ^ 2 + 10 * r1 * k1 + 5 * k1 ^ 2, ?_⟩
      rw [← hrk_eq, hr1, hk1]; ring
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsq
  obtain ⟨m, hm4d⟩ := hg0_dvd_4d
  have hm_eq : r1 ^ 2 + 10 * r1 * k1 + 5 * k1 ^ 2 = m ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg0_pos.ne')
    calc
      g0 ^ 2 * (r1 ^ 2 + 10 * r1 * k1 + 5 * k1 ^ 2) = rn ^ 2 + 10 * rn * k + 5 * k ^ 2 := by
        rw [hr1, hk1]; ring
      _ = (4 * d) ^ 2 := hrk_eq
      _ = g0 ^ 2 * m ^ 2 := by rw [hm4d]; ring
  have h5prime : Nat.Prime 5 := by decide
  rcases h5prime.dvd_mul.mp (h5t1 ▸ dvd_mul_right 5 (t1 ^ 2)) with h5r1 | h5k1
  · have h5nk1 : ¬ 5 ∣ k1 := fun h5k1 ↦
      h5prime.not_dvd_one (hcop_rk.gcd_eq_one ▸ Nat.dvd_gcd h5r1 h5k1)
    obtain ⟨r2, rfl⟩ := h5r1
    have h5m2 : 5 ∣ m ^ 2 := by
      rw [← hm_eq]
      exact ⟨5 * r2 ^ 2 + 10 * r2 * k1 + k1 ^ 2, by ring⟩
    have h5m : 5 ∣ m := h5prime.dvd_of_dvd_pow h5m2
    obtain ⟨m', rfl⟩ := h5m
    have h5k1sq : 5 ∣ k1 ^ 2 := by
      have hle : r2 ^ 2 + 2 * r2 * k1 ≤ m' ^ 2 := by nlinarith only [hm_eq]
      refine ⟨m' ^ 2 - (r2 ^ 2 + 2 * r2 * k1), ?_⟩
      zify [hle]; nlinarith only [hm_eq]
    exact h5nk1 (h5prime.dvd_of_dvd_pow h5k1sq)
  · obtain ⟨k2, rfl⟩ := h5k1
    have ht1_eq : r1 * k2 = t1 ^ 2 :=
      mul_left_cancel₀ (by decide : 5 ≠ 0) (by linarith only [h5t1])
    have hcop_rk2 : Nat.Coprime r1 k2 := hcop_rk.coprime_dvd_right (dvd_mul_left k2 5)
    have hunit1 : IsUnit (gcd r1 k2) := by
      change IsUnit (Nat.gcd r1 k2)
      rw [hcop_rk2.gcd_eq_one]
      exact isUnit_one
    have hunit2 : IsUnit (gcd k2 r1) := by
      change IsUnit (Nat.gcd k2 r1)
      rw [hcop_rk2.symm.gcd_eq_one]
      exact isUnit_one
    obtain ⟨u, hu⟩ := exists_associated_pow_of_mul_eq_pow hunit1 ht1_eq
    obtain ⟨v, hv⟩ := exists_associated_pow_of_mul_eq_pow hunit2 (mul_comm r1 k2 ▸ ht1_eq)
    rw [associated_iff_eq] at hu hv
    have hu_pos : 0 < u := by
      by_contra h0; simp [show u = 0 by omega] at hu; omega
    have hv_pos : 0 < v := by
      by_contra h0; simp [show v = 0 by omega] at hv; omega
    have hcop_uv : Nat.Coprime u v := by
      have : Nat.Coprime (u ^ 2) (v ^ 2) := by rw [hu, hv]; exact hcop_rk2
      exact (Nat.coprime_pow_left_iff (by norm_num) _ _).mp
        ((Nat.coprime_pow_right_iff (by norm_num) _ _).mp this)
    have hcop_u5 : Nat.Coprime u 5 := by
      have : Nat.Coprime (u ^ 2) 5 := by
        rw [hu]; exact hcop_rk.coprime_dvd_right (dvd_mul_right 5 k2)
      exact (Nat.coprime_pow_left_iff (by norm_num) _ _).mp this
    have hfinal : u ^ 4 + 50 * u ^ 2 * v ^ 2 + 125 * v ^ 4 = m ^ 2 := by
      rw [← hm_eq, ← hu, ← hv]; ring
    exact no_quartic_descent v hv_pos u m hu_pos (hcop_u5.mul_right hcop_uv) hfinal

/-! ### Theorem 3: Reducible quadratics `A_2(x)` and Eisenstein integers -/

/-- The ring of Eisenstein integers `ℤ[ω]` where `ω^2 + ω + 1 = 0`. -/
@[ext]
private structure Eisenstein where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace Eisenstein

private def zero : Eisenstein := ⟨0, 0⟩
private def one : Eisenstein := ⟨1, 0⟩
private def add (z w : Eisenstein) : Eisenstein := ⟨z.re + w.re, z.im + w.im⟩
private def neg (z : Eisenstein) : Eisenstein := ⟨-z.re, -z.im⟩
private def sub (z w : Eisenstein) : Eisenstein := ⟨z.re - w.re, z.im - w.im⟩
private def mul (z w : Eisenstein) : Eisenstein :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re - z.im * w.im⟩
private def conj (z : Eisenstein) : Eisenstein := ⟨z.re - z.im, -z.im⟩
private def norm (z : Eisenstein) : ℤ := z.re ^ 2 - z.re * z.im + z.im ^ 2
private def natNorm (z : Eisenstein) : ℕ := (norm z).natAbs

private instance : Zero Eisenstein := ⟨zero⟩
private instance : One Eisenstein := ⟨one⟩
private instance : Add Eisenstein := ⟨add⟩
private instance : Neg Eisenstein := ⟨neg⟩
private instance : Sub Eisenstein := ⟨sub⟩
private instance : Mul Eisenstein := ⟨mul⟩
private instance : NatCast Eisenstein := ⟨fun n ↦ ⟨n, 0⟩⟩
private instance : IntCast Eisenstein := ⟨fun n ↦ ⟨n, 0⟩⟩

private instance : CommRing Eisenstein where
  add_assoc a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    apply Eisenstein.ext
    · change (a1 + b1) + c1 = a1 + (b1 + c1); ring
    · change (a2 + b2) + c2 = a2 + (b2 + c2); ring
  zero_add a := by
    rcases a with ⟨a1, a2⟩; apply Eisenstein.ext
    · change 0 + a1 = a1; ring
    · change 0 + a2 = a2; ring
  add_zero a := by
    rcases a with ⟨a1, a2⟩; apply Eisenstein.ext
    · change a1 + 0 = a1; ring
    · change a2 + 0 = a2; ring
  add_comm a b := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; apply Eisenstein.ext
    · change a1 + b1 = b1 + a1; ring
    · change a2 + b2 = b2 + a2; ring
  neg_add_cancel a := by
    rcases a with ⟨a1, a2⟩; apply Eisenstein.ext
    · change -a1 + a1 = 0; ring
    · change -a2 + a2 = 0; ring
  sub_eq_add_neg a b := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; apply Eisenstein.ext
    · change a1 - b1 = a1 + -b1; ring
    · change a2 - b2 = a2 + -b2; ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    apply Eisenstein.ext
    · change (a1 * b1 - a2 * b2) * c1 - (a1 * b2 + a2 * b1 - a2 * b2) * c2 =
        a1 * (b1 * c1 - b2 * c2) - a2 * (b1 * c2 + b2 * c1 - b2 * c2); ring
    · change (a1 * b1 - a2 * b2) * c2 + (a1 * b2 + a2 * b1 - a2 * b2) * c1 -
        (a1 * b2 + a2 * b1 - a2 * b2) * c2 =
        a1 * (b1 * c2 + b2 * c1 - b2 * c2) + a2 * (b1 * c1 - b2 * c2) -
        a2 * (b1 * c2 + b2 * c1 - b2 * c2); ring
  one_mul a := by
    rcases a with ⟨a1, a2⟩; apply Eisenstein.ext
    · change 1 * a1 - 0 * a2 = a1; ring
    · change 1 * a2 + 0 * a1 - 0 * a2 = a2; ring
  mul_one a := by
    rcases a with ⟨a1, a2⟩; apply Eisenstein.ext
    · change a1 * 1 - a2 * 0 = a1; ring
    · change a1 * 0 + a2 * 1 - a2 * 0 = a2; ring
  left_distrib a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    apply Eisenstein.ext
    · change a1 * (b1 + c1) - a2 * (b2 + c2) = (a1 * b1 - a2 * b2) + (a1 * c1 - a2 * c2); ring
    · change a1 * (b2 + c2) + a2 * (b1 + c1) - a2 * (b2 + c2) =
        (a1 * b2 + a2 * b1 - a2 * b2) + (a1 * c2 + a2 * c1 - a2 * c2); ring
  right_distrib a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    apply Eisenstein.ext
    · change (a1 + b1) * c1 - (a2 + b2) * c2 = (a1 * c1 - a2 * c2) + (b1 * c1 - b2 * c2); ring
    · change (a1 + b1) * c2 + (a2 + b2) * c1 - (a2 + b2) * c2 =
        (a1 * c2 + a2 * c1 - a2 * c2) + (b1 * c2 + b2 * c1 - b2 * c2); ring
  zero_mul a := by
    rcases a with ⟨a1, a2⟩; apply Eisenstein.ext
    · change 0 * a1 - 0 * a2 = 0; ring
    · change 0 * a2 + 0 * a1 - 0 * a2 = 0; ring
  mul_zero a := by
    rcases a with ⟨a1, a2⟩; apply Eisenstein.ext
    · change a1 * 0 - a2 * 0 = 0; ring
    · change a1 * 0 + a2 * 0 - a2 * 0 = 0; ring
  mul_comm a b := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; apply Eisenstein.ext
    · change a1 * b1 - a2 * b2 = b1 * a1 - b2 * a2; ring
    · change a1 * b2 + a2 * b1 - a2 * b2 = b1 * a2 + b2 * a1 - b2 * a2; ring
  natCast_zero := rfl
  natCast_succ n := by
    apply Eisenstein.ext
    · change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; push_cast; ring
    · change (0 : ℤ) = 0 + 0; ring
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    apply Eisenstein.ext
    · change Int.negSucc n = -((n + 1 : ℕ) : ℤ); rfl
    · change (0 : ℤ) = -(0 : ℤ); ring

@[simp] private theorem zero_re : (0 : Eisenstein).re = 0 := rfl
@[simp] private theorem zero_im : (0 : Eisenstein).im = 0 := rfl
@[simp] private theorem one_re : (1 : Eisenstein).re = 1 := rfl
@[simp] private theorem one_im : (1 : Eisenstein).im = 0 := rfl
@[simp] private theorem add_re (z w : Eisenstein) : (z + w).re = z.re + w.re := rfl
@[simp] private theorem add_im (z w : Eisenstein) : (z + w).im = z.im + w.im := rfl
@[simp] private theorem neg_re (z : Eisenstein) : (-z).re = -z.re := rfl
@[simp] private theorem neg_im (z : Eisenstein) : (-z).im = -z.im := rfl
@[simp] private theorem sub_re (z w : Eisenstein) : (z - w).re = z.re - w.re := rfl
@[simp] private theorem sub_im (z w : Eisenstein) : (z - w).im = z.im - w.im := rfl
@[simp] private theorem mul_re (z w : Eisenstein) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] private theorem mul_im (z w : Eisenstein) :
    (z * w).im = z.re * w.im + z.im * w.re - z.im * w.im := rfl
@[simp] private theorem conj_re (z : Eisenstein) : z.conj.re = z.re - z.im := rfl
@[simp] private theorem conj_im (z : Eisenstein) : z.conj.im = -z.im := rfl
@[simp] private theorem natCast_re (n : ℕ) : (n : Eisenstein).re = n := rfl
@[simp] private theorem natCast_im (n : ℕ) : (n : Eisenstein).im = 0 := rfl
@[simp] private theorem intCast_re (n : ℤ) : (n : Eisenstein).re = n := rfl
@[simp] private theorem intCast_im (n : ℤ) : (n : Eisenstein).im = 0 := rfl

private theorem norm_nonneg (z : Eisenstein) : 0 ≤ z.norm := by
  dsimp [norm]
  nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]

private theorem norm_eq_natNorm (z : Eisenstein) : (z.natNorm : ℤ) = z.norm :=
  Int.natAbs_of_nonneg (norm_nonneg z)

private theorem norm_eq_zero_iff (z : Eisenstein) : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    dsimp [norm] at h
    have h1 : (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 = 0 := by linarith
    have him : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re - z.im)]
    have hre : z.re = 0 := by nlinarith [him]
    exact Eisenstein.ext hre him
  · rintro rfl; rfl

private theorem natNorm_eq_zero_iff (z : Eisenstein) : z.natNorm = 0 ↔ z = 0 := by
  rw [← Int.natCast_inj, norm_eq_natNorm, Nat.cast_zero, norm_eq_zero_iff]

private theorem norm_mul (z w : Eisenstein) : (z * w).norm = z.norm * w.norm := by
  dsimp [norm]; ring

private theorem natNorm_mul (z w : Eisenstein) : (z * w).natNorm = z.natNorm * w.natNorm := by
  zify
  simp only [norm_eq_natNorm, norm_mul]

private theorem norm_conj (z : Eisenstein) : z.conj.norm = z.norm := by
  dsimp [norm]; ring

private theorem natNorm_conj (z : Eisenstein) : z.conj.natNorm = z.natNorm := by
  zify; simp only [norm_eq_natNorm, norm_conj]

private theorem conj_conj (z : Eisenstein) : z.conj.conj = z := by
  ext <;> simp

private theorem conj_mul (z w : Eisenstein) : (z * w).conj = z.conj * w.conj := by
  ext <;> simp <;> ring

private theorem mul_conj (z : Eisenstein) : z * z.conj = (z.norm : Eisenstein) := by
  ext
  · rw [mul_re, conj_re, conj_im, intCast_re]; dsimp [norm]; ring
  · rw [mul_im, conj_re, conj_im, intCast_im]; ring

private theorem natNorm_natCast (n : ℕ) : (n : Eisenstein).natNorm = n ^ 2 := by
  zify
  rw [norm_eq_natNorm]
  dsimp [norm]; simp

private theorem conj_natCast (n : ℕ) : (n : Eisenstein).conj = (n : Eisenstein) := by
  ext <;> simp

private theorem natCast_dvd_iff (n : ℕ) (z : Eisenstein) :
    (n : Eisenstein) ∣ z ↔ (n : ℤ) ∣ z.re ∧ (n : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨w, hw⟩
    have hre := congrArg Eisenstein.re hw
    have him := congrArg Eisenstein.im hw
    simp at hre him
    exact ⟨⟨w.re, by linarith⟩, ⟨w.im, by linarith⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext <;> simp <;> linarith

private def roundDiv (a b : ℤ) : ℤ := (2 * a + b) / (2 * b)

private theorem roundDiv_bound (a b : ℤ) (hb : 0 < b) :
    |2 * (a - b * roundDiv a b)| ≤ b := by
  dsimp [roundDiv]
  have h2b : 0 < 2 * b := by omega
  have hmod_lo : 0 ≤ (2 * a + b) % (2 * b) := Int.emod_nonneg _ h2b.ne'
  have hmod_hi : (2 * a + b) % (2 * b) < 2 * b := Int.emod_lt_of_pos _ h2b
  have hdiv := Int.mul_ediv_add_emod (2 * a + b) (2 * b)
  rw [abs_le]
  constructor <;> linarith

private def eDiv (z w : Eisenstein) : Eisenstein :=
  if w = 0 then 0 else
    let p := z * w.conj
    ⟨roundDiv p.re w.norm, roundDiv p.im w.norm⟩

private def eMod (z w : Eisenstein) : Eisenstein := z - w * eDiv z w

private theorem natNorm_eMod_lt (z : Eisenstein) {w : Eisenstein} (hw : w ≠ 0) :
    (eMod z w).natNorm < w.natNorm := by
  have hwn : 0 < w.norm := lt_of_le_of_ne (norm_nonneg w) (Ne.symm (mt (norm_eq_zero_iff w).mp hw))
  set q := eDiv z w
  have hq : q = ⟨roundDiv (z * w.conj).re w.norm, roundDiv (z * w.conj).im w.norm⟩ := by
    dsimp [q, eDiv]; simp [hw]
  have hr : (eMod z w) * w.conj =
      ⟨(z * w.conj).re - w.norm * q.re, (z * w.conj).im - w.norm * q.im⟩ := by
    have h1 : (eMod z w) * w.conj = z * w.conj - (w * w.conj) * q := by
      dsimp [eMod, q]; ring
    rw [h1, mul_conj]
    ext <;> simp
  have hb1 : |2 * ((z * w.conj).re - w.norm * q.re)| ≤ w.norm := by
    rw [hq]; exact roundDiv_bound _ _ hwn
  have hb2 : |2 * ((z * w.conj).im - w.norm * q.im)| ≤ w.norm := by
    rw [hq]; exact roundDiv_bound _ _ hwn
  have hnorm_lt : ((eMod z w) * w.conj).norm < w.norm ^ 2 := by
    rw [hr]
    set r1 := (z * w.conj).re - w.norm * q.re
    set r2 := (z * w.conj).im - w.norm * q.im
    have h1 : (2 * r1) ^ 2 ≤ w.norm ^ 2 := by nlinarith [abs_le.mp hb1]
    have h2 : (2 * r2) ^ 2 ≤ w.norm ^ 2 := by nlinarith [abs_le.mp hb2]
    have h3 : 0 ≤ (2 * r1 - 2 * r2) ^ 2 := sq_nonneg _
    have h4 : 0 < w.norm ^ 2 := sq_pos_of_pos hwn
    change r1 ^ 2 - r1 * r2 + r2 ^ 2 < w.norm ^ 2
    nlinarith only [h1, h2, h3, h4]
  rw [norm_mul, norm_conj] at hnorm_lt
  have hltZ : (eMod z w).norm < w.norm := by nlinarith only [hnorm_lt, hwn]
  zify
  simpa only [norm_eq_natNorm] using hltZ

private instance : Nontrivial Eisenstein where
  exists_pair_ne := ⟨0, 1, by decide⟩

private instance : EuclideanDomain Eisenstein where
  quotient := eDiv
  quotient_zero a := by simp [eDiv]
  remainder := eMod
  quotient_mul_add_remainder_eq a b := by dsimp [eMod]; ring
  r a b := a.natNorm < b.natNorm
  r_wellFounded := InvImage.wf natNorm wellFounded_lt
  remainder_lt a b hb := natNorm_eMod_lt a hb
  mul_left_not_lt a b hb := by
    have hbn : 0 < b.natNorm := Nat.pos_of_ne_zero (mt (natNorm_eq_zero_iff b).mp hb)
    rw [natNorm_mul]
    exact not_lt.mpr (Nat.le_mul_of_pos_right _ hbn)

private theorem isUnit_iff_natNorm_eq_one (z : Eisenstein) : IsUnit z ↔ z.natNorm = 1 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have h := congrArg natNorm huv
    rw [natNorm_mul, show (1 : Eisenstein).natNorm = 1 by decide] at h
    exact (mul_eq_one.mp h).1
  · intro h
    refine ⟨⟨z, z.conj, ?_, ?_⟩, rfl⟩
    · rw [mul_conj, ← norm_eq_natNorm, h]; rfl
    · rw [mul_comm, mul_conj, ← norm_eq_natNorm, h]; rfl

private def units6 : Finset Eisenstein :=
  {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩}

private theorem mem_units6_iff (z : Eisenstein) : z ∈ units6 ↔ IsUnit z := by
  rw [isUnit_iff_natNorm_eq_one]
  constructor
  · intro hz
    simp only [units6, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro h
    have hnorm : z.norm = 1 := by rw [← norm_eq_natNorm, h]; rfl
    dsimp [norm] at hnorm
    have h4 : (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 = 4 := by linarith
    have him_lo : -1 ≤ z.im := by nlinarith [sq_nonneg (2 * z.re - z.im)]
    have him_hi : z.im ≤ 1 := by nlinarith [sq_nonneg (2 * z.re - z.im)]
    have hre_lo : -1 ≤ z.re := by nlinarith [sq_nonneg (z.re - z.im), him_lo, him_hi]
    have hre_hi : z.re ≤ 1 := by nlinarith [sq_nonneg (z.re - z.im), him_lo, him_hi]
    rcases z with ⟨a, b⟩
    dsimp at him_lo him_hi hre_lo hre_hi h4
    simp only [units6, Finset.mem_insert, Finset.mem_singleton, Eisenstein.mk.injEq]
    interval_cases b <;> interval_cases a <;> simp_all

private theorem card_units6 : units6.card = 6 := by decide

private theorem unit_mul_conj {u : Eisenstein} (hu : u ∈ units6) : u * u.conj = 1 := by
  rw [mul_conj, ← norm_eq_natNorm,
    (isUnit_iff_natNorm_eq_one u).mp ((mem_units6_iff u).mp hu)]
  rfl

private theorem conj_mul_unit {u : Eisenstein} (hu : u ∈ units6) : u.conj * u = 1 := by
  rw [mul_comm, unit_mul_conj hu]

private theorem prime_of_natNorm_prime {π : Eisenstein} (hp : π.natNorm.Prime) : Prime π := by
  rw [← irreducible_iff_prime]
  refine ⟨fun hu ↦ hp.ne_one ((isUnit_iff_natNorm_eq_one π).mp hu), fun a b hab ↦ ?_⟩
  have hn := congrArg natNorm hab
  rw [natNorm_mul] at hn
  rcases hp.eq_one_or_self_of_dvd _ ⟨b.natNorm, hn⟩ with ha | ha
  · left; exact (isUnit_iff_natNorm_eq_one a).mpr ha
  · right
    have hb : b.natNorm = 1 := mul_left_cancel₀ hp.ne_zero (by nlinarith [hn, ha])
    exact (isUnit_iff_natNorm_eq_one b).mpr hb

private theorem exists_prime_split {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ π : Eisenstein, Prime π ∧ π.natNorm = p ∧ π * π.conj = (p : Eisenstein) ∧
      ¬ Associated π π.conj := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have h3dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [hcard]; omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3dvd (hp := ⟨by decide⟩)
  have hu3 : (u : ZMod p) ^ 3 = 1 := by
    have : u ^ 3 = 1 := by rw [← hu, pow_orderOf_eq_one]
    have h := congrArg (fun x : (ZMod p)ˣ ↦ (x : ZMod p)) this
    simpa using h
  have hu1 : (u : ZMod p) ≠ 1 := by
    intro h
    have : u = 1 := Units.ext h
    rw [this, orderOf_one] at hu
    omega
  have hquad : (u : ZMod p) ^ 2 + (u : ZMod p) + 1 = 0 := by
    have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
      linear_combination hu3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hu1)
  let t : ℤ := ((u : ZMod p).val : ℤ)
  have ht : (p : ℤ) ∣ t ^ 2 + t + 1 := by
    have hz : ((t ^ 2 + t + 1 : ℤ) : ZMod p) = 0 := by
      push_cast [t]
      simpa only [ZMod.natCast_zmod_val] using hquad
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
  have hnot_prime : ¬ Prime (p : Eisenstein) := by
    intro hpr
    have hdvd : (p : Eisenstein) ∣ (⟨t, -1⟩ : Eisenstein) * ⟨t + 1, 1⟩ := by
      rw [natCast_dvd_iff]
      simp only [mul_re, mul_im]
      exact ⟨by convert ht using 1; ring, by convert dvd_zero (p : ℤ) using 1; ring⟩
    rcases hpr.dvd_or_dvd hdvd with h1 | h2
    · rw [natCast_dvd_iff] at h1
      have : (p : ℤ) ∣ (1 : ℤ) := Int.dvd_neg.mp h1.2
      exact hp.not_dvd_one (by exact_mod_cast this)
    · rw [natCast_dvd_iff] at h2
      have : p ∣ 1 := Int.natCast_dvd_natCast.mp h2.2
      exact hp.not_dvd_one this
  have hnot_irr : ¬ Irreducible (p : Eisenstein) := by
    rwa [irreducible_iff_prime]
  have hnot_unit : ¬ IsUnit (p : Eisenstein) := by
    rw [isUnit_iff_natNorm_eq_one, natNorm_natCast]
    have := hp.two_le; nlinarith
  rw [irreducible_iff] at hnot_irr
  push Not at hnot_irr
  obtain ⟨π, σ, hfac, hπu, hσu⟩ := hnot_irr hnot_unit
  have hn := congrArg natNorm hfac
  rw [natNorm_natCast, natNorm_mul] at hn
  have hπn : π.natNorm ≠ 1 := mt (isUnit_iff_natNorm_eq_one π).mpr hπu
  have hσn : σ.natNorm ≠ 1 := mt (isUnit_iff_natNorm_eq_one σ).mpr hσu
  have hπp : π.natNorm = p := by
    rcases hp.dvd_mul.mp (show p ∣ π.natNorm * σ.natNorm by
      rw [← hn]; exact dvd_pow_self p (by decide)) with h1 | h2
    · obtain ⟨k, hk⟩ := h1
      have hk1 : k * σ.natNorm = p := mul_left_cancel₀ hp.ne_zero (by nlinarith [hn, hk])
      rcases hp.eq_one_or_self_of_dvd _ ⟨σ.natNorm, hk1.symm⟩ with hk' | hk'
      · rw [hk, hk', mul_one]
      · exfalso; apply hσn; exact mul_left_cancel₀ hp.ne_zero (by nlinarith [hk1, hk'])
    · obtain ⟨k, hk⟩ := h2
      have hk1 : π.natNorm * k = p := mul_left_cancel₀ hp.ne_zero (by nlinarith [hn, hk])
      rcases hp.eq_one_or_self_of_dvd _ ⟨k, hk1.symm⟩ with hπ' | hπ'
      · exact (hπn hπ').elim
      · exact hπ'
  refine ⟨π, prime_of_natNorm_prime (hπp ▸ hp), hπp, ?_, ?_⟩
  · rw [mul_conj, ← norm_eq_natNorm, hπp]; rfl
  · rintro ⟨u, hu⟩
    have hu6 : (u : Eisenstein) ∈ units6 := (mem_units6_iff _).mpr u.isUnit
    simp only [units6, Finset.mem_insert, Finset.mem_singleton] at hu6
    have hnormπ : π.re ^ 2 - π.re * π.im + π.im ^ 2 = p := by
      have : (π.natNorm : ℤ) = p := by exact_mod_cast hπp
      rwa [norm_eq_natNorm] at this
    have h3ndvd : ¬ (3 : ℤ) ∣ p := by omega
    have hnot_sq : ∀ x : ℤ, x ^ 2 ≠ (p : ℤ) := fun x hx ↦ by
      have hxN : x.natAbs ^ 2 = p := by exact_mod_cast (Int.natAbs_sq x).trans hx
      have hle : x.natAbs ∣ p := ⟨x.natAbs, by rw [← sq, hxN]⟩
      rcases hp.eq_one_or_self_of_dvd _ hle with h1 | h1
      · rw [h1] at hxN; exact hp.ne_one hxN.symm
      · rw [h1] at hxN; have := hp.two_le; nlinarith
    rcases hu6 with h | h | h | h | h | h <;>
      (rw [h] at hu; have hre := congrArg Eisenstein.re hu; have him := congrArg Eisenstein.im hu;
       simp only [mul_re, mul_im, conj_re, conj_im] at hre him)
    · rw [show π.im = 0 by omega] at hnormπ
      exact hnot_sq π.re (by linarith)
    · rw [show π.im = 2 * π.re by omega] at hnormπ
      exact h3ndvd ⟨π.re ^ 2, by linarith⟩
    · rw [show π.re = 0 by omega] at hnormπ
      exact hnot_sq π.im (by linarith)
    · rw [show π.re = 2 * π.im by omega] at hnormπ
      exact h3ndvd ⟨π.im ^ 2, by linarith⟩
    · rw [show π.im = -π.re by omega] at hnormπ
      exact h3ndvd ⟨π.re ^ 2, by linarith⟩
    · rw [show π.re = π.im by omega] at hnormπ
      exact hnot_sq π.im (by linarith)

private theorem dvd_conj_iff {a b : Eisenstein} : a.conj ∣ b.conj ↔ a ∣ b := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c.conj, ?_⟩
    have := congrArg conj hc
    simpa [conj_conj, conj_mul] using this
  · rintro ⟨c, rfl⟩
    exact ⟨c.conj, conj_mul a c⟩

private theorem prime_conj_iff {π : Eisenstein} : Prime π.conj ↔ Prime π := by
  rw [← irreducible_iff_prime, ← irreducible_iff_prime]
  have hdir (x : Eisenstein) (hx : Irreducible x) : Irreducible x.conj := by
    refine ⟨fun hu ↦ hx.not_isUnit ((isUnit_iff_natNorm_eq_one _).mpr
      (by rw [← natNorm_conj]; exact (isUnit_iff_natNorm_eq_one _).mp hu)), fun a b hab ↦ ?_⟩
    have h1 : x = a.conj * b.conj := by
      have := congrArg conj hab; simpa [conj_conj, conj_mul] using this
    rcases hx.isUnit_or_isUnit h1 with ha | hb
    · left; rw [isUnit_iff_natNorm_eq_one, ← natNorm_conj]
      exact (isUnit_iff_natNorm_eq_one _).mp ha
    · right; rw [isUnit_iff_natNorm_eq_one, ← natNorm_conj]
      exact (isUnit_iff_natNorm_eq_one _).mp hb
  exact ⟨fun h ↦ conj_conj π ▸ hdir π.conj h, hdir π⟩

private theorem prime_pow_dvd_of_dvd_mul {π a b : Eisenstein} (hπ : Prime π) (k : ℕ)
    (hnb : ¬ π ∣ b) (hdvd : π ^ k ∣ a * b) : π ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have h1 : π ∣ a * b := (dvd_pow_self π (Nat.succ_ne_zero k)).trans hdvd
    have hπa : π ∣ a := (hπ.dvd_or_dvd h1).resolve_right hnb
    obtain ⟨a', rfl⟩ := hπa
    have hdvd' : π ^ k ∣ a' * b := by
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c, mul_left_cancel₀ hπ.ne_zero ?_⟩
      calc
        π * (a' * b) = π * a' * b := by ring
        _ = π ^ (k + 1) * c := hc
        _ = π * (π ^ k * c) := by rw [pow_succ']; ring
    obtain ⟨d, hd⟩ := ih hdvd'
    exact ⟨d, by rw [pow_succ', mul_assoc, ← hd]⟩

private theorem coprime_of_not_associated {p q : Eisenstein} (hp : Prime p) (hq : Prime q)
    (hna : ¬ Associated p q) : IsCoprime p q := by
  refine EuclideanDomain.isCoprime_of_dvd (fun h0 ↦ hp.ne_zero h0.1) fun d hdnu _ hdp hdq ↦ ?_
  have hpi : Irreducible p := hp.irreducible
  have hqi : Irreducible q := hq.irreducible
  obtain ⟨u, rfl⟩ := hdp
  rcases hpi.isUnit_or_isUnit rfl with hdu | hu
  · exact hdnu hdu
  · have hpdq : d * u ∣ q := by
      obtain ⟨v, hv⟩ := hdq
      have hu6 : u ∈ units6 := (mem_units6_iff u).mpr hu
      refine ⟨u.conj * v, ?_⟩
      calc
        q = d * v := hv
        _ = (d * u) * (u.conj * v) := by
          rw [mul_assoc d u, ← mul_assoc u u.conj, unit_mul_conj hu6, one_mul]
    obtain ⟨w, hw⟩ := hpdq
    rcases hqi.isUnit_or_isUnit hw with hpu | hwu
    · exact hp.not_isUnit hpu
    · exact hna ⟨hwu.unit, hw.symm⟩

private theorem prime_dvd_finset_prod {ι : Type*} {π : Eisenstein} (hπ : Prime π)
    (s : Finset ι) (f : ι → Eisenstein) (hdvd : π ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, π ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact (hπ.not_isUnit (isUnit_of_dvd_one hdvd)).elim
  | insert a s has ih =>
    rw [Finset.prod_insert has] at hdvd
    rcases hπ.dvd_or_dvd hdvd with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · obtain ⟨i, hi, hid⟩ := ih hs
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

private theorem primitive_iff_no_prime_dvd {d : ℕ} (hd : 0 < d) {z : Eisenstein}
    (hnorm : z.natNorm = d ^ 2) :
    Nat.Coprime z.re.natAbs z.im.natAbs ↔
      ∀ p ∈ d.primeFactors, ¬ (p : Eisenstein) ∣ z := by
  constructor
  · intro hcop p hp hpz
    rw [natCast_dvd_iff] at hpz
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpre : p ∣ z.re.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpz.1)
    have hpim : p ∣ z.im.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpz.2)
    exact hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpre hpim)
  · intro hno
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpre : (p : ℤ) ∣ z.re :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hpg.trans (Nat.gcd_dvd_left ..)))
    have hpim : (p : ℤ) ∣ z.im :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hpg.trans (Nat.gcd_dvd_right ..)))
    have hpz : (p : Eisenstein) ∣ z := (natCast_dvd_iff p z).mpr ⟨hpre, hpim⟩
    obtain ⟨w, hw⟩ := hpz
    have hn := congrArg natNorm hw
    rw [natNorm_mul, natNorm_natCast, hnorm] at hn
    have hpd : p ∣ d := hp.dvd_of_dvd_pow ⟨p * w.natNorm, by rw [hn]; ring⟩
    exact hno p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩) ⟨w, hw⟩

private theorem sector_cases (k y : ℤ) (hk0 : k ≠ 0) (hy0 : y ≠ 0)
    (hne1 : |k| ≠ |y|) (hne3 : |k| ≠ 3 * |y|) :
    (0 < k ∧ k < y) ∨
    (0 < -k ∧ -k < -y) ∨
    (0 < k ∧ k < -y) ∨
    (0 < -k ∧ -k < y) ∨
    (0 < (-k - 3 * y) ∧ (-k - 3 * y) < (k - y)) ∨
    (0 < (k + 3 * y) ∧ (k + 3 * y) < (y - k)) ∨
    (0 < (-k + 3 * y) ∧ (-k + 3 * y) < (-k - y)) ∨
    (0 < (k - 3 * y) ∧ (k - 3 * y) < (k + y)) ∨
    (0 < (-k + 3 * y) ∧ (-k + 3 * y) < (k + y)) ∨
    (0 < (k - 3 * y) ∧ (k - 3 * y) < (-k - y)) ∨
    (0 < (k + 3 * y) ∧ (k + 3 * y) < (k - y)) ∨
    (0 < (-k - 3 * y) ∧ (-k - 3 * y) < (y - k)) := by
  rcases lt_or_gt_of_ne hk0 with hk | hk <;> rcases lt_or_gt_of_ne hy0 with hy | hy <;>
    simp only [abs_of_neg, abs_of_pos, hk, hy] at hne1 hne3 <;> omega

end Eisenstein

private theorem quad_reducible_iff_sum_sq {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hcop : Nat.Coprime a d) :
    ¬ Irreducible (∑ i ∈ Finset.range 3, C ((a : ℤ) + i * d) * X ^ (2 - i)) ↔
      ∃ k : ℕ, 0 < k ∧ k ^ 2 + 3 * (a + d) ^ 2 = 4 * d ^ 2 := by
  let f : ℤ[X] := ∑ i ∈ Finset.range 3, C ((a : ℤ) + i * d) * X ^ (2 - i)
  change ¬ Irreducible f ↔ _
  have hf_eq : f = C (a : ℤ) * X ^ 2 + C ((a : ℤ) + d) * X + C ((a : ℤ) + 2 * d) := by
    simp only [f, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, zero_mul, add_zero, Nat.sub_zero, Nat.cast_one, one_mul, Nat.reduceSub,
      pow_one, Nat.cast_ofNat, Nat.sub_self, pow_zero, mul_one]
  have hf_c2 : f.coeff 2 = a := by
    rw [hf_eq]; simp [coeff_X_pow]
  have hf_c1 : f.coeff 1 = (a : ℤ) + d := by
    rw [hf_eq]; simp [coeff_X_pow]
  have hf_c0 : f.coeff 0 = (a : ℤ) + 2 * d := by
    rw [hf_eq]; simp [coeff_X_pow]
  have hf_deg : f.natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [hf_eq]
      have h1 : (C ((a : ℤ) + d) * X).natDegree ≤ 1 := by
        simpa only [pow_one] using natDegree_C_mul_X_pow_le ((a : ℤ) + d) 1
      have h0 : (C ((a : ℤ) + 2 * d)).natDegree ≤ 2 := by
        rw [natDegree_C]; exact Nat.zero_le 2
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (natDegree_C_mul_X_pow_le _ _) (h1.trans (by decide)))) h0)
    · rw [hf_c2]; exact_mod_cast ha.ne'
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hf_deg; omega
  have hprim : f.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro c hc
    have hdiv := (C_dvd_iff_dvd_coeff c f).mp hc
    have hca : c ∣ (a : ℤ) := hf_c2 ▸ hdiv 2
    have hcad : c ∣ (a : ℤ) + d := hf_c1 ▸ hdiv 1
    exact hcop.isCoprime.isUnit_of_dvd' hca (by simpa using dvd_sub hcad hca)
  constructor
  · intro hnot
    have hnu : ¬ IsUnit f := fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega
    rw [irreducible_iff] at hnot
    push Not at hnot
    obtain ⟨g, h, hgh, hgnu, hhnu⟩ := hnot hnu
    have hgne : g ≠ 0 := fun h0 ↦ hf_ne (by simp [hgh, h0])
    have hhne : h ≠ 0 := fun h0 ↦ hf_ne (by simp [hgh, h0])
    have hdeg_sum : g.natDegree + h.natDegree = 2 := by
      rw [← natDegree_mul hgne hhne, ← hgh, hf_deg]
    have hg1 : g.natDegree = 1 := by
      by_contra hne
      have h0 : g.natDegree = 0 ∨ h.natDegree = 0 := by omega
      rcases h0 with hg0 | hh0
      · rw [eq_C_of_natDegree_eq_zero hg0] at hgh hgnu
        exact hgnu (isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hprim) _ ⟨h, hgh⟩))
      · rw [eq_C_of_natDegree_eq_zero hh0] at hgh hhnu
        exact hhnu (isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hprim) _
          ⟨g, hgh.trans (mul_comm ..)⟩))
    have hh1 : h.natDegree = 1 := by omega
    have hg_gt (k : ℕ) (hk : 1 < k) : g.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hh_gt (k : ℕ) (hk : 1 < k) : h.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hc2 : g.coeff 1 * h.coeff 1 = a := by
      have := congrArg (fun p : ℤ[X] ↦ p.coeff 2) hgh
      rw [hf_c2, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
      simp [Finset.sum_range_succ, hg_gt, hh_gt] at this
      exact this.symm
    have hc1 : g.coeff 1 * h.coeff 0 + g.coeff 0 * h.coeff 1 = (a : ℤ) + d := by
      have := congrArg (fun p : ℤ[X] ↦ p.coeff 1) hgh
      rw [hf_c1, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
      simp [Finset.sum_range_succ] at this
      linarith
    have hc0 : g.coeff 0 * h.coeff 0 = (a : ℤ) + 2 * d := by
      have := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hgh
      rw [hf_c0, mul_coeff_zero] at this
      exact this.symm
    let kZ : ℤ := g.coeff 1 * h.coeff 0 - g.coeff 0 * h.coeff 1
    have hkZ_sq : kZ ^ 2 + 3 * ((a : ℤ) + d) ^ 2 = 4 * (d : ℤ) ^ 2 := by
      dsimp [kZ]
      have h4 :
          (g.coeff 1 * h.coeff 1) * (g.coeff 0 * h.coeff 0) = (a : ℤ) * ((a : ℤ) + 2 * d) := by
        rw [hc2, hc0]
      linear_combination (g.coeff 1 * h.coeff 0 + g.coeff 0 * h.coeff 1 + (a : ℤ) + d) * hc1 -
        4 * h4
    let k := kZ.natAbs
    have hk_eq : k ^ 2 + 3 * (a + d) ^ 2 = 4 * d ^ 2 := by
      have hZ : (k : ℤ) ^ 2 + 3 * ((a : ℤ) + d) ^ 2 = 4 * (d : ℤ) ^ 2 := by
        rw [show (k : ℤ) ^ 2 = kZ ^ 2 from Int.natAbs_sq kZ]; exact hkZ_sq
      exact_mod_cast hZ
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_eq
      have h3 : 3 * (a + d) ^ 2 = 4 * d ^ 2 := by omega
      have hfac := congrArg (fun n : ℕ ↦ n.factorization 3) h3
      rw [Nat.factorization_mul (by decide) (pow_ne_zero 2 (by omega)),
        Nat.factorization_mul (by decide) (pow_ne_zero 2 hd.ne'),
        Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
        Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
        Nat.Prime.factorization_self (by decide : Nat.Prime 3),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 4)] at hfac
      omega
    exact ⟨k, hk_pos, hk_eq⟩
  · rintro ⟨k, hk_pos, hk_eq⟩
    have hpar : (a + d) % 2 = k % 2 := by
      have hmod2 : (k ^ 2 + 3 * (a + d) ^ 2) % 2 = 0 := by rw [hk_eq]; omega
      have hsq2 (n : ℕ) : n ^ 2 % 2 = n % 2 := by
        rw [Nat.pow_mod]
        have : n % 2 < 2 := Nat.mod_lt n (by decide)
        generalize n % 2 = r at this ⊢; interval_cases r <;> decide
      have : (k ^ 2 % 2 + 3 * ((a + d) ^ 2 % 2)) % 2 = 0 := by
        simpa [Nat.add_mod, Nat.mul_mod] using hmod2
      rw [hsq2, hsq2] at this
      omega
    have hk_lt : k < a + d := by
      have : k ^ 2 < (a + d) ^ 2 := by nlinarith only [hk_eq, ha, hd]
      nlinarith only [this]
    let r1 := (a + d + k) / 2
    let r2 := (a + d - k) / 2
    have hr12_sum : r1 + r2 = a + d := by dsimp [r1, r2]; omega
    have hr12_prod : r1 * r2 = a * (a + 2 * d) := by
      have h2r1 : 2 * r1 = a + d + k := by dsimp [r1]; omega
      have h2r2 : 2 * r2 = a + d - k := by dsimp [r2]; omega
      have h4 : (2 * r1) * (2 * r2) = 4 * (a * (a + 2 * d)) := by
        rw [h2r1, h2r2]
        zify [hk_lt.le]
        have hkZ : (k : ℤ) ^ 2 + 3 * ((a : ℤ) + d) ^ 2 = 4 * (d : ℤ) ^ 2 := by
          exact_mod_cast hk_eq
        linarith only [hkZ]
      have h4' : 4 * (r1 * r2) = 4 * (a * (a + 2 * d)) := by linarith only [h4]
      exact mul_left_cancel₀ (by decide : 4 ≠ 0) h4'
    set g1 := Nat.gcd a r1
    have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left r1 ha
    have hh1_dvd : g1 ∣ a := Nat.gcd_dvd_left a r1
    have hh0_dvd : g1 ∣ r1 := Nat.gcd_dvd_right a r1
    obtain ⟨h1, hh1⟩ := hh1_dvd
    obtain ⟨h0, hh0⟩ := hh0_dvd
    have hh1_pos : 0 < h1 := by nlinarith only [hh1, ha]
    have hcop_h : Nat.Coprime h1 h0 := by
      have h := Nat.gcd_mul_left g1 h1 h0
      rw [← hh1, ← hh0] at h
      exact Nat.coprime_iff_gcd_eq_one.mpr
        (mul_left_cancel₀ hg1_pos.ne' (by simpa [g1] using h.symm))
    have hcross : h1 * (a + 2 * d) = h0 * r2 := by
      apply mul_left_cancel₀ hg1_pos.ne'
      calc
        g1 * (h1 * (a + 2 * d)) = (g1 * h1) * (a + 2 * d) := by ring
        _ = a * (a + 2 * d) := by rw [← hh1]
        _ = r1 * r2 := hr12_prod.symm
        _ = g1 * (h0 * r2) := by rw [hh0]; ring
    have hh1_dvd_r2 : h1 ∣ r2 := hcop_h.dvd_of_dvd_mul_left ⟨a + 2 * d, hcross.symm⟩
    obtain ⟨g0, hg0⟩ := hh1_dvd_r2
    have hg0h0 : g0 * h0 = a + 2 * d := by
      apply mul_left_cancel₀ hh1_pos.ne'
      calc
        h1 * (g0 * h0) = h0 * (h1 * g0) := by ring
        _ = h0 * r2 := by rw [← hg0]
        _ = h1 * (a + 2 * d) := hcross.symm
    let g : ℤ[X] := C (g1 : ℤ) * X + C (g0 : ℤ)
    let h : ℤ[X] := C (h1 : ℤ) * X + C (h0 : ℤ)
    have hfac : f = g * h := by
      rw [hf_eq]
      dsimp [g, h]
      have haZ : (g1 : ℤ) * h1 = a := by exact_mod_cast hh1.symm
      have hadZ : (g1 : ℤ) * h0 + g0 * h1 = (a : ℤ) + d := by
        have h1Z : (g1 : ℤ) * h0 = r1 := by exact_mod_cast hh0.symm
        have h2Z : (h1 : ℤ) * g0 = r2 := by exact_mod_cast hg0.symm
        have hsZ : (r1 : ℤ) + r2 = (a : ℤ) + d := by exact_mod_cast hr12_sum
        linarith
      have hcZ : (g0 : ℤ) * h0 = (a : ℤ) + 2 * d := by exact_mod_cast hg0h0
      have : (C (g1 : ℤ) * X + C (g0 : ℤ)) * (C (h1 : ℤ) * X + C (h0 : ℤ)) =
          C ((g1 : ℤ) * h1) * X ^ 2 + C ((g1 : ℤ) * h0 + g0 * h1) * X +
            C ((g0 : ℤ) * h0) := by
        simp only [map_mul, map_add]; ring
      rw [this, haZ, hadZ, hcZ]
    have hg_deg : g.natDegree = 1 := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · dsimp [g]
        have h1 : (C (g1 : ℤ) * X).natDegree ≤ 1 := by
          simpa only [pow_one] using natDegree_C_mul_X_pow_le (g1 : ℤ) 1
        exact (natDegree_add_le _ _).trans (max_le h1 (by simp))
      · dsimp [g]
        rw [coeff_C_mul_X, coeff_C, ite_eq_left rfl, ite_eq_right (by decide), add_zero]
        exact_mod_cast hg1_pos.ne'
    have hh_deg : h.natDegree = 1 := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · dsimp [h]
        have h1 : (C (h1 : ℤ) * X).natDegree ≤ 1 := by
          simpa only [pow_one] using natDegree_C_mul_X_pow_le (h1 : ℤ) 1
        exact (natDegree_add_le _ _).trans (max_le h1 (by simp))
      · dsimp [h]
        rw [coeff_C_mul_X, coeff_C, ite_eq_left rfl, ite_eq_right (by decide), add_zero]
        exact_mod_cast hh1_pos.ne'
    intro hirr
    rcases hirr.isUnit_or_isUnit hfac with hgu | hhu
    · have := natDegree_eq_zero_of_isUnit hgu; omega
    · have := natDegree_eq_zero_of_isUnit hhu; omega

private theorem prime_mod_three_eq_one_of_sum_sq {a d k : ℕ} (hd : 2 ≤ d)
    (hcop : Nat.Coprime a d) (hk_eq : k ^ 2 + 3 * (a + d) ^ 2 = 4 * d ^ 2)
    {p : ℕ} (hp : p ∈ d.primeFactors) : p % 3 = 1 := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have hcop_yd : Nat.Coprime (a + d) d := by
    simpa [Nat.coprime_add_self_left] using hcop
  have hp_ny : ¬ p ∣ a + d := fun h ↦
    hpp.not_dvd_one (hcop_yd.gcd_eq_one ▸ Nat.dvd_gcd h hpd)
  have hne2 : p ≠ 2 := by
    rintro rfl
    have hy_odd : (a + d) % 2 = 1 := by
      by_contra h0
      exact hp_ny (Nat.dvd_of_mod_eq_zero (by omega))
    have h8 : (k ^ 2 + 3 * (a + d) ^ 2) % 8 = 0 := by
      obtain ⟨q, rfl⟩ := hpd
      rw [hk_eq, show 4 * (2 * q) ^ 2 = 8 * (2 * q ^ 2) by ring]; omega
    have hy2 : (a + d) ^ 2 % 8 = 1 := by
      have : (a + d) % 8 = 1 ∨ (a + d) % 8 = 3 ∨ (a + d) % 8 = 5 ∨ (a + d) % 8 = 7 := by omega
      rcases this with h | h | h | h <;> rw [Nat.pow_mod, h]
    have hk2 : k ^ 2 % 8 = 0 ∨ k ^ 2 % 8 = 1 ∨ k ^ 2 % 8 = 4 := by
      have : k % 8 < 8 := Nat.mod_lt k (by decide)
      rw [Nat.pow_mod]
      generalize k % 8 = r at this ⊢; interval_cases r <;> decide
    have h8' : (k ^ 2 % 8 + 3 * ((a + d) ^ 2 % 8)) % 8 = 0 := by
      simpa [Nat.add_mod, Nat.mul_mod] using h8
    rw [hy2] at h8'
    rcases hk2 with h | h | h <;> rw [h] at h8' <;> norm_num at h8'
  have hne3 : p ≠ 3 := by
    rintro rfl
    obtain ⟨q, rfl⟩ := hpd
    have h3k2 : 3 ∣ k ^ 2 := ⟨12 * q ^ 2 - (a + 3 * q) ^ 2, by
      have hle : (a + 3 * q) ^ 2 ≤ 12 * q ^ 2 := by nlinarith only [hk_eq]
      zify [hle]; linarith only [hk_eq]⟩
    have h3k : 3 ∣ k := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3k2
    obtain ⟨k', rfl⟩ := h3k
    have h3y2 : 3 ∣ (a + 3 * q) ^ 2 := ⟨4 * q ^ 2 - k' ^ 2, by
      have hle : k' ^ 2 ≤ 4 * q ^ 2 := by nlinarith only [hk_eq]
      zify [hle]; linarith only [hk_eq]⟩
    exact hp_ny ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3y2)
  have : Fact p.Prime := ⟨hpp⟩
  have hy_ne : ((a + d : ℕ) : ZMod p) ≠ 0 := by
    intro h
    exact hp_ny ((ZMod.natCast_eq_zero_iff (a + d) p).mp (by simpa using h))
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hne2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp this)
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
    exact hne3 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp this)
  have hmodp : ((k : ZMod p)) ^ 2 + 3 * ((a + d : ℕ) : ZMod p) ^ 2 = 0 := by
    have h1 : ((k ^ 2 + 3 * (a + d) ^ 2 : ℕ) : ZMod p) = ((4 * d ^ 2 : ℕ) : ZMod p) :=
      congrArg (Nat.cast : ℕ → ZMod p) hk_eq
    have hd0 : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd
    have hrhs : ((4 * d ^ 2 : ℕ) : ZMod p) = 0 := by
      push_cast; rw [hd0]; ring
    rw [hrhs] at h1
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h1
  let w : ZMod p := ((k : ZMod p) * ((a + d : ℕ) : ZMod p)⁻¹ - 1) * (2 : ZMod p)⁻¹
  have hw_quad : w ^ 2 + w + 1 = 0 := by
    dsimp [w]
    have h4 : (4 : ZMod p) *
        (((k : ZMod p) * ((a + d : ℕ) : ZMod p)⁻¹ - 1) * (2 : ZMod p)⁻¹) ^ 2 +
        (4 : ZMod p) *
        (((k : ZMod p) * ((a + d : ℕ) : ZMod p)⁻¹ - 1) * (2 : ZMod p)⁻¹) + 4 = 0 := by
      have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2_ne
      have hyinv : ((a + d : ℕ) : ZMod p) * ((a + d : ℕ) : ZMod p)⁻¹ = 1 :=
        mul_inv_cancel₀ hy_ne
      have hsq : ((k : ZMod p) * ((a + d : ℕ) : ZMod p)⁻¹) ^ 2 = -3 := by
        have hmul : ((a + d : ℕ) : ZMod p) ^ 2 *
            (((k : ZMod p) * ((a + d : ℕ) : ZMod p)⁻¹) ^ 2 + 3) = 0 := by
          calc
            _ = (k : ZMod p) ^ 2 * (((a + d : ℕ) : ZMod p) * ((a + d : ℕ) : ZMod p)⁻¹) ^ 2 +
                3 * ((a + d : ℕ) : ZMod p) ^ 2 := by ring
            _ = (k : ZMod p) ^ 2 + 3 * ((a + d : ℕ) : ZMod p) ^ 2 := by rw [hyinv]; ring
            _ = 0 := hmodp
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hy_ne))
      calc
        _ = ((k : ZMod p) * ((a + d : ℕ) : ZMod p)⁻¹ - 1) ^ 2 *
              ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 +
            2 * ((k : ZMod p) * ((a + d : ℕ) : ZMod p)⁻¹ - 1) *
              ((2 : ZMod p) * (2 : ZMod p)⁻¹) + 4 := by
          ring
        _ = ((k : ZMod p) * ((a + d : ℕ) : ZMod p)⁻¹) ^ 2 + 3 := by rw [h2inv]; ring
        _ = 0 := by rw [hsq]; ring
    have h4ne : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2_ne h2_ne
    have h4w : (4 : ZMod p) * (w ^ 2 + w + 1) = 0 := by linear_combination h4
    exact (mul_eq_zero.mp h4w).resolve_left h4ne
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_quad
  have hw1 : w ≠ 1 := fun h ↦ by
    rw [h] at hw_quad; norm_num at hw_quad; exact h3_ne hw_quad
  let u : (ZMod p)ˣ := Units.mk0 w hw0
  have hu3 : u ^ 3 = 1 := by
    apply Units.ext
    change w ^ 3 = 1
    linear_combination (w - 1) * hw_quad
  have hu1 : u ≠ 1 := fun h ↦ hw1 (congrArg Units.val h)
  have hord : orderOf u = 3 := by
    have hdvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
    rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd with h1 | h3
    · exact (hu1 (orderOf_eq_one_iff.mp h1)).elim
    · exact h3
  have hdvd_card : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [← hord]; exact orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hpp] at hdvd_card
  have := hpp.two_le
  omega

/-- **Reducible quadratics with coefficients in an arithmetic progression.** Let $d \ge 2$ be an
integer and, for a positive integer $a$, let $A_2(x) = ax^2 + (a + d)x + (a + 2d)$ in
$\mathbb{Z}[x]$. There is a positive integer $a$ coprime to $d$ for which $A_2$ is not
irreducible in $\mathbb{Z}[x]$ if and only if every prime divisor of $d$ is congruent to $1$
modulo $3$. In that case the number of positive integers $a$ coprime to $d$ for which $A_2$ is
not irreducible is exactly $2^{n-1}$, where $n$ is the number of distinct prime divisors of $d$.

Both hypotheses matter: without coprimality, $a = d = 7$ gives $A_2(x) = 7(x^2 + 2x + 3)$, which
is not irreducible in $\mathbb{Z}[x]$; and for $d = 1$ the prime condition holds vacuously while
$A_2$ is irreducible for every $a \ge 1$, its discriminant $-3a^2 - 6a + 1$ being negative.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Theorem 3
(`integers-2026-A92-thm-3`). -/
public theorem arithProgPoly_two_reducible_iff {d : ℕ} (hd : 2 ≤ d) :
    ((∃ a : ℕ, 0 < a ∧ Nat.Coprime a d ∧
        ¬ Irreducible (∑ i ∈ Finset.range 3, C ((a : ℤ) + i * d) * X ^ (2 - i))) ↔
      ∀ p ∈ d.primeFactors, p % 3 = 1) ∧
    ((∀ p ∈ d.primeFactors, p % 3 = 1) →
      {a : ℕ | 0 < a ∧ Nat.Coprime a d ∧
        ¬ Irreducible (∑ i ∈ Finset.range 3, C ((a : ℤ) + i * d) * X ^ (2 - i))}.ncard =
        2 ^ (d.primeFactors.card - 1)) := by
  have hd_pos : 0 < d := by omega
  let T : Set ℕ := {a : ℕ | 0 < a ∧ Nat.Coprime a d ∧
    ¬ Irreducible (∑ i ∈ Finset.range 3, C ((a : ℤ) + i * d) * X ^ (2 - i))}
  have hcount (hd3 : ∀ p ∈ d.primeFactors, p % 3 = 1) :
      T.ncard = 2 ^ (d.primeFactors.card - 1) := by
    classical
    -- Pick a splitting prime `π p` for each `p ∈ d.primeFactors`.
    have hsplit : ∀ p : {p // p ∈ d.primeFactors},
        ∃ π : Eisenstein, Prime π ∧ π.natNorm = p.1 ∧ π * π.conj = (p.1 : Eisenstein) ∧
          ¬ Associated π π.conj := fun p ↦
      Eisenstein.exists_prime_split (Nat.prime_of_mem_primeFactors p.2) (hd3 p.1 p.2)
    choose π hπ_prime hπ_norm hπ_mul hπ_na using hsplit
    let S : Set Eisenstein := {z | z.natNorm = d ^ 2 ∧ Nat.Coprime z.re.natAbs z.im.natAbs}
    let V : Set Eisenstein := {z | z ∈ S ∧ 0 < 2 * z.re - z.im ∧ (d : ℤ) < z.im}
    -- Step 1: `S` is in bijection with `units6 × ({p // p ∈ d.primeFactors} → Bool)`.
    let P_fn (b : {p // p ∈ d.primeFactors} → Bool) : Eisenstein :=
      ∏ p ∈ d.primeFactors.attach,
        (if b p then π p else (π p).conj) ^ (2 * d.factorization p.1)
    let Φ : ({u // u ∈ Eisenstein.units6} × ({p // p ∈ d.primeFactors} → Bool)) →
        Eisenstein :=
      fun ⟨u, b⟩ ↦ u.1 * P_fn b
    have hP_norm (b : {p // p ∈ d.primeFactors} → Bool) : (P_fn b).natNorm = d ^ 2 := by
      have hprod_norm : ∀ (s : Finset {p // p ∈ d.primeFactors})
          (g : {p // p ∈ d.primeFactors} → Eisenstein),
          (∏ p ∈ s, g p).natNorm = ∏ p ∈ s, (g p).natNorm := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => simp only [Finset.prod_empty]; decide
        | cons a s has ih =>
          rw [Finset.prod_cons, Finset.prod_cons, Eisenstein.natNorm_mul, ih]
      have hpow_norm (z : Eisenstein) (k : ℕ) : (z ^ k).natNorm = z.natNorm ^ k := by
        induction k with
        | zero => simp only [pow_zero]; decide
        | succ k ih => rw [pow_succ, pow_succ, Eisenstein.natNorm_mul, ih]
      dsimp [P_fn]
      rw [hprod_norm]
      have hterm (p : {p // p ∈ d.primeFactors}) :
          ((if b p then π p else (π p).conj) ^ (2 * d.factorization p.1)).natNorm =
            (p.1 ^ d.factorization p.1) ^ 2 := by
        rw [hpow_norm, mul_comm 2, pow_mul]
        split_ifs
        · rw [hπ_norm p]
        · rw [Eisenstein.natNorm_conj, hπ_norm p]
      simp_rw [hterm]
      have hfac := Nat.prod_factorization_pow_eq_self hd_pos.ne'
      have hprod_eq : ∏ p ∈ d.primeFactors.attach, p.1 ^ d.factorization p.1 = d := by
        rw [Finset.prod_attach d.primeFactors (fun p ↦ p ^ d.factorization p)]
        simpa [Finsupp.prod, Nat.support_factorization] using hfac
      calc
        ∏ p ∈ d.primeFactors.attach, (p.1 ^ d.factorization p.1) ^ 2
            = (∏ p ∈ d.primeFactors.attach, p.1 ^ d.factorization p.1) ^ 2 := by
              rw [Finset.prod_pow]
        _ = d ^ 2 := by rw [hprod_eq]
    have hP_dvd_iff (b : {p // p ∈ d.primeFactors} → Bool) (q : {p // p ∈ d.primeFactors}) :
        (π q ∣ P_fn b ↔ b q = true) ∧ ((π q).conj ∣ P_fn b ↔ b q = false) := by
      have hdiff (p : {p // p ∈ d.primeFactors}) (hpq : p ≠ q) :
          ¬ π q ∣ (if b p then π p else (π p).conj) ∧
          ¬ (π q).conj ∣ (if b p then π p else (π p).conj) := by
        have hne_val : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
        have h_of_norm (x y : Eisenstein) (hx : x.natNorm = q.1) (hy : y.natNorm = p.1) :
            ¬ x ∣ y := by
          rintro ⟨c, hc⟩
          have hn := congrArg Eisenstein.natNorm hc
          rw [Eisenstein.natNorm_mul, hx, hy] at hn
          have hqp : q.1 ∣ p.1 := ⟨c.natNorm, hn⟩
          exact hne_val ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors q.2)
            (Nat.prime_of_mem_primeFactors p.2)).mp hqp).symm
        constructor
        · apply h_of_norm _ _ (hπ_norm q)
          split_ifs <;> simp [hπ_norm, Eisenstein.natNorm_conj]
        · apply h_of_norm _ _ (by rw [Eisenstein.natNorm_conj, hπ_norm q])
          split_ifs <;> simp [hπ_norm, Eisenstein.natNorm_conj]
      have hna_dvd : ¬ π q ∣ (π q).conj ∧ ¬ (π q).conj ∣ π q := by
        constructor
        · rintro ⟨c, hc⟩
          have hn := congrArg Eisenstein.natNorm hc
          rw [Eisenstein.natNorm_conj, Eisenstein.natNorm_mul] at hn
          have hc1 : c.natNorm = 1 :=
            mul_left_cancel₀ (Nat.prime_of_mem_primeFactors q.2).ne_zero
              (by rw [hπ_norm q] at hn; linarith)
          exact hπ_na q ⟨((Eisenstein.isUnit_iff_natNorm_eq_one c).mpr hc1).unit, hc.symm⟩
        · rintro ⟨c, hc⟩
          have hn := congrArg Eisenstein.natNorm hc
          rw [Eisenstein.natNorm_mul, Eisenstein.natNorm_conj] at hn
          have hc1 : c.natNorm = 1 :=
            mul_left_cancel₀ (Nat.prime_of_mem_primeFactors q.2).ne_zero
              (by rw [hπ_norm q] at hn; linarith)
          exact hπ_na q (Associated.symm
            ⟨((Eisenstein.isUnit_iff_natNorm_eq_one c).mpr hc1).unit, hc.symm⟩)
      have he_pos : 0 < 2 * d.factorization q.1 := by
        have : 0 < d.factorization q.1 :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
            have hq2 := q.2; simp [Nat.support_factorization]))
        omega
      constructor
      · constructor
        · intro hdvd
          obtain ⟨p, _, hp_dvd⟩ := Eisenstein.prime_dvd_finset_prod (hπ_prime q) _ _ hdvd
          have hp_dvd' := (hπ_prime q).dvd_of_dvd_pow hp_dvd
          by_cases hpq : p = q
          · subst hpq
            cases hbq : b p
            · rw [hbq] at hp_dvd'; exact (hna_dvd.1 hp_dvd').elim
            · rfl
          · exact ((hdiff p hpq).1 hp_dvd').elim
        · intro hbq
          have hmem : q ∈ d.primeFactors.attach := Finset.mem_attach _ q
          refine (dvd_pow_self (π q) he_pos.ne').trans ?_
          rw [show (π q) ^ (2 * d.factorization q.1) =
            (if b q then π q else (π q).conj) ^ (2 * d.factorization q.1) by simp [hbq]]
          exact Finset.dvd_prod_of_mem _ hmem
      · constructor
        · intro hdvd
          have hpr_c : Prime (π q).conj := Eisenstein.prime_conj_iff.mpr (hπ_prime q)
          obtain ⟨p, _, hp_dvd⟩ := Eisenstein.prime_dvd_finset_prod hpr_c _ _ hdvd
          have hp_dvd' := hpr_c.dvd_of_dvd_pow hp_dvd
          by_cases hpq : p = q
          · subst hpq
            cases hbq : b p
            · rfl
            · rw [hbq] at hp_dvd'; exact (hna_dvd.2 hp_dvd').elim
          · exact ((hdiff p hpq).2 hp_dvd').elim
        · intro hbq
          have hmem : q ∈ d.primeFactors.attach := Finset.mem_attach _ q
          refine (dvd_pow_self (π q).conj he_pos.ne').trans ?_
          rw [show (π q).conj ^ (2 * d.factorization q.1) =
            (if b q then π q else (π q).conj) ^ (2 * d.factorization q.1) by simp [hbq]]
          exact Finset.dvd_prod_of_mem _ hmem
    have hΦ_mem (x : {u // u ∈ Eisenstein.units6} × ({p // p ∈ d.primeFactors} → Bool)) :
        Φ x ∈ S := by
      rcases x with ⟨u, b⟩
      have hu_norm : u.1.natNorm = 1 :=
        (Eisenstein.isUnit_iff_natNorm_eq_one u.1).mp ((Eisenstein.mem_units6_iff u.1).mp u.2)
      have hnorm : (Φ (u, b)).natNorm = d ^ 2 := by
        dsimp [Φ]; rw [Eisenstein.natNorm_mul, hu_norm, one_mul, hP_norm b]
      refine ⟨hnorm,
        (Eisenstein.primitive_iff_no_prime_dvd hd_pos hnorm).mpr fun p hp hpz ↦ ?_⟩
      let q : {p // p ∈ d.primeFactors} := ⟨p, hp⟩
      have hq_dvd : (p : Eisenstein) ∣ P_fn b := by
        obtain ⟨c, hc⟩ := hpz
        refine ⟨u.1.conj * c, ?_⟩
        dsimp [Φ] at hc
        calc
          P_fn b = u.1.conj * (u.1 * P_fn b) := by
            rw [← mul_assoc, Eisenstein.conj_mul_unit u.2, one_mul]
          _ = (p : Eisenstein) * (u.1.conj * c) := by rw [hc]; ring
      have h1 : π q ∣ P_fn b := (hπ_mul q ▸ dvd_mul_right (π q) (π q).conj).trans hq_dvd
      have h2 : (π q).conj ∣ P_fn b :=
        (hπ_mul q ▸ dvd_mul_left (π q).conj (π q)).trans hq_dvd
      have hb1 : b q = true := (hP_dvd_iff b q).1.mp h1
      have hb2 : b q = false := (hP_dvd_iff b q).2.mp h2
      rw [hb1] at hb2; exact Bool.noConfusion hb2
    have hΦ_inj : Function.Injective Φ := by
      rintro ⟨u1, b1⟩ ⟨u2, b2⟩ heq
      have hb : b1 = b2 := by
        funext q
        have hiff : π q ∣ P_fn b1 ↔ π q ∣ P_fn b2 := by
          constructor <;> intro h
          · obtain ⟨c, hc⟩ := h
            refine ⟨u2.1.conj * u1.1 * c, ?_⟩
            dsimp [Φ] at heq
            calc
              P_fn b2 = u2.1.conj * (u2.1 * P_fn b2) := by
                rw [← mul_assoc, Eisenstein.conj_mul_unit u2.2, one_mul]
              _ = u2.1.conj * (u1.1 * P_fn b1) := by rw [← heq]
              _ = π q * (u2.1.conj * u1.1 * c) := by rw [hc]; ring
          · obtain ⟨c, hc⟩ := h
            refine ⟨u1.1.conj * u2.1 * c, ?_⟩
            dsimp [Φ] at heq
            calc
              P_fn b1 = u1.1.conj * (u1.1 * P_fn b1) := by
                rw [← mul_assoc, Eisenstein.conj_mul_unit u1.2, one_mul]
              _ = u1.1.conj * (u2.1 * P_fn b2) := by rw [heq]
              _ = π q * (u1.1.conj * u2.1 * c) := by rw [hc]; ring
        rw [(hP_dvd_iff b1 q).1, (hP_dvd_iff b2 q).1] at hiff
        cases h1 : b1 q <;> cases h2 : b2 q <;> simp_all
      subst hb
      have hPne : P_fn b1 ≠ 0 := by
        intro h0
        have := hP_norm b1
        rw [h0, show (0 : Eisenstein).natNorm = 0 by decide] at this
        have : 0 < d ^ 2 := pow_pos hd_pos 2
        omega
      have hu : u1 = u2 := Subtype.ext (mul_right_cancel₀ hPne heq)
      exact Prod.ext hu rfl
    have hΦ_surj : ∀ z ∈ S, ∃ x, Φ x = z := by
      intro z hz
      have hno := (Eisenstein.primitive_iff_no_prime_dvd hd_pos hz.1).mp hz.2
      let b : {p // p ∈ d.primeFactors} → Bool := fun q ↦ decide (π q ∣ z)
      have hzz : z * z.conj = (d : Eisenstein) ^ 2 := by
        rw [Eisenstein.mul_conj, ← Eisenstein.norm_eq_natNorm, hz.1]
        ext <;> simp [pow_two]
      have hdvd_each (q : {p // p ∈ d.primeFactors}) :
          (if b q then π q else (π q).conj) ^ (2 * d.factorization q.1) ∣ z := by
        have hq_pow_d : (q.1 : ℕ) ^ d.factorization q.1 ∣ d := Nat.ordProj_dvd d q.1
        obtain ⟨m, hm⟩ := hq_pow_d
        have hpow_dvd_d2 : (q.1 : Eisenstein) ^ (2 * d.factorization q.1) ∣ z * z.conj := by
          rw [hzz]
          refine ⟨(m : Eisenstein) ^ 2, ?_⟩
          have hmE : (d : Eisenstein) = (q.1 : Eisenstein) ^ d.factorization q.1 *
              (m : Eisenstein) := by
            have := congrArg (Nat.cast : ℕ → Eisenstein) hm
            simpa only [Nat.cast_mul, Nat.cast_pow] using this
          rw [hmE, mul_pow, ← pow_mul, mul_comm (d.factorization q.1) 2]
        rw [← hπ_mul q, mul_pow] at hpow_dvd_d2
        by_cases hπz : π q ∣ z
        · have hbq : b q = true := decide_eq_true hπz
          simp only [hbq, ↓reduceIte]
          have hnc : ¬ (π q).conj ∣ z := by
            intro hcz
            have hcop_π : IsCoprime (π q) (π q).conj :=
              Eisenstein.coprime_of_not_associated (hπ_prime q)
                (Eisenstein.prime_conj_iff.mpr (hπ_prime q)) (hπ_na q)
            have hmul_dvd : π q * (π q).conj ∣ z := hcop_π.mul_dvd hπz hcz
            rw [hπ_mul q] at hmul_dvd
            exact hno q.1 q.2 hmul_dvd
          have hnb : ¬ π q ∣ z.conj := fun h ↦
            hnc (Eisenstein.dvd_conj_iff.mp (by rwa [Eisenstein.conj_conj]))
          exact Eisenstein.prime_pow_dvd_of_dvd_mul (hπ_prime q) _ hnb
            ((dvd_mul_right _ _).trans hpow_dvd_d2)
        · have hbq : b q = false := decide_eq_false hπz
          simp only [hbq, Bool.false_eq_true, ↓reduceIte]
          have hnb : ¬ (π q).conj ∣ z.conj := fun h ↦ hπz (Eisenstein.dvd_conj_iff.mp h)
          exact Eisenstein.prime_pow_dvd_of_dvd_mul (Eisenstein.prime_conj_iff.mpr (hπ_prime q))
            _ hnb ((dvd_mul_left _ _).trans hpow_dvd_d2)
      have hP_dvd : P_fn b ∣ z := by
        dsimp [P_fn]
        apply Finset.prod_dvd_of_coprime
        · intro p _ q _ hpq
          have hne_val : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
          have hpr1 : Prime (if b p then π p else (π p).conj) := by
            split_ifs
            · exact hπ_prime p
            · exact Eisenstein.prime_conj_iff.mpr (hπ_prime p)
          have hpr2 : Prime (if b q then π q else (π q).conj) := by
            split_ifs
            · exact hπ_prime q
            · exact Eisenstein.prime_conj_iff.mpr (hπ_prime q)
          have hna_pq : ¬ Associated (if b p then π p else (π p).conj)
              (if b q then π q else (π q).conj) := by
            rintro ⟨u, hu⟩
            have hn := congrArg Eisenstein.natNorm hu
            rw [Eisenstein.natNorm_mul,
              (Eisenstein.isUnit_iff_natNorm_eq_one _).mp u.isUnit, mul_one] at hn
            have hn1 : (if b p then π p else (π p).conj).natNorm = p.1 := by
              split_ifs <;> simp [hπ_norm, Eisenstein.natNorm_conj]
            have hn2 : (if b q then π q else (π q).conj).natNorm = q.1 := by
              split_ifs <;> simp [hπ_norm, Eisenstein.natNorm_conj]
            exact hne_val (hn1.symm.trans (hn.trans hn2))
          exact ((Eisenstein.coprime_of_not_associated hpr1 hpr2 hna_pq).pow_left).pow_right
        · intro q _; exact hdvd_each q
      obtain ⟨u, hu⟩ := hP_dvd
      have hu_norm : u.natNorm = 1 := by
        have hn := congrArg Eisenstein.natNorm hu
        rw [Eisenstein.natNorm_mul, hP_norm b, hz.1] at hn
        exact mul_left_cancel₀ (pow_ne_zero 2 hd_pos.ne') (by nlinarith)
      have hu6 : u ∈ Eisenstein.units6 :=
        (Eisenstein.mem_units6_iff u).mpr ((Eisenstein.isUnit_iff_natNorm_eq_one u).mpr hu_norm)
      exact ⟨(⟨u, hu6⟩, b), by dsimp [Φ]; rw [mul_comm, ← hu]⟩
    have hS_card : S.ncard = 6 * 2 ^ d.primeFactors.card := by
      have hS_eq : S = Set.range Φ := by
        ext z; exact ⟨fun hz ↦ hΦ_surj z hz, fun ⟨x, hx⟩ ↦ hx ▸ hΦ_mem x⟩
      rw [hS_eq, Set.ncard_range_of_injective hΦ_inj, Nat.card_prod]
      have h1 : Nat.card {u // u ∈ Eisenstein.units6} = 6 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe, Eisenstein.card_units6]
      have h2 : Nat.card ({p // p ∈ d.primeFactors} → Bool) = 2 ^ d.primeFactors.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      rw [h1, h2]
    -- Step 2: `S` is in bijection with `(units6 × Bool) × V`, so `12 * V.ncard = S.ncard`.
    have hS_fin : S.Finite := by
      have hS_eq : S = Set.range Φ := by
        ext z; exact ⟨fun hz ↦ hΦ_surj z hz, fun ⟨x, hx⟩ ↦ hx ▸ hΦ_mem x⟩
      rw [hS_eq]; exact Set.finite_range Φ
    have hV_fin : V.Finite := hS_fin.subset (fun _ hz ↦ hz.1)
    let act (u : Eisenstein) (c : Bool) (z : Eisenstein) : Eisenstein :=
      if c then u * z else u * z.conj
    have hact_mem {u : Eisenstein} (hu : u ∈ Eisenstein.units6) (c : Bool) {z : Eisenstein}
        (hz : z ∈ S) : act u c z ∈ S := by
      have hu_norm : u.natNorm = 1 :=
        (Eisenstein.isUnit_iff_natNorm_eq_one u).mp ((Eisenstein.mem_units6_iff u).mp hu)
      have hnorm : (act u c z).natNorm = d ^ 2 := by
        dsimp [act]
        split_ifs
        · rw [Eisenstein.natNorm_mul, hu_norm, one_mul, hz.1]
        · rw [Eisenstein.natNorm_mul, hu_norm, one_mul, Eisenstein.natNorm_conj, hz.1]
      refine ⟨hnorm,
        (Eisenstein.primitive_iff_no_prime_dvd hd_pos hnorm).mpr fun p hp hpz ↦ ?_⟩
      have hno := (Eisenstein.primitive_iff_no_prime_dvd hd_pos hz.1).mp hz.2 p hp
      have hp_orig : (p : Eisenstein) ∣ (if c then z else z.conj) := by
        obtain ⟨w, hw⟩ := hpz
        refine ⟨u.conj * w, ?_⟩
        dsimp [act] at hw
        have hw' : u * (if c then z else z.conj) = (p : Eisenstein) * w := by
          split_ifs at hw ⊢ <;> exact hw
        calc
          (if c then z else z.conj) = u.conj * (u * (if c then z else z.conj)) := by
            rw [← mul_assoc, Eisenstein.conj_mul_unit hu, one_mul]
          _ = (p : Eisenstein) * (u.conj * w) := by rw [hw']; ring
      cases c
      · exact hno (Eisenstein.dvd_conj_iff.mp (by simpa [Eisenstein.conj_natCast] using hp_orig))
      · exact hno (by simpa using hp_orig)
    have hV_iff_abs {z : Eisenstein} (hz : z ∈ S) :
        z ∈ V ↔ 0 < 2 * z.re - z.im ∧ 2 * z.re - z.im < z.im := by
      have h4 : (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 = 4 * (d : ℤ) ^ 2 := by
        have h1 : (z.natNorm : ℤ) = (d : ℤ) ^ 2 := by exact_mod_cast hz.1
        rw [Eisenstein.norm_eq_natNorm] at h1
        dsimp [Eisenstein.norm] at h1
        linarith
      constructor
      · rintro ⟨_, hk, hy⟩
        refine ⟨hk, ?_⟩
        have : (2 * z.re - z.im) ^ 2 < z.im ^ 2 := by nlinarith [h4, hy, hd_pos]
        nlinarith [hk, hy]
      · rintro ⟨hk, hlt⟩
        refine ⟨hz, hk, ?_⟩
        have : (d : ℤ) ^ 2 < z.im ^ 2 := by nlinarith [h4, hk, hlt]
        nlinarith [hk, hlt, hd_pos]
    have hV_unique {z : Eisenstein} (hz : z ∈ V) {u : Eisenstein} (hu : u ∈ Eisenstein.units6)
        (c : Bool) (hmem : act u c z ∈ V) : u = 1 ∧ c = true := by
      have ⟨hk, hlt⟩ := (hV_iff_abs hz.1).mp hz
      have ⟨hk', hlt'⟩ := (hV_iff_abs (hact_mem hu c hz.1)).mp hmem
      simp only [Eisenstein.units6, Finset.mem_insert, Finset.mem_singleton] at hu
      cases c <;> rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [act, Bool.false_eq_true, ↓reduceIte, Eisenstein.conj_re, Eisenstein.conj_im,
          Eisenstein.mul_re, Eisenstein.mul_im] at hk' hlt'
      all_goals first | exact ⟨rfl, rfl⟩ | omega
    have hS_no_boundary {w : Eisenstein} (hw : w ∈ S) :
        2 * w.re - w.im ≠ 0 ∧ w.im ≠ 0 ∧ |2 * w.re - w.im| ≠ |w.im| ∧
        |2 * w.re - w.im| ≠ 3 * |w.im| := by
      have h4 : (2 * w.re - w.im) ^ 2 + 3 * w.im ^ 2 = 4 * (d : ℤ) ^ 2 := by
        have h1 : (w.natNorm : ℤ) = (d : ℤ) ^ 2 := by exact_mod_cast hw.1
        rw [Eisenstein.norm_eq_natNorm] at h1
        dsimp [Eisenstein.norm] at h1
        linarith
      have hno3 (x y : ℕ) (hx : 0 < x) : 3 * x ^ 2 ≠ y ^ 2 := by
        intro h
        have hfac := congrArg (fun n : ℕ ↦ n.factorization 3) h
        have hy0 : y ≠ 0 := by intro h0; rw [h0] at h; nlinarith [pow_pos hx 2]
        rw [Nat.factorization_mul (by decide) (pow_ne_zero 2 hx.ne'), Finsupp.add_apply,
          Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
          smul_eq_mul, smul_eq_mul, Nat.Prime.factorization_self (by decide : Nat.Prime 3)] at hfac
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hk0
        rw [hk0] at h4
        have him_pos : 0 < w.im.natAbs := by
          by_contra h0; have : w.im = 0 := Int.natAbs_eq_zero.mp (by omega)
          rw [this] at h4; nlinarith [hd_pos]
        have hN : 3 * w.im.natAbs ^ 2 = (2 * d) ^ 2 := by
          have : 3 * (w.im.natAbs : ℤ) ^ 2 = (2 * (d : ℤ)) ^ 2 := by
            rw [Int.natAbs_sq]; linarith
          exact_mod_cast this
        exact hno3 _ _ him_pos hN
      · intro him0
        rw [him0] at h4
        have hre : w.re.natAbs = d := by
          have : (w.re.natAbs : ℤ) ^ 2 = (d : ℤ) ^ 2 := by rw [Int.natAbs_sq]; linarith
          have hN : w.re.natAbs ^ 2 = d ^ 2 := by exact_mod_cast this
          exact Nat.pow_left_injective (by decide : 2 ≠ 0) hN
        have hcop := hw.2
        rw [him0, Int.natAbs_zero, Nat.coprime_zero_right, hre] at hcop
        omega
      · intro heq
        have hsq : (2 * w.re - w.im) ^ 2 = w.im ^ 2 := by
          rw [← sq_abs (2 * w.re - w.im), ← sq_abs w.im, heq]
        have him : w.im.natAbs = d := by
          have : (w.im.natAbs : ℤ) ^ 2 = (d : ℤ) ^ 2 := by rw [Int.natAbs_sq]; linarith
          have hN : w.im.natAbs ^ 2 = d ^ 2 := by exact_mod_cast this
          exact Nat.pow_left_injective (by decide : 2 ≠ 0) hN
        have hre : w.re.natAbs = d ∨ w.re.natAbs = 0 := by
          have : (w.re : ℤ) * (w.re - w.im) = 0 := by nlinarith [hsq]
          rcases mul_eq_zero.mp this with h0 | h0
          · right; simp [h0]
          · left; rw [sub_eq_zero.mp h0, him]
        have hcop := hw.2
        rcases hre with h | h
        · rw [h, him, Nat.coprime_self] at hcop; omega
        · rw [h, him, Nat.coprime_zero_left] at hcop; omega
      · intro heq
        have hsq : (2 * w.re - w.im) ^ 2 = 9 * w.im ^ 2 := by
          have := congrArg (· ^ 2) heq
          rw [sq_abs, mul_pow, sq_abs] at this; linarith
        have him_pos : 0 < w.im.natAbs := by
          by_contra h0; have : w.im = 0 := Int.natAbs_eq_zero.mp (by omega)
          rw [this] at hsq h4; nlinarith [hd_pos]
        have hN : 3 * w.im.natAbs ^ 2 = d ^ 2 := by
          have : 3 * (w.im.natAbs : ℤ) ^ 2 = (d : ℤ) ^ 2 := by rw [Int.natAbs_sq]; linarith
          exact_mod_cast this
        exact hno3 _ _ him_pos hN
    let Ψ : ({u // u ∈ Eisenstein.units6} × Bool) × {z // z ∈ V} → Eisenstein :=
      fun ⟨⟨u, c⟩, z⟩ ↦ act u.1 c z.1
    have hΨ_inj : Function.Injective Ψ := by
      rintro ⟨⟨u1, c1⟩, z1⟩ ⟨⟨u2, c2⟩, z2⟩ heq
      dsimp [Ψ] at heq
      have hmul_mem (x y : Eisenstein) (hx : x ∈ Eisenstein.units6)
          (hy : y ∈ Eisenstein.units6) :
          x * y ∈ Eisenstein.units6 :=
        (Eisenstein.mem_units6_iff _).mpr (((Eisenstein.mem_units6_iff _).mp hx).mul
          ((Eisenstein.mem_units6_iff _).mp hy))
      have hconj_mem (x : Eisenstein) (hx : x ∈ Eisenstein.units6) :
          x.conj ∈ Eisenstein.units6 :=
        (Eisenstein.mem_units6_iff _).mpr ((Eisenstein.isUnit_iff_natNorm_eq_one _).mpr
          (by
            rw [Eisenstein.natNorm_conj]
            exact (Eisenstein.isUnit_iff_natNorm_eq_one x).mp
              ((Eisenstein.mem_units6_iff x).mp hx)))
      cases c1 <;> cases c2
      · have hz1 : z1.1 = act (u1.1.conj * u2.1).conj true z2.1 := by
          dsimp [act] at heq ⊢
          have h1 : z1.1.conj = u1.1.conj * (u2.1 * z2.1.conj) := by
            calc
              z1.1.conj = u1.1.conj * (u1.1 * z1.1.conj) := by
                rw [← mul_assoc, Eisenstein.conj_mul_unit u1.2, one_mul]
              _ = _ := by rw [heq]
          have h2 := congrArg Eisenstein.conj h1
          simpa [Eisenstein.conj_conj, Eisenstein.conj_mul, mul_assoc] using h2
        have huniq := hV_unique z2.2 (hconj_mem _ (hmul_mem _ _ (hconj_mem _ u1.2) u2.2)) true
          (hz1 ▸ z1.2)
        have hu : u1 = u2 := by
          apply Subtype.ext
          have h1 : u1.1.conj * u2.1 = 1 := by
            have := congrArg Eisenstein.conj huniq.1
            simpa [Eisenstein.conj_conj, show (1 : Eisenstein).conj = 1 by decide] using this
          calc
            u1.1 = u1.1 * (u1.1.conj * u2.1) := by rw [h1, mul_one]
            _ = u2.1 := by rw [← mul_assoc, Eisenstein.unit_mul_conj u1.2, one_mul]
        have hz : z1 = z2 := Subtype.ext (by rw [hz1, huniq.1]; dsimp [act]; simp)
        exact Prod.ext (Prod.ext hu rfl) hz
      · have hz1 : z1.1 = act (u1.1.conj * u2.1).conj false z2.1 := by
          dsimp [act] at heq ⊢
          have h1 : z1.1.conj = u1.1.conj * (u2.1 * z2.1) := by
            calc
              z1.1.conj = u1.1.conj * (u1.1 * z1.1.conj) := by
                rw [← mul_assoc, Eisenstein.conj_mul_unit u1.2, one_mul]
              _ = _ := by rw [heq]
          have h2 := congrArg Eisenstein.conj h1
          simpa [Eisenstein.conj_conj, Eisenstein.conj_mul, mul_assoc] using h2
        have huniq := hV_unique z2.2 (hconj_mem _ (hmul_mem _ _ (hconj_mem _ u1.2) u2.2)) false
          (hz1 ▸ z1.2)
        exact Bool.noConfusion huniq.2
      · have hz1 : z1.1 = act (u1.1.conj * u2.1) false z2.1 := by
          dsimp [act] at heq ⊢
          calc
            z1.1 = u1.1.conj * (u1.1 * z1.1) := by
              rw [← mul_assoc, Eisenstein.conj_mul_unit u1.2, one_mul]
            _ = _ := by rw [heq, mul_assoc]
        have huniq := hV_unique z2.2 (hmul_mem _ _ (hconj_mem _ u1.2) u2.2) false (hz1 ▸ z1.2)
        exact Bool.noConfusion huniq.2
      · have hz1 : z1.1 = act (u1.1.conj * u2.1) true z2.1 := by
          dsimp [act] at heq ⊢
          calc
            z1.1 = u1.1.conj * (u1.1 * z1.1) := by
              rw [← mul_assoc, Eisenstein.conj_mul_unit u1.2, one_mul]
            _ = _ := by rw [heq, mul_assoc]
        have huniq := hV_unique z2.2 (hmul_mem _ _ (hconj_mem _ u1.2) u2.2) true (hz1 ▸ z1.2)
        have hu : u1 = u2 := Subtype.ext (by
          calc
            u1.1 = u1.1 * (u1.1.conj * u2.1) := by rw [huniq.1, mul_one]
            _ = u2.1 := by rw [← mul_assoc, Eisenstein.unit_mul_conj u1.2, one_mul])
        have hz : z1 = z2 := Subtype.ext (by rw [hz1, huniq.1]; dsimp [act]; simp)
        exact Prod.ext (Prod.ext hu rfl) hz
    have hΨ_surj : ∀ w ∈ S, ∃ x, Ψ x = w := by
      intro w hw
      obtain ⟨hk0, hy0, hne1, hne3⟩ := hS_no_boundary hw
      have hex : ∃ u ∈ Eisenstein.units6, ∃ c : Bool, act u c w ∈ V := by
        have hcheck (u : Eisenstein) (hu : u ∈ Eisenstein.units6) (c : Bool)
            (h1 : 0 < 2 * (act u c w).re - (act u c w).im)
            (h2 : 2 * (act u c w).re - (act u c w).im < (act u c w).im) :
            ∃ u' ∈ Eisenstein.units6, ∃ c' : Bool, act u' c' w ∈ V :=
          ⟨u, hu, c, (hV_iff_abs (hact_mem hu c hw)).mpr ⟨h1, h2⟩⟩
        rcases Eisenstein.sector_cases (2 * w.re - w.im) w.im hk0 hy0 hne1 hne3 with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hcheck ⟨1, 0⟩ (by decide) true (by simp [act]; omega) (by simp [act]; omega)
        · exact hcheck ⟨-1, 0⟩ (by decide) true (by simp [act]; omega) (by simp [act]; omega)
        · exact hcheck ⟨1, 0⟩ (by decide) false (by simp [act]; omega) (by simp [act]; omega)
        · exact hcheck ⟨-1, 0⟩ (by decide) false (by simp [act]; omega) (by simp [act]; omega)
        · exact hcheck ⟨0, 1⟩ (by decide) true (by simp [act]; omega) (by simp [act]; omega)
        · exact hcheck ⟨0, -1⟩ (by decide) true (by simp [act]; omega) (by simp [act]; omega)
        · exact hcheck ⟨-1, -1⟩ (by decide) true (by simp [act]; omega) (by simp [act]; omega)
        · exact hcheck ⟨1, 1⟩ (by decide) true (by simp [act]; omega) (by simp [act]; omega)
        · exact hcheck ⟨0, 1⟩ (by decide) false (by simp [act]; omega) (by simp [act]; omega)
        · exact hcheck ⟨0, -1⟩ (by decide) false (by simp [act]; omega) (by simp [act]; omega)
        · exact hcheck ⟨1, 1⟩ (by decide) false (by simp [act]; omega) (by simp [act]; omega)
        · exact hcheck ⟨-1, -1⟩ (by decide) false (by simp [act]; omega) (by simp [act]; omega)
      obtain ⟨u, hu, c, hz⟩ := hex
      cases c
      · refine ⟨((⟨u, hu⟩, false), ⟨act u false w, hz⟩), ?_⟩
        dsimp [Ψ, act]
        rw [Eisenstein.conj_mul, Eisenstein.conj_conj, ← mul_assoc,
          Eisenstein.unit_mul_conj hu, one_mul]
      · have huc_mem : u.conj ∈ Eisenstein.units6 :=
          (Eisenstein.mem_units6_iff _).mpr ((Eisenstein.isUnit_iff_natNorm_eq_one _).mpr
            (by
              rw [Eisenstein.natNorm_conj]
              exact (Eisenstein.isUnit_iff_natNorm_eq_one u).mp
                ((Eisenstein.mem_units6_iff u).mp hu)))
        refine ⟨((⟨u.conj, huc_mem⟩, true), ⟨act u true w, hz⟩), ?_⟩
        dsimp [Ψ, act]
        rw [← mul_assoc, Eisenstein.conj_mul_unit hu, one_mul]
    have hV_card : 12 * V.ncard = S.ncard := by
      have hS_eq : S = Set.range Ψ := by
        ext w
        exact ⟨fun hw ↦ hΨ_surj w hw,
          fun ⟨⟨⟨u, c⟩, z⟩, hw⟩ ↦ hw ▸ hact_mem u.2 c z.2.1⟩
      have : Finite {z // z ∈ V} := hV_fin.to_subtype
      rw [hS_eq, Set.ncard_range_of_injective hΨ_inj, Nat.card_prod, Nat.card_prod,
        Nat.card_coe_set_eq]
      have h1 : Nat.card {u // u ∈ Eisenstein.units6} = 6 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe, Eisenstein.card_units6]
      have h2 : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
      rw [h1, h2]
    -- Step 3: `V` is in bijection with `T` via `z ↦ (z.im - d).toNat`.
    let θ : {z // z ∈ V} → ℕ := fun z ↦ (z.1.im - d).toNat
    have hθ_mem (z : {z // z ∈ V}) : θ z ∈ T := by
      have hzk : 0 < 2 * z.1.re - z.1.im := z.2.2.1
      have hzy : (d : ℤ) < z.1.im := z.2.2.2
      have ha_pos : 0 < θ z := by dsimp [θ]; omega
      have ha_eq : (θ z : ℤ) + d = z.1.im := by dsimp [θ]; omega
      have h4 : (2 * z.1.re - z.1.im) ^ 2 + 3 * z.1.im ^ 2 = 4 * (d : ℤ) ^ 2 := by
        have h1 : (z.1.natNorm : ℤ) = (d : ℤ) ^ 2 := by exact_mod_cast z.2.1.1
        rw [Eisenstein.norm_eq_natNorm] at h1
        dsimp [Eisenstein.norm] at h1
        linarith
      have hcop_ad : Nat.Coprime (θ z) d := by
        have hcop_yd : Nat.Coprime (θ z + d) d := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
          have hpy : (p : ℤ) ∣ z.1.im := by
            rw [← ha_eq]; exact_mod_cast hpg.trans (Nat.gcd_dvd_left ..)
          have hpd : (p : ℤ) ∣ d := by exact_mod_cast hpg.trans (Nat.gcd_dvd_right ..)
          have hpre2 : (p : ℤ) ∣ z.1.re ^ 2 := by
            have h1 : (z.1.re) ^ 2 = (d : ℤ) ^ 2 + z.1.re * z.1.im - z.1.im ^ 2 := by linarith
            rw [h1]
            exact dvd_sub (dvd_add (dvd_pow hpd (by decide)) (dvd_mul_of_dvd_right hpy _))
              (dvd_pow hpy (by decide))
          have hpre : p ∣ z.1.re.natAbs := by
            have h1 : p ∣ (z.1.re ^ 2).natAbs :=
              Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpre2)
            rw [Int.natAbs_pow] at h1
            exact hp.dvd_of_dvd_pow h1
          have hpim : p ∣ z.1.im.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpy)
          exact hp.not_dvd_one (z.2.1.2.gcd_eq_one ▸ Nat.dvd_gcd hpre hpim)
        simpa [Nat.coprime_add_self_left] using hcop_yd
      refine ⟨ha_pos, hcop_ad, (quad_reducible_iff_sum_sq ha_pos hd_pos hcop_ad).mpr ?_⟩
      refine ⟨(2 * z.1.re - z.1.im).toNat, by omega, ?_⟩
      have hk_eq : ((2 * z.1.re - z.1.im).toNat : ℤ) = 2 * z.1.re - z.1.im := by omega
      have hZ : ((2 * z.1.re - z.1.im).toNat : ℤ) ^ 2 + 3 * ((θ z : ℤ) + d) ^ 2 =
          4 * (d : ℤ) ^ 2 := by rw [hk_eq, ha_eq]; exact h4
      exact_mod_cast hZ
    have hθ_inj : Function.Injective θ := by
      intro z1 z2 heq
      apply Subtype.ext
      have hz1y : (d : ℤ) < z1.1.im := z1.2.2.2
      have hz2y : (d : ℤ) < z2.1.im := z2.2.2.2
      have him : z1.1.im = z2.1.im := by dsimp [θ] at heq; omega
      have h4_1 : (2 * z1.1.re - z1.1.im) ^ 2 + 3 * z1.1.im ^ 2 = 4 * (d : ℤ) ^ 2 := by
        have h1 : (z1.1.natNorm : ℤ) = (d : ℤ) ^ 2 := by exact_mod_cast z1.2.1.1
        rw [Eisenstein.norm_eq_natNorm] at h1; dsimp [Eisenstein.norm] at h1; linarith
      have h4_2 : (2 * z2.1.re - z2.1.im) ^ 2 + 3 * z2.1.im ^ 2 = 4 * (d : ℤ) ^ 2 := by
        have h1 : (z2.1.natNorm : ℤ) = (d : ℤ) ^ 2 := by exact_mod_cast z2.2.1.1
        rw [Eisenstein.norm_eq_natNorm] at h1; dsimp [Eisenstein.norm] at h1; linarith
      have hre : z1.1.re = z2.1.re := by
        have hsq : (2 * z1.1.re - z1.1.im) ^ 2 = (2 * z2.1.re - z2.1.im) ^ 2 := by
          rw [him] at h4_1 ⊢; linarith
        have hk1 := z1.2.2.1
        have hk2 := z2.2.2.1
        nlinarith [him]
      exact Eisenstein.ext hre him
    have hθ_surj : ∀ a ∈ T, ∃ z, θ z = a := by
      rintro a ⟨ha_pos, hcop_ad, hred⟩
      obtain ⟨k, hk_pos, hk_eq⟩ := (quad_reducible_iff_sum_sq ha_pos hd_pos hcop_ad).mp hred
      have hpar : (a + d) % 2 = k % 2 := by
        have hmod2 : (k ^ 2 + 3 * (a + d) ^ 2) % 2 = 0 := by rw [hk_eq]; omega
        have hsq2 (n : ℕ) : n ^ 2 % 2 = n % 2 := by
          rw [Nat.pow_mod]
          have : n % 2 < 2 := Nat.mod_lt n (by decide)
          generalize n % 2 = r at this ⊢; interval_cases r <;> decide
        have : (k ^ 2 % 2 + 3 * ((a + d) ^ 2 % 2)) % 2 = 0 := by
          simpa [Nat.add_mod, Nat.mul_mod] using hmod2
        rw [hsq2, hsq2] at this
        omega
      let z : Eisenstein := ⟨((k + a + d) / 2 : ℕ), (a + d : ℕ)⟩
      have h2re : 2 * z.re = (k : ℤ) + a + d := by dsimp [z]; omega
      have hnorm : z.natNorm = d ^ 2 := by
        have hZ : 4 * z.norm = 4 * (d : ℤ) ^ 2 := by
          dsimp [Eisenstein.norm]
          have hkZ : (k : ℤ) ^ 2 + 3 * ((a : ℤ) + d) ^ 2 = 4 * (d : ℤ) ^ 2 := by
            exact_mod_cast hk_eq
          have him : z.im = (a : ℤ) + d := by dsimp [z]
          nlinarith only [h2re, him, hkZ]
        zify; rw [Eisenstein.norm_eq_natNorm]; linarith only [hZ]
      have hprim_z : Nat.Coprime z.re.natAbs z.im.natAbs := by
        rw [Eisenstein.primitive_iff_no_prime_dvd hd_pos hnorm]
        intro p hp hpz
        rw [Eisenstein.natCast_dvd_iff] at hpz
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hpy : p ∣ a + d := by
          have : (p : ℤ) ∣ ((a + d : ℕ) : ℤ) := hpz.2
          exact_mod_cast this
        have hcop_yd : Nat.Coprime (a + d) d := by
          simpa [Nat.coprime_add_self_left] using hcop_ad
        exact hpp.not_dvd_one (hcop_yd.gcd_eq_one ▸ Nat.dvd_gcd hpy hpd)
      have hzV : z ∈ V := by
        refine ⟨⟨hnorm, hprim_z⟩, ?_, ?_⟩
        · have him : z.im = (a : ℤ) + d := by dsimp [z]
          have hkZ_pos : (0 : ℤ) < k := by exact_mod_cast hk_pos
          linarith only [h2re, him, hkZ_pos]
        · dsimp [z]; omega
      exact ⟨⟨z, hzV⟩, by dsimp [θ, z]; omega⟩
    have hT_card : T.ncard = V.ncard := by
      have hT_eq : T = Set.range θ := by
        ext a; exact ⟨fun ha ↦ hθ_surj a ha, fun ⟨z, hz⟩ ↦ hz ▸ hθ_mem z⟩
      have : Finite {z // z ∈ V} := hV_fin.to_subtype
      rw [hT_eq, Set.ncard_range_of_injective hθ_inj, Nat.card_coe_set_eq]
    have hpf_pos : 1 ≤ d.primeFactors.card := by
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hd_pos.ne'⟩⟩
    have hpow : 6 * 2 ^ d.primeFactors.card = 12 * 2 ^ (d.primeFactors.card - 1) := by
      conv_lhs => rw [show d.primeFactors.card = (d.primeFactors.card - 1) + 1 by omega, pow_succ]
      ring
    have hV_eq : V.ncard = 2 ^ (d.primeFactors.card - 1) := by
      omega
    exact hT_card.trans hV_eq
  refine ⟨⟨?_, ?_⟩, hcount⟩
  · rintro ⟨a, ha, hcop, hred⟩ p hp
    obtain ⟨k, _, hk_eq⟩ := (quad_reducible_iff_sum_sq ha hd_pos hcop).mp hred
    exact prime_mod_three_eq_one_of_sum_sq hd hcop hk_eq hp
  · intro hd3
    have hne : T.Nonempty := by
      have hpos : 0 < T.ncard := by rw [hcount hd3]; positivity
      exact Set.nonempty_of_ncard_ne_zero hpos.ne'
    exact hne

end MetaMathlibExt
