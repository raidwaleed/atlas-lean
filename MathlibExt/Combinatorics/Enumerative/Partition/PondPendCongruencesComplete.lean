/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendPartitions
public import Mathlib.Data.Nat.ModEq
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesQEulerProductPowPrimePowCongruence
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPondCountCongruences
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPondCountInfiniteFamily
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPendCountTwentySevenMulAddNineteen
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2SqDivF1Dissection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientSixNineIdentity
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanOneTwo
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProduct
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import MathlibExt.NumberTheory.OverpartitionSpt2CongruencesQPochhammerThreeDissectionRatioFourOne

/-!
# Congruences for POND and PEND partitions

This file completes the formalization of the dissections, generating function, internal
congruences, and infinite family of congruences from James A. Sellers, *Elementary Proofs of
Congruences for POND and PEND Partitions*, Journal of Integer Sequences 27 (2024), Article 24.4.7
(arXiv:2308.09999).

The 3-dissections `f2_div_f1_f4_dissection`, `one_div_f1_f2_dissection`,
`f2_div_f1_sq_dissection`, and `f4_div_f1_dissection` are transferred from analytic identities on
the open unit disk using primitive cube roots of unity and uniqueness of `q`-expansion
coefficients. The 2-dissection `f3_cube_div_f1_sub` follows algebraically from Ramanujan's theta
product relations and the cubic eta-quotient identity. The internal congruences modulo `3` for
`pondCount` and `pendCount` follow by extracting 3-sections of the reduced generating functions,
and `pendCount_infinite_family` follows by induction from `pendCount_twentySeven_mul_add_nineteen`
and `pendCount_internal_congruence`.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

local notation "𝔣" => qEulerProduct

namespace PondPendCongruencesComplete

open QPochhammer

local notation "P" => qPochhammerInfRaw

/-! ### Transfer from analytic identities on the unit disk to `ℤ⟦X⟧` -/

private noncomputable def eulerVar : Option ℕ → ℤ⟦X⟧
  | none => X
  | some k => qEulerProduct (k + 1)

private noncomputable def analyticVar (q : ℂ) : Option ℕ → ℂ
  | none => q
  | some k => eulerFunction (q ^ (k + 1))

private theorem eulerPolynomial_zero (p : MvPolynomial (Option ℕ) ℤ)
    (hp : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (analyticVar q) p = 0) :
    MvPolynomial.eval₂Hom C eulerVar p = 0 := by
  have hs : ∀ τ : UpperHalfPlane,
      HasSum (fun n => ((coeff n (MvPolynomial.eval₂Hom C eulerVar p) : ℤ) : ℂ) *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n)
        (MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
          (analyticVar (Function.Periodic.qParam 1 (τ : ℂ))) p) := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro τ
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      refine (hasSum_ite_eq (0 : ℕ) (c : ℂ)).congr_fun fun n => ?_
      rw [coeff_C]
      by_cases hn : n = 0 <;> simp [hn]
    | add p q ihp ihq =>
      intro τ
      simpa only [map_add, Int.cast_add, add_mul] using (ihp τ).add (ihq τ)
    | mul_X p i ih =>
      have hi : ∀ τ : UpperHalfPlane,
          HasSum (fun n => ((coeff n (eulerVar i) : ℤ) : ℂ) *
            Function.Periodic.qParam 1 (τ : ℂ) ^ n)
            (analyticVar (Function.Periodic.qParam 1 (τ : ℂ)) i) := by
        intro τ
        cases i with
        | none =>
          simpa +contextual [eulerVar, analyticVar, coeff_X, apply_ite, ite_mul] using
            hasSum_ite_eq (1 : ℕ) (Function.Periodic.qParam 1 (τ : ℂ))
        | some k =>
          rw [eulerVar, qEulerProduct_eq_expand (k + 1) (by omega)]
          have inj : Function.Injective ((k + 1) * ·) :=
            mul_right_injective₀ (by omega)
          apply (inj.hasSum_iff ?_).mp
          · have hnorm : ‖Function.Periodic.qParam 1 (τ : ℂ) ^ (k + 1)‖ < 1 := by
              rw [norm_pow]
              exact pow_lt_one₀ (norm_nonneg _)
                (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos) (by omega)
            refine (hasSum_eulerFunction_pentagonalSeries hnorm).congr_fun fun n => ?_
            simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
            by_cases hn : n ∈ Set.range pentagonal
            · obtain ⟨j, rfl⟩ := hn
              simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
            · simp [coeff_pentagonalSeries_eq_zero _ hn]
          · intro n hn
            have hdiv : ¬ k + 1 ∣ n := by simpa [dvd_def, eq_comm] using hn
            simp [coeff_expand_of_not_dvd _ _ _ hdiv]
      intro τ
      have hm := ModularCurve.hasSum_qParam_mul 1 one_pos
        (map (Int.castRingHom ℂ) (MvPolynomial.eval₂Hom C eulerVar p))
        (map (Int.castRingHom ℂ) (eulerVar i))
        (fun τ => MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
          (analyticVar (Function.Periodic.qParam 1 (τ : ℂ))) p)
        (fun τ => analyticVar (Function.Periodic.qParam 1 (τ : ℂ)) i)
        (by simpa [coeff_map] using ih) (by simpa [coeff_map] using hi) τ
      simpa [map_mul, MvPolynomial.eval₂Hom_X', ← map_mul, coeff_map] using hm
  ext n
  have ha : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (0 : C(UpperHalfPlane, ℂ))) 0 := by
    have hz : UpperHalfPlane.cuspFunction 1 (0 : C(UpperHalfPlane, ℂ)) = 0 := by
      simp [UpperHalfPlane.cuspFunction, Pi.zero_comp]
    rw [hz]
    exact analyticAt_const
  have hzero := UpperHalfPlane.qExpansion_coeff_unique (0 : C(UpperHalfPlane, ℂ)) one_pos ha
    (fun τ => by
      have h := hp _ (Function.Periodic.qParam_ne_zero _)
        (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
      simpa [smul_eq_mul, h] using hs τ) n
  change coeff n (MvPolynomial.eval₂ C eulerVar p) = 0
  exact Int.cast_injective (α := ℂ) (by simpa only [ContinuousMap.coe_zero,
    UpperHalfPlane.qExpansion_zero, map_zero, Int.cast_zero] using hzero)

private lemma norm_pow_lt {x : ℂ} (hx : ‖x‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖x ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hx hk

private lemma diag_ne_zero {x : ℂ} (hx : ‖x‖ < 1) : P x x ≠ 0 := by
  simp only [qPochhammerInfRaw, sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n he
    have heq : x ^ (n + 1) = 1 := by rw [pow_succ']; linear_combination -he
    have hn := norm_pow_lt hx (Nat.succ_ne_zero n)
    simp only [heq, norm_one, lt_self_iff_false] at hn
  · simpa [norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left ‖x‖

private lemma euler_eq_diag {x : ℂ} (hx : ‖x‖ < 1) : eulerFunction x = P x x :=
  (qPochhammerInfRaw_eq_eulerFunction hx).symm

/-! ### Cube-root-of-unity norm formula for `qPochhammerInfRaw` -/

private lemma cube_prod {ω a q : ℂ} (hω : IsPrimitiveRoot ω 3) (hq : ‖q‖ < 1) :
    P a q * P (ω * a) q * P (ω ^ 2 * a) q = P (a ^ 3) (q ^ 3) := by
  have hs : 1 + ω + ω ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hω.geom_sum_eq_zero (by decide)
  have hp := ((hasProd_qPochhammerInf a q hq).mul
    (hasProd_qPochhammerInf (ω * a) q hq)).mul (hasProd_qPochhammerInf (ω ^ 2 * a) q hq)
  apply hp.unique
  apply (hasProd_qPochhammerInf (a ^ 3) (q ^ 3) (norm_pow_lt hq (by decide))).congr_fun
  intro n
  linear_combination ((a * q ^ n) ^ 2 - (a * q ^ n) ^ 3) * hω.pow_eq_one +
    ((a * q ^ n) ^ 2 - a * q ^ n) * hs

private lemma diag_mul_cube_roots {ω x : ℂ} (hω : IsPrimitiveRoot ω 3) (hx : ‖x‖ < 1) :
    P x x * P (ω * x) (ω * x) * P (ω ^ 2 * x) (ω ^ 2 * x) =
      P (x ^ 3) (x ^ 3) ^ 4 / P (x ^ 9) (x ^ 9) := by
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (by decide)
  have h1 : ‖ω * x‖ < 1 := by simpa [norm_mul, hω1] using hx
  have h2 : ‖ω ^ 2 * x‖ < 1 := by simpa [norm_mul, norm_pow, hω1] using hx
  have h3 : ‖x ^ 3‖ < 1 := norm_pow_lt hx (by decide)
  have h9 : ‖x ^ 9‖ < 1 := norm_pow_lt hx (by decide)
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have s0 := qPochhammerInfRaw_split x x hx 3
  have s1 := qPochhammerInfRaw_split (ω * x) (ω * x) h1 3
  have s2 := qPochhammerInfRaw_split (ω ^ 2 * x) (ω ^ 2 * x) h2 3
  have s3 := qPochhammerInfRaw_split (x ^ 3) (x ^ 3) h3 3
  simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    mul_one] at s0 s1 s2 s3
  have eq1 : (ω * x) ^ 3 = x ^ 3 := by rw [mul_pow, hω3, one_mul]
  have eq2 : (ω ^ 2 * x) ^ 3 = x ^ 3 := by
    rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, hω3, one_pow, one_mul]
  have eq3 : ω * x * (ω * x) = ω ^ 2 * (x * x) := by ring
  have eq4 : ω ^ 2 * x * (ω ^ 2 * x) = ω * (x * x) := by
    linear_combination (ω * x ^ 2) * hω3
  have eq5 : ω * x * (ω * x) ^ 2 = x ^ 3 := by
    linear_combination x ^ 3 * hω3
  have eq6 : ω ^ 2 * x * (ω ^ 2 * x) ^ 2 = x ^ 3 := by
    linear_combination (ω ^ 3 + 1) * x ^ 3 * hω3
  rw [eq1, eq3, eq5] at s1
  rw [eq2, eq4, eq6] at s2
  rw [show x * x ^ 2 = x ^ 3 by ring] at s0
  rw [show x ^ 3 * (x ^ 3) ^ 2 = x ^ 9 by ring, show (x ^ 3) ^ 3 = x ^ 9 by ring] at s3
  have cp1 := cube_prod (a := x) (q := x ^ 3) hω h3
  have cp2 := cube_prod (a := x * x) (q := x ^ 3) hω h3
  rw [show (x ^ 3) ^ 3 = x ^ 9 by ring] at cp1 cp2
  rw [show (x * x) ^ 3 = x ^ 3 * x ^ 3 by ring] at cp2
  have n9 : P (x ^ 9) (x ^ 9) ≠ 0 := diag_ne_zero h9
  apply (eq_div_iff n9).mpr
  calc
    P x x * P (ω * x) (ω * x) * P (ω ^ 2 * x) (ω ^ 2 * x) * P (x ^ 9) (x ^ 9)
      = (P x (x ^ 3) * P (ω * x) (x ^ 3) * P (ω ^ 2 * x) (x ^ 3)) *
          (P (x * x) (x ^ 3) * P (ω * (x * x)) (x ^ 3) * P (ω ^ 2 * (x * x)) (x ^ 3)) *
          P (x ^ 9) (x ^ 9) * P (x ^ 3) (x ^ 3) ^ 3 := by
        rw [s0, s1, s2]; ring
    _ = (P (x ^ 3) (x ^ 9) * P (x ^ 3 * x ^ 3) (x ^ 9) * P (x ^ 9) (x ^ 9)) *
          P (x ^ 3) (x ^ 3) ^ 3 := by
        rw [cp1, cp2]
    _ = P (x ^ 3) (x ^ 3) ^ 4 := by rw [← s3]; ring

/-! ### Analytic proofs of Lemmas 7, 9, 11, and 13 -/

private lemma analytic_f2_div_f1_f4 (q : ℂ) (hq : ‖q‖ < 1) :
    let f (k : ℕ) : ℂ := eulerFunction (q ^ k)
    f 2 * f 3 ^ 4 * f 9 ^ 3 * f 12 ^ 4 * f 18 ^ 3 * f 36 ^ 3 =
      f 1 * f 3 ^ 2 * f 4 * f 12 ^ 2 * f 18 ^ 12
      + q * f 1 * f 3 * f 4 * f 6 ^ 2 * f 9 ^ 3 * f 12 * f 18 ^ 6 * f 36 ^ 3
      + q ^ 2 * f 1 * f 4 * f 6 ^ 4 * f 9 ^ 6 * f 36 ^ 6 := by
  intro f
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hωs : 1 + ω + ω ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hω.geom_sum_eq_zero (by decide)
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (by decide)
  have hq1 : ‖ω * q‖ < 1 := by simpa [norm_mul, hω1] using hq
  have hq2 : ‖ω ^ 2 * q‖ < 1 := by simpa [norm_mul, norm_pow, hω1] using hq
  have hf (k : ℕ) (hk : k ≠ 0) : f k = P (q ^ k) (q ^ k) :=
    euler_eq_diag (norm_pow_lt hq hk)
  have hn (k : ℕ) (hk : k ≠ 0) : f k ≠ 0 := by
    rw [hf k hk]; exact diag_ne_zero (norm_pow_lt hq hk)
  have hpow3 (k : ℕ) : (ω * q) ^ (3 * k) = q ^ (3 * k) ∧ (ω ^ 2 * q) ^ (3 * k) = q ^ (3 * k) := by
    constructor
    · rw [mul_pow, pow_mul, hω3, one_pow, one_mul]
    · rw [mul_pow, ← pow_mul, show 2 * (3 * k) = 3 * (2 * k) by ring, pow_mul, hω3, one_pow,
        one_mul]
  let A := f 3 * f 12 * f 18 ^ 5 / (f 6 ^ 2 * f 9 ^ 2 * f 36 ^ 2)
  let B := f 9 * f 36 / f 18
  have d0 : f 1 * f 4 / f 2 = A - q * B := by
    simpa only [A, B, hf 1 (by decide), hf 2 (by decide), hf 3 (by decide), hf 4 (by decide),
      hf 6 (by decide), hf 9 (by decide), hf 12 (by decide), hf 18 (by decide), hf 36 (by decide),
      pow_one, mul_div_assoc, mul_assoc] using ramanujanPsi_neg_dissection q hq
  have d1 : P (ω * q) (ω * q) * P ((ω * q) ^ 4) ((ω * q) ^ 4) / P ((ω * q) ^ 2) ((ω * q) ^ 2) =
      A - ω * q * B := by
    have h := ramanujanPsi_neg_dissection (ω * q) hq1
    rw [(hpow3 1).1, (hpow3 2).1, (hpow3 3).1, (hpow3 4).1, (hpow3 6).1, (hpow3 12).1] at h
    norm_num only at h
    simpa only [A, B, hf 3 (by decide), hf 6 (by decide), hf 9 (by decide), hf 12 (by decide),
      hf 18 (by decide), hf 36 (by decide), mul_div_assoc, mul_assoc] using h
  have d2 : P (ω ^ 2 * q) (ω ^ 2 * q) * P ((ω ^ 2 * q) ^ 4) ((ω ^ 2 * q) ^ 4) /
      P ((ω ^ 2 * q) ^ 2) ((ω ^ 2 * q) ^ 2) = A - ω ^ 2 * q * B := by
    have h := ramanujanPsi_neg_dissection (ω ^ 2 * q) hq2
    rw [(hpow3 1).2, (hpow3 2).2, (hpow3 3).2, (hpow3 4).2, (hpow3 6).2, (hpow3 12).2] at h
    norm_num only at h
    simpa only [A, B, hf 3 (by decide), hf 6 (by decide), hf 9 (by decide), hf 12 (by decide),
      hf 18 (by decide), hf 36 (by decide), mul_div_assoc, mul_assoc] using h
  have c1 : f 1 * P (ω * q) (ω * q) * P (ω ^ 2 * q) (ω ^ 2 * q) = f 3 ^ 4 / f 9 := by
    simpa only [hf 1 (by decide), hf 3 (by decide), hf 9 (by decide), pow_one] using
      diag_mul_cube_roots hω hq
  have c2 : f 2 * P ((ω * q) ^ 2) ((ω * q) ^ 2) * P ((ω ^ 2 * q) ^ 2) ((ω ^ 2 * q) ^ 2) =
      f 6 ^ 4 / f 18 := by
    have h := diag_mul_cube_roots (x := q ^ 2) hω (norm_pow_lt hq (by decide))
    rw [show (ω * q) ^ 2 = ω ^ 2 * q ^ 2 by ring,
      show (ω ^ 2 * q) ^ 2 = ω * q ^ 2 by linear_combination (ω * q ^ 2) * hω3]
    simp only [hf 2 (by decide), hf 6 (by decide), hf 18 (by decide), ← pow_mul] at h ⊢
    linear_combination h
  have c4 : f 4 * P ((ω * q) ^ 4) ((ω * q) ^ 4) * P ((ω ^ 2 * q) ^ 4) ((ω ^ 2 * q) ^ 4) =
      f 12 ^ 4 / f 36 := by
    have h := diag_mul_cube_roots (x := q ^ 4) hω (norm_pow_lt hq (by decide))
    rw [show (ω * q) ^ 4 = ω * q ^ 4 by linear_combination (ω * q ^ 4) * hω3,
      show (ω ^ 2 * q) ^ 4 = ω ^ 2 * q ^ 4 by
        linear_combination (ω ^ 5 + ω ^ 2) * q ^ 4 * hω3]
    simp only [hf 4 (by decide), hf 12 (by decide), hf 36 (by decide), ← pow_mul] at h ⊢
    linear_combination h
  have hprod : (f 1 * f 4 / f 2) * (A ^ 2 + q * A * B + q ^ 2 * B ^ 2) =
      (f 3 ^ 4 / f 9) * (f 12 ^ 4 / f 36) / (f 6 ^ 4 / f 18) := by
    have h12 : (A - ω * q * B) * (A - ω ^ 2 * q * B) = A ^ 2 + q * A * B + q ^ 2 * B ^ 2 := by
      linear_combination (q ^ 2 * B ^ 2) * hω3 - (q * A * B) * hωs
    rw [← h12, ← d1, ← d2]
    have n2a : P ((ω * q) ^ 2) ((ω * q) ^ 2) ≠ 0 := diag_ne_zero (norm_pow_lt hq1 (by decide))
    have n2b : P ((ω ^ 2 * q) ^ 2) ((ω ^ 2 * q) ^ 2) ≠ 0 :=
      diag_ne_zero (norm_pow_lt hq2 (by decide))
    have h2 := hn 2 (by decide)
    have h6 := hn 6 (by decide)
    have h9 := hn 9 (by decide)
    have h18 := hn 18 (by decide)
    have h36 := hn 36 (by decide)
    calc
      (f 1 * f 4 / f 2) *
          (P (ω * q) (ω * q) * P ((ω * q) ^ 4) ((ω * q) ^ 4) / P ((ω * q) ^ 2) ((ω * q) ^ 2) *
          (P (ω ^ 2 * q) (ω ^ 2 * q) * P ((ω ^ 2 * q) ^ 4) ((ω ^ 2 * q) ^ 4) /
            P ((ω ^ 2 * q) ^ 2) ((ω ^ 2 * q) ^ 2)))
        = (f 1 * P (ω * q) (ω * q) * P (ω ^ 2 * q) (ω ^ 2 * q)) *
            (f 4 * P ((ω * q) ^ 4) ((ω * q) ^ 4) * P ((ω ^ 2 * q) ^ 4) ((ω ^ 2 * q) ^ 4)) /
            (f 2 * P ((ω * q) ^ 2) ((ω * q) ^ 2) * P ((ω ^ 2 * q) ^ 2) ((ω ^ 2 * q) ^ 2)) := by
          field_simp
      _ = _ := by rw [c1, c2, c4]
  dsimp only [A, B] at hprod
  have h1 := hn 1 (by decide); have h2 := hn 2 (by decide); have h3 := hn 3 (by decide)
  have h4 := hn 4 (by decide); have h6 := hn 6 (by decide); have h9 := hn 9 (by decide)
  have h12 := hn 12 (by decide); have h18 := hn 18 (by decide); have h36 := hn 36 (by decide)
  field_simp at hprod
  linear_combination -hprod

private lemma analytic_one_div_f1_f2 (q : ℂ) (hq : ‖q‖ < 1) :
    let f (k : ℕ) : ℂ := eulerFunction (q ^ k)
    f 3 ^ 6 * f 6 ^ 6 * f 9 ^ 3 * f 18 ^ 3 =
      f 1 * f 2 * f 6 ^ 4 * f 9 ^ 12
      + q * f 1 * f 2 * f 3 * f 6 ^ 3 * f 9 ^ 9 * f 18 ^ 3
      + 3 * q ^ 2 * f 1 * f 2 * f 3 ^ 2 * f 6 ^ 2 * f 9 ^ 6 * f 18 ^ 6
      - 2 * q ^ 3 * f 1 * f 2 * f 3 ^ 3 * f 6 * f 9 ^ 3 * f 18 ^ 9
      + 4 * q ^ 4 * f 1 * f 2 * f 3 ^ 4 * f 18 ^ 12 := by
  intro f
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hωs : 1 + ω + ω ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hω.geom_sum_eq_zero (by decide)
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (by decide)
  have hq1 : ‖ω * q‖ < 1 := by simpa [norm_mul, hω1] using hq
  have hq2 : ‖ω ^ 2 * q‖ < 1 := by simpa [norm_mul, norm_pow, hω1] using hq
  have hf (k : ℕ) (hk : k ≠ 0) : f k = P (q ^ k) (q ^ k) :=
    euler_eq_diag (norm_pow_lt hq hk)
  have hn (k : ℕ) (hk : k ≠ 0) : f k ≠ 0 := by
    rw [hf k hk]; exact diag_ne_zero (norm_pow_lt hq hk)
  have hpow3 (k : ℕ) : (ω * q) ^ (3 * k) = q ^ (3 * k) ∧ (ω ^ 2 * q) ^ (3 * k) = q ^ (3 * k) := by
    constructor
    · rw [mul_pow, pow_mul, hω3, one_pow, one_mul]
    · rw [mul_pow, ← pow_mul, show 2 * (3 * k) = 3 * (2 * k) by ring, pow_mul, hω3, one_pow,
        one_mul]
  let A := f 6 * f 9 ^ 4 / (f 3 * f 18 ^ 2)
  let B := f 9 * f 18
  let C := f 3 * f 18 ^ 4 / (f 6 * f 9 ^ 2)
  have hAC : A * C = B ^ 2 := by
    dsimp only [A, B, C]
    have h3 := hn 3 (by decide); have h6 := hn 6 (by decide)
    have h9 := hn 9 (by decide); have h18 := hn 18 (by decide)
    field_simp
  have d1 : P (ω * q) (ω * q) * P ((ω * q) ^ 2) ((ω * q) ^ 2) =
      A - ω * q * B - 2 * ω ^ 2 * q ^ 2 * C := by
    have h := qPochhammer_three_dissection_product_one_two (ω * q) hq1
    rw [(hpow3 1).1, (hpow3 2).1, (hpow3 3).1, (hpow3 6).1] at h
    norm_num only at h
    rw [h]
    simp only [A, B, C, hf 3 (by decide), hf 6 (by decide), hf 9 (by decide), hf 18 (by decide)]
    ring
  have d2 : P (ω ^ 2 * q) (ω ^ 2 * q) * P ((ω ^ 2 * q) ^ 2) ((ω ^ 2 * q) ^ 2) =
      A - ω ^ 2 * q * B - 2 * ω * q ^ 2 * C := by
    have h := qPochhammer_three_dissection_product_one_two (ω ^ 2 * q) hq2
    rw [(hpow3 1).2, (hpow3 2).2, (hpow3 3).2, (hpow3 6).2] at h
    norm_num only at h
    rw [h]
    simp only [A, B, C, hf 3 (by decide), hf 6 (by decide), hf 9 (by decide), hf 18 (by decide)]
    have hω4 : ω ^ 4 = ω := by linear_combination ω * hω3
    rw [mul_pow, ← pow_mul, show 2 * 2 = 4 by decide, hω4]
    ring
  have c1 : f 1 * P (ω * q) (ω * q) * P (ω ^ 2 * q) (ω ^ 2 * q) = f 3 ^ 4 / f 9 := by
    simpa only [hf 1 (by decide), hf 3 (by decide), hf 9 (by decide), pow_one] using
      diag_mul_cube_roots hω hq
  have c2 : f 2 * P ((ω * q) ^ 2) ((ω * q) ^ 2) * P ((ω ^ 2 * q) ^ 2) ((ω ^ 2 * q) ^ 2) =
      f 6 ^ 4 / f 18 := by
    have h := diag_mul_cube_roots (x := q ^ 2) hω (norm_pow_lt hq (by decide))
    rw [show (ω * q) ^ 2 = ω ^ 2 * q ^ 2 by ring,
      show (ω ^ 2 * q) ^ 2 = ω * q ^ 2 by linear_combination (ω * q ^ 2) * hω3]
    simp only [hf 2 (by decide), hf 6 (by decide), hf 18 (by decide), ← pow_mul] at h ⊢
    linear_combination h
  have h12 : (A - ω * q * B - 2 * ω ^ 2 * q ^ 2 * C) *
      (A - ω ^ 2 * q * B - 2 * ω * q ^ 2 * C) =
      A ^ 2 + q * A * B + 3 * q ^ 2 * B ^ 2 - 2 * q ^ 3 * B * C + 4 * q ^ 4 * C ^ 2 := by
    linear_combination (q ^ 2 * B ^ 2 + 4 * q ^ 4 * C ^ 2 + 2 * q ^ 3 * B * C * ω) * hω3 +
      (-q * A * B - 2 * q ^ 2 * A * C + 2 * q ^ 3 * B * C) * hωs +
      2 * q ^ 2 * hAC
  have hprod : (f 1 * f 2) *
      (A ^ 2 + q * A * B + 3 * q ^ 2 * B ^ 2 - 2 * q ^ 3 * B * C + 4 * q ^ 4 * C ^ 2) =
      (f 3 ^ 4 / f 9) * (f 6 ^ 4 / f 18) := by
    rw [← h12, ← d1, ← d2]
    calc
      f 1 * f 2 *
          (P (ω * q) (ω * q) * P ((ω * q) ^ 2) ((ω * q) ^ 2) *
          (P (ω ^ 2 * q) (ω ^ 2 * q) * P ((ω ^ 2 * q) ^ 2) ((ω ^ 2 * q) ^ 2)))
        = (f 1 * P (ω * q) (ω * q) * P (ω ^ 2 * q) (ω ^ 2 * q)) *
            (f 2 * P ((ω * q) ^ 2) ((ω * q) ^ 2) * P ((ω ^ 2 * q) ^ 2) ((ω ^ 2 * q) ^ 2)) := by
          ring
      _ = _ := by rw [c1, c2]
  dsimp only [A, B, C] at hprod
  have h3 := hn 3 (by decide); have h6 := hn 6 (by decide)
  have h9 := hn 9 (by decide); have h18 := hn 18 (by decide)
  field_simp at hprod
  linear_combination -hprod

private lemma analytic_f2_div_f1_sq (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    let f (k : ℕ) : ℂ := eulerFunction (q ^ k)
    f 2 * f 3 ^ 8 * f 18 ^ 3 =
      f 1 ^ 2 * f 6 ^ 4 * f 9 ^ 6
      + 2 * q * f 1 ^ 2 * f 3 * f 6 ^ 3 * f 9 ^ 3 * f 18 ^ 3
      + 4 * q ^ 2 * f 1 ^ 2 * f 3 ^ 2 * f 6 ^ 2 * f 18 ^ 6 := by
  intro f
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hωs : 1 + ω + ω ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hω.geom_sum_eq_zero (by decide)
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (by decide)
  have hω0 : ω ≠ 0 := hω.ne_zero (by decide)
  have hq1 : ‖ω * q‖ < 1 := by simpa [norm_mul, hω1] using hq
  have hq2 : ‖ω ^ 2 * q‖ < 1 := by simpa [norm_mul, norm_pow, hω1] using hq
  have hf (k : ℕ) (hk : k ≠ 0) : f k = P (q ^ k) (q ^ k) :=
    euler_eq_diag (norm_pow_lt hq hk)
  have hn (k : ℕ) (hk : k ≠ 0) : f k ≠ 0 := by
    rw [hf k hk]; exact diag_ne_zero (norm_pow_lt hq hk)
  have hpow3 (k : ℕ) : (ω * q) ^ (3 * k) = q ^ (3 * k) ∧ (ω ^ 2 * q) ^ (3 * k) = q ^ (3 * k) := by
    constructor
    · rw [mul_pow, pow_mul, hω3, one_pow, one_mul]
    · rw [mul_pow, ← pow_mul, show 2 * (3 * k) = 3 * (2 * k) by ring, pow_mul, hω3, one_pow,
        one_mul]
  let A := f 9 ^ 2 / f 18
  let B := f 3 * f 18 ^ 2 / (f 6 * f 9)
  have hphi (x : ℂ) (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
      P x x ^ 2 / P (x ^ 2) (x ^ 2) =
        P (x ^ 9) (x ^ 9) ^ 2 / P (x ^ 18) (x ^ 18) -
          2 * x * (P (x ^ 3) (x ^ 3) * P (x ^ 18) (x ^ 18) ^ 2 /
            (P (x ^ 6) (x ^ 6) * P (x ^ 9) (x ^ 9))) := by
    have h := eulerFunction_sq_mul_three_dissection hx0 hx
    rw [euler_eq_diag hx, euler_eq_diag (norm_pow_lt hx (by decide)),
      euler_eq_diag (norm_pow_lt hx (by decide)), euler_eq_diag (norm_pow_lt hx (by decide)),
      euler_eq_diag (norm_pow_lt hx (by decide)), euler_eq_diag (norm_pow_lt hx (by decide))] at h
    have n2 := diag_ne_zero (norm_pow_lt hx (by decide : (2 : ℕ) ≠ 0))
    have n6 := diag_ne_zero (norm_pow_lt hx (by decide : (6 : ℕ) ≠ 0))
    have n9 := diag_ne_zero (norm_pow_lt hx (by decide : (9 : ℕ) ≠ 0))
    have n18 := diag_ne_zero (norm_pow_lt hx (by decide : (18 : ℕ) ≠ 0))
    field_simp
    linear_combination h
  have d1 : P (ω * q) (ω * q) ^ 2 / P ((ω * q) ^ 2) ((ω * q) ^ 2) = A - 2 * ω * q * B := by
    have h := hphi (ω * q) (mul_ne_zero hω0 hq0) hq1
    rw [(hpow3 1).1, (hpow3 2).1, (hpow3 3).1, (hpow3 6).1] at h
    rw [h]
    simp only [A, B, hf 3 (by decide), hf 6 (by decide), hf 9 (by decide), hf 18 (by decide)]
    ring
  have d2 : P (ω ^ 2 * q) (ω ^ 2 * q) ^ 2 / P ((ω ^ 2 * q) ^ 2) ((ω ^ 2 * q) ^ 2) =
      A - 2 * ω ^ 2 * q * B := by
    have h := hphi (ω ^ 2 * q) (mul_ne_zero (pow_ne_zero 2 hω0) hq0) hq2
    rw [(hpow3 1).2, (hpow3 2).2, (hpow3 3).2, (hpow3 6).2] at h
    rw [h]
    simp only [A, B, hf 3 (by decide), hf 6 (by decide), hf 9 (by decide), hf 18 (by decide)]
    ring
  have c1 : f 1 * P (ω * q) (ω * q) * P (ω ^ 2 * q) (ω ^ 2 * q) = f 3 ^ 4 / f 9 := by
    simpa only [hf 1 (by decide), hf 3 (by decide), hf 9 (by decide), pow_one] using
      diag_mul_cube_roots hω hq
  have c2 : f 2 * P ((ω * q) ^ 2) ((ω * q) ^ 2) * P ((ω ^ 2 * q) ^ 2) ((ω ^ 2 * q) ^ 2) =
      f 6 ^ 4 / f 18 := by
    have h := diag_mul_cube_roots (x := q ^ 2) hω (norm_pow_lt hq (by decide))
    rw [show (ω * q) ^ 2 = ω ^ 2 * q ^ 2 by ring,
      show (ω ^ 2 * q) ^ 2 = ω * q ^ 2 by linear_combination (ω * q ^ 2) * hω3]
    simp only [hf 2 (by decide), hf 6 (by decide), hf 18 (by decide), ← pow_mul] at h ⊢
    linear_combination h
  have h12 : (A - 2 * ω * q * B) * (A - 2 * ω ^ 2 * q * B) =
      A ^ 2 + 2 * q * A * B + 4 * q ^ 2 * B ^ 2 := by
    linear_combination (4 * q ^ 2 * B ^ 2) * hω3 - (2 * q * A * B) * hωs
  have hprod : (f 1 ^ 2 / f 2) * (A ^ 2 + 2 * q * A * B + 4 * q ^ 2 * B ^ 2) =
      (f 3 ^ 4 / f 9) ^ 2 / (f 6 ^ 4 / f 18) := by
    rw [← h12, ← d1, ← d2]
    have n2a : P ((ω * q) ^ 2) ((ω * q) ^ 2) ≠ 0 := diag_ne_zero (norm_pow_lt hq1 (by decide))
    have n2b : P ((ω ^ 2 * q) ^ 2) ((ω ^ 2 * q) ^ 2) ≠ 0 :=
      diag_ne_zero (norm_pow_lt hq2 (by decide))
    have h2 := hn 2 (by decide)
    have h6 := hn 6 (by decide)
    have h9 := hn 9 (by decide)
    have h18 := hn 18 (by decide)
    calc
      (f 1 ^ 2 / f 2) *
          (P (ω * q) (ω * q) ^ 2 / P ((ω * q) ^ 2) ((ω * q) ^ 2) *
          (P (ω ^ 2 * q) (ω ^ 2 * q) ^ 2 / P ((ω ^ 2 * q) ^ 2) ((ω ^ 2 * q) ^ 2)))
        = (f 1 * P (ω * q) (ω * q) * P (ω ^ 2 * q) (ω ^ 2 * q)) ^ 2 /
            (f 2 * P ((ω * q) ^ 2) ((ω * q) ^ 2) * P ((ω ^ 2 * q) ^ 2) ((ω ^ 2 * q) ^ 2)) := by
          field_simp
      _ = _ := by rw [c1, c2]
  dsimp only [A, B] at hprod
  have h2 := hn 2 (by decide); have h6 := hn 6 (by decide)
  have h9 := hn 9 (by decide); have h18 := hn 18 (by decide)
  field_simp at hprod
  linear_combination -hprod

private lemma analytic_f4_div_f1 (q : ℂ) (hq : ‖q‖ < 1) :
    let f (k : ℕ) : ℂ := eulerFunction (q ^ k)
    f 3 ^ 4 * f 4 * f 18 ^ 2 * f 36 ^ 2 =
      f 1 * f 3 * f 12 * f 18 ^ 6
      + q * f 1 * f 6 ^ 2 * f 9 ^ 3 * f 36 ^ 3
      + 2 * q ^ 2 * f 1 * f 3 * f 6 * f 18 ^ 3 * f 36 ^ 3 := by
  intro f
  have hf (k : ℕ) (hk : k ≠ 0) : f k = P (q ^ k) (q ^ k) :=
    euler_eq_diag (norm_pow_lt hq hk)
  have hn (k : ℕ) (hk : k ≠ 0) : f k ≠ 0 := by
    rw [hf k hk]; exact diag_ne_zero (norm_pow_lt hq hk)
  have h : f 4 / f 1 = f 12 * f 18 ^ 4 / (f 3 ^ 3 * f 36 ^ 2) +
      q * f 6 ^ 2 * f 9 ^ 3 * f 36 / (f 3 ^ 4 * f 18 ^ 2) +
      2 * q ^ 2 * f 6 * f 18 * f 36 / f 3 ^ 3 := by
    simpa only [hf 1 (by decide), hf 3 (by decide), hf 4 (by decide), hf 6 (by decide),
      hf 9 (by decide), hf 12 (by decide), hf 18 (by decide), hf 36 (by decide), pow_one] using
      qPochhammer_three_dissection_ratio_four_one q hq
  have h1 := hn 1 (by decide); have h3 := hn 3 (by decide)
  have h18 := hn 18 (by decide); have h36 := hn 36 (by decide)
  field_simp at h
  linear_combination h

/-! ### Analytic relations for Lemma 15 (`f3_cube_div_f1_sub`) -/

private lemma negative_diagonal (x : ℂ) (hx : ‖x‖ < 1) :
    P (-x) (-x) = P (x ^ 2) (x ^ 2) ^ 3 / (P x x * P (x ^ 4) (x ^ 4)) := by
  have hs := qPochhammerInfRaw_split (-x) (-x) (by simpa using hx) 2
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
    neg_sq, neg_mul_neg] at hs
  rw [(ramanujan_psi_f_chi_eq_qPochhammer x hx).2.2.1] at hs
  rw [hs]
  ring_nf

private lemma theta_diagonal (x : ℂ) (hx : ‖x‖ < 1) :
    ramanujanThetaRaw (-x) (-x) = P x x ^ 2 / P (x ^ 2) (x ^ 2) ∧
      ramanujanThetaRaw x x =
        P (x ^ 2) (x ^ 2) ^ 5 / (P x x ^ 2 * P (x ^ 4) (x ^ 4) ^ 2) := by
  have n₂ := diag_ne_zero (norm_pow_lt hx (by decide : (2 : ℕ) ≠ 0))
  constructor
  · rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (a := -x) (b := -x)
      (by rw [neg_mul_neg, ← pow_two]; exact norm_pow_lt hx (by decide))]
    simp only [neg_neg, ← pow_two, neg_sq]
    rw [(ramanujan_psi_f_chi_eq_qPochhammer x hx).2.2.2]
    field_simp
  · rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (a := x) (b := x)
      (by rw [← pow_two]; exact norm_pow_lt hx (by decide))]
    simp only [← pow_two]
    rw [(ramanujan_psi_f_chi_eq_qPochhammer x hx).2.2.1]
    ring

private lemma theta_euler (x : ℂ) (hx : ‖x‖ < 1) :
    ramanujanThetaRaw (-x) (-x ^ 2) = P x x := by
  have h := (ramanujan_psi_f_chi_eq_qPochhammer (-x) (by simpa using hx)).2.1
  simp only [neg_sq, Even.neg_pow (by decide : Even 4), negative_diagonal x hx] at h
  rw [h]
  have n₁ := diag_ne_zero hx
  have n₂ := diag_ne_zero (norm_pow_lt hx (by decide : (2 : ℕ) ≠ 0))
  have n₄ := diag_ne_zero (norm_pow_lt hx (by decide : (4 : ℕ) ≠ 0))
  field_simp

private lemma theta_one_two (x : ℂ) (hx : ‖x‖ < 1) :
    ramanujanThetaRaw x (x ^ 2) =
      P (x ^ 2) (x ^ 2) * P (x ^ 3) (x ^ 3) ^ 2 / (P x x * P (x ^ 6) (x ^ 6)) := by
  have h := ramanujanTheta_one_two hx
  rw [(ramanujan_psi_f_chi_eq_qPochhammer x hx).2.2.2,
    (theta_diagonal (x ^ 3) (norm_pow_lt hx (by decide))).1] at h
  simp only [← pow_mul] at h
  have n₁ := diag_ne_zero hx
  have n₂ := diag_ne_zero (norm_pow_lt hx (by decide : (2 : ℕ) ≠ 0))
  have n₆ := diag_ne_zero (norm_pow_lt hx (by decide : (6 : ℕ) ≠ 0))
  field_simp at h ⊢
  linear_combination h

private lemma theta_one_five (x : ℂ) (hx : ‖x‖ < 1) :
    ramanujanThetaRaw x (x ^ 5) =
      P (x ^ 2) (x ^ 2) ^ 2 * P (x ^ 3) (x ^ 3) * P (x ^ 12) (x ^ 12) /
        (P x x * P (x ^ 4) (x ^ 4) * P (x ^ 6) (x ^ 6)) := by
  have hs := qPochhammerInfRaw_split (-x) (x ^ 2) (norm_pow_lt hx (by decide)) 3
  simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, mul_one, ← pow_mul] at hs
  norm_num only at hs
  rw [show -x * x ^ 2 = -(x ^ 3) by ring, show -x * x ^ 4 = -(x ^ 5) by ring] at hs
  have hp : ramanujanThetaRaw x (x ^ 5) * P (-(x ^ 3)) (x ^ 6) =
      P (x ^ 6) (x ^ 6) * P (-x) (x ^ 2) := by
    rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (a := x) (b := x ^ 5)
      (by rw [← pow_succ']; exact norm_pow_lt hx (by decide)), hs]
    rw [show x * x ^ 5 = x ^ 6 by ring]
    ring_nf
  have hc := (ramanujan_psi_f_chi_eq_qPochhammer (x ^ 3) (norm_pow_lt hx (by decide))).2.2.1
  simp only [← pow_mul] at hc
  norm_num only at hc
  rw [(ramanujan_psi_f_chi_eq_qPochhammer x hx).2.2.1, hc] at hp
  have n₁ := diag_ne_zero hx
  have n₃ := diag_ne_zero (norm_pow_lt hx (by decide : (3 : ℕ) ≠ 0))
  have n₄ := diag_ne_zero (norm_pow_lt hx (by decide : (4 : ℕ) ≠ 0))
  have n₆ := diag_ne_zero (norm_pow_lt hx (by decide : (6 : ℕ) ≠ 0))
  have n₁₂ := diag_ne_zero (norm_pow_lt hx (by decide : (12 : ℕ) ≠ 0))
  field_simp at hp ⊢
  linear_combination hp

private lemma theta_one (x : ℂ) (hx : ‖x‖ < 1) :
    ramanujanThetaRaw 1 x = 2 * P (x ^ 2) (x ^ 2) ^ 2 / P x x := by
  have n₁ := diag_ne_zero hx
  have hp : P x x * P (-x) x = P (x ^ 2) (x ^ 2) := by
    apply ((hasProd_qPochhammerInf x x hx).mul
      (hasProd_qPochhammerInf (-x) x hx)).unique
    exact (hasProd_qPochhammerInf (x ^ 2) (x ^ 2) (norm_pow_lt hx (by decide))).congr_fun
      fun n => by ring
  have hh : P (-1) x = 2 * P (-x) x := by
    have ht := hasProd_qPochhammerInf (-x) x hx
    have htail : HasProd (fun n : ℕ => 1 - (-1 : ℂ) * x ^ (n + 1)) (P (-x) x) :=
      ht.congr_fun fun n => by rw [pow_succ]; ring
    rw [qPochhammerInfRaw_eq_tprod, tprod_eq_zero_mul' htail.multipliable, htail.tprod_eq]
    norm_num
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (by simpa using hx)]
  simp only [one_mul, hh]
  rw [← hp]
  field_simp

private lemma analytic_euler_relations (x : ℂ) (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    let f (k : ℕ) := eulerFunction (x ^ k)
    f 2 ^ 3 * f 3 ^ 6 * f 12 ^ 3 + f 1 ^ 4 * f 2 * f 3 ^ 2 * f 6 ^ 2 * f 12 ^ 3 =
        2 * f 1 ^ 2 * f 4 * f 6 ^ 9 ∧
      f 2 ^ 2 * f 3 ^ 4 * f 4 - f 1 ^ 4 * f 6 ^ 2 * f 4 =
        4 * x * f 1 * f 2 ^ 2 * f 3 * f 12 ^ 3 := by
  intro f
  have hf (k : ℕ) (hk : k ≠ 0) : f k = P (x ^ k) (x ^ k) :=
    euler_eq_diag (norm_pow_lt hx hk)
  have h₃ := norm_pow_lt hx (by decide : (3 : ℕ) ≠ 0)
  have he₃ : x * x ^ 2 = x ^ 3 := by ring
  have he₂ : x * x = x ^ 2 := by ring
  have he₄ : x ^ 2 * x ^ 2 = x ^ 4 := by ring
  have hdiv : x ^ 2 / x = x := by field_simp
  have hp := ramanujanTheta_mul_of_mul_eq (a := x) (b := x ^ 2) (c := x) (d := x ^ 2)
    hx0 (by rwa [he₃]) rfl
  rw [he₃, show x ^ 2 * x = x ^ 3 by ring, he₂, he₄,
    show x ^ 4 * x ^ 2 = x ^ 6 by ring, show x ^ 4 * x = x ^ 5 by ring,
    div_self hx0, hdiv] at hp
  have hm := ramanujanTheta_mul_of_mul_eq (a := -x) (b := -x ^ 2)
    (c := -x) (d := -x ^ 2) (neg_ne_zero.mpr hx0)
    (by simpa only [neg_mul_neg, he₃] using h₃) rfl
  simp only [neg_mul_neg, neg_sq] at hm
  rw [he₃, show x ^ 2 * x = x ^ 3 by ring, he₂, he₄,
    div_self (neg_ne_zero.mpr hx0), show -(x ^ 2) / -x = x by field_simp,
    show x ^ 2 * -(x ^ 2) * -(x ^ 2) = x ^ 6 by ring,
    show x ^ 2 * -(x ^ 2) * -x = x ^ 5 by ring] at hm
  have hp' : ramanujanThetaRaw x (x ^ 2) ^ 2 =
      ramanujanThetaRaw (x ^ 3) (x ^ 3) * ramanujanThetaRaw (x ^ 2) (x ^ 4) +
        x * ramanujanThetaRaw 1 (x ^ 6) * ramanujanThetaRaw x (x ^ 5) := by
    simpa only [pow_two, mul_assoc] using hp
  have hm' : ramanujanThetaRaw (-x) (-x ^ 2) ^ 2 =
      ramanujanThetaRaw (x ^ 3) (x ^ 3) * ramanujanThetaRaw (x ^ 2) (x ^ 4) -
        x * ramanujanThetaRaw 1 (x ^ 6) * ramanujanThetaRaw x (x ^ 5) := by
    simpa only [pow_two, neg_mul, sub_eq_add_neg, mul_assoc] using hm
  rw [theta_one_two x hx] at hp'
  rw [theta_euler x hx] at hm'
  have ht₂ := theta_one_two (x ^ 2) (norm_pow_lt hx (by decide))
  simp only [← pow_mul] at ht₂
  norm_num only at ht₂
  rw [(theta_diagonal (x ^ 3) h₃).2, ht₂, theta_one (x ^ 6) (norm_pow_lt hx (by decide)),
    theta_one_five x hx] at hp' hm'
  simp only [← pow_mul] at hp' hm'
  norm_num only at hp' hm'
  have hp'' : (f 2 * f 3 ^ 2 / (f 1 * f 6)) ^ 2 =
      f 6 ^ 5 / (f 3 ^ 2 * f 12 ^ 2) * (f 4 * f 6 ^ 2 / (f 2 * f 12)) +
        x * (2 * f 12 ^ 2 / f 6) * (f 2 ^ 2 * f 3 * f 12 / (f 1 * f 4 * f 6)) := by
    simpa only [hf 1 (by decide), hf 2 (by decide), hf 3 (by decide), hf 4 (by decide),
      hf 6 (by decide), hf 12 (by decide), pow_one] using hp'
  have hm'' : f 1 ^ 2 =
      f 6 ^ 5 / (f 3 ^ 2 * f 12 ^ 2) * (f 4 * f 6 ^ 2 / (f 2 * f 12)) -
        x * (2 * f 12 ^ 2 / f 6) * (f 2 ^ 2 * f 3 * f 12 / (f 1 * f 4 * f 6)) := by
    simpa only [hf 1 (by decide), hf 2 (by decide), hf 3 (by decide), hf 4 (by decide),
      hf 6 (by decide), hf 12 (by decide), pow_one] using hm'
  have hn (k : ℕ) (hk : k ≠ 0) : f k ≠ 0 := by
    rw [hf k hk]; exact diag_ne_zero (norm_pow_lt hx hk)
  have n₁ := hn 1 (by decide); have n₂ := hn 2 (by decide); have n₃ := hn 3 (by decide)
  have n₄ := hn 4 (by decide); have n₆ := hn 6 (by decide); have n₁₂ := hn 12 (by decide)
  have hsum : (f 2 * f 3 ^ 2 / (f 1 * f 6)) ^ 2 + f 1 ^ 2 =
      2 * (f 6 ^ 5 / (f 3 ^ 2 * f 12 ^ 2) * (f 4 * f 6 ^ 2 / (f 2 * f 12))) := by
    linear_combination hp'' + hm''
  have hdiff : (f 2 * f 3 ^ 2 / (f 1 * f 6)) ^ 2 - f 1 ^ 2 =
      2 * x * (2 * f 12 ^ 2 / f 6) * (f 2 ^ 2 * f 3 * f 12 / (f 1 * f 4 * f 6)) := by
    linear_combination hp'' - hm''
  constructor
  · field_simp at hsum
    linear_combination hsum
  · field_simp at hdiff
    linear_combination hdiff

private lemma formal_euler_relations :
    𝔣 2 ^ 3 * 𝔣 3 ^ 6 * 𝔣 12 ^ 3 + 𝔣 1 ^ 4 * 𝔣 2 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 * 𝔣 12 ^ 3 =
        2 * 𝔣 1 ^ 2 * 𝔣 4 * 𝔣 6 ^ 9 ∧
      𝔣 2 ^ 2 * 𝔣 3 ^ 4 * 𝔣 4 - 𝔣 1 ^ 4 * 𝔣 6 ^ 2 * 𝔣 4 =
        4 * X * 𝔣 1 * 𝔣 2 ^ 2 * 𝔣 3 * 𝔣 12 ^ 3 := by
  let f (k : ℕ) : MvPolynomial (Option ℕ) ℤ := MvPolynomial.X (some (k - 1))
  let x : MvPolynomial (Option ℕ) ℤ := MvPolynomial.X none
  constructor
  · have h := eulerPolynomial_zero
      (f 2 ^ 3 * f 3 ^ 6 * f 12 ^ 3 + f 1 ^ 4 * f 2 * f 3 ^ 2 * f 6 ^ 2 * f 12 ^ 3 -
        2 * f 1 ^ 2 * f 4 * f 6 ^ 9)
      (fun q hq0 hq => by
        simpa [f, x, analyticVar, sub_eq_zero] using (analytic_euler_relations q hq0 hq).1)
    simpa [f, x, eulerVar, sub_eq_zero] using h
  · have h := eulerPolynomial_zero
      (f 2 ^ 2 * f 3 ^ 4 * f 4 - f 1 ^ 4 * f 6 ^ 2 * f 4 -
        4 * x * f 1 * f 2 ^ 2 * f 3 * f 12 ^ 3)
      (fun q hq0 hq => by
        simpa [f, x, analyticVar, sub_eq_zero] using (analytic_euler_relations q hq0 hq).2)
    simpa [f, x, eulerVar, sub_eq_zero] using h

private lemma formal_six_nine_relation :
    𝔣 2 * 𝔣 4 ^ 3 * 𝔣 6 ^ 9 = 𝔣 4 ^ 8 * 𝔣 6 ^ 4 * 𝔣 12 - X ^ 2 * 𝔣 2 ^ 4 * 𝔣 12 ^ 9 := by
  let f (k : ℕ) : MvPolynomial (Option ℕ) ℤ := MvPolynomial.X (some (k - 1))
  let x : MvPolynomial (Option ℕ) ℤ := MvPolynomial.X none
  have h3 : 𝔣 3 * 𝔣 6 ^ 3 * 𝔣 9 ^ 9 = 𝔣 6 ^ 8 * 𝔣 9 ^ 4 * 𝔣 18 - X ^ 3 * 𝔣 3 ^ 4 * 𝔣 18 ^ 9 := by
    have h := eulerPolynomial_zero
      (f 3 * f 6 ^ 3 * f 9 ^ 9 - (f 6 ^ 8 * f 9 ^ 4 * f 18 - x ^ 3 * f 3 ^ 4 * f 18 ^ 9))
      (fun q _ hq => by
        have hc := eulerFunction_six_cube_nine_six_div_eq q hq
        have hf (k : ℕ) (hk : k ≠ 0) : eulerFunction (q ^ k) = P (q ^ k) (q ^ k) :=
          euler_eq_diag (norm_pow_lt hq hk)
        have hn (k : ℕ) (hk : k ≠ 0) : eulerFunction (q ^ k) ≠ 0 := by
          rw [hf k hk]; exact diag_ne_zero (norm_pow_lt hq hk)
        have h3 := hn 3 (by decide); have h9 := hn 9 (by decide); have h18 := hn 18 (by decide)
        simp only [qPochhammerInf, dite_false, OfNat.ofNat_ne_zero, ← hf 3 (by decide),
          ← hf 6 (by decide), ← hf 9 (by decide), ← hf 18 (by decide)] at hc
        field_simp at hc
        simpa [f, x, analyticVar, sub_eq_zero] using show
          eulerFunction (q ^ 3) * eulerFunction (q ^ 6) ^ 3 * eulerFunction (q ^ 9) ^ 9 =
            eulerFunction (q ^ 6) ^ 8 * eulerFunction (q ^ 9) ^ 4 * eulerFunction (q ^ 18) -
              q ^ 3 * eulerFunction (q ^ 3) ^ 4 * eulerFunction (q ^ 18) ^ 9 by
          linear_combination hc)
    simpa [f, x, eulerVar, sub_eq_zero] using h
  have hexp (d k : ℕ) (hd : d ≠ 0) (hk : k ≠ 0) : expand d hd (𝔣 k) = 𝔣 (d * k) := by
    rw [qEulerProduct_eq_expand k hk, qEulerProduct_eq_expand (d * k) (Nat.mul_ne_zero hd hk),
      expand_mul]
  have h1 : 𝔣 1 * 𝔣 2 ^ 3 * 𝔣 3 ^ 9 = 𝔣 2 ^ 8 * 𝔣 3 ^ 4 * 𝔣 6 - X * 𝔣 1 ^ 4 * 𝔣 6 ^ 9 := by
    have h3' : expand 3 (by decide) (𝔣 1 * 𝔣 2 ^ 3 * 𝔣 3 ^ 9) =
        expand 3 (by decide) (𝔣 2 ^ 8 * 𝔣 3 ^ 4 * 𝔣 6 - X * 𝔣 1 ^ 4 * 𝔣 6 ^ 9) := by
      simpa only [map_mul, map_pow, map_sub, expand_X,
        hexp 3 1 (by decide) (by decide), hexp 3 2 (by decide) (by decide),
        hexp 3 3 (by decide) (by decide), hexp 3 6 (by decide) (by decide)] using h3
    ext n
    simpa only [coeff_expand_mul] using congrArg (coeff (3 * n)) h3'
  have h2 := congrArg (expand 2 (by decide)) h1
  simpa only [map_mul, map_pow, map_sub, expand_X,
    hexp 2 1 (by decide) (by decide), hexp 2 2 (by decide) (by decide),
    hexp 2 3 (by decide) (by decide), hexp 2 6 (by decide) (by decide)] using h2

/-! ### Generating function for POND partitions -/

private theorem isUnit_qEulerProduct {k : ℕ} (hk : 1 ≤ k) : IsUnit (𝔣 k) :=
  isUnit_iff_constantCoeff.mpr (by simp [constantCoeff_qEulerProduct hk])

private def pondWeight (i c : ℕ) : ℤ := if Odd i → c ≠ 1 then 1 else 0

private theorem pond_genFun_eq :
    Nat.Partition.genFun pondWeight = PowerSeries.mk fun n => (pondCount n : ℤ) := by
  ext n
  simp_rw [Nat.Partition.coeff_genFun, Finsupp.prod, pondWeight, Finset.prod_boole]
  simp [pondCount, IsPondParts]

private theorem hasProd_euler (k : ℕ) (hk : 0 < k) :
    HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - (X ^ (i + 1)) ^ k) (𝔣 k) := by
  suffices Multipliable (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (i + 1))) by
    simpa [qEulerProduct, ← pow_mul, mul_comm] using this.hasProd
  simp_rw [sub_eq_add_neg]
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  simp only [order_neg, order_X_pow]
  exact ENat.tendsto_natCast_nhds_top.comp <| Filter.tendsto_atTop_mono
    (fun i => Nat.le_mul_of_pos_left (i + 1) hk) (Filter.tendsto_add_atTop_nat 1)

private theorem hasProd_pond_correction :
    HasProd (fun i : ℕ => if Odd (i + 1) then
      1 - (X : ℤ⟦X⟧) ^ (i + 1) + (X ^ (i + 1)) ^ 2 else 1)
      (𝔣 1 * (PowerSeries.mk fun n => (pondCount n : ℤ))) := by
  rw [← pond_genFun_eq]
  have heuler := hasProd_euler 1 (by decide)
  simp only [pow_one] at heuler
  apply (heuler.mul (Nat.Partition.hasProd_genFun pondWeight)).congr_fun
  intro i
  let y : ℤ⟦X⟧ := X ^ (i + 1)
  let omitted := if Odd (i + 1) then y else 0
  have hy : y.constantCoeff = 0 := by simp [y]
  have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hy
  have h := hs.hasSum.sub (hasSum_ite_eq (1 : ℕ) omitted)
  have hfactor : 1 + ∑' j : ℕ, pondWeight (i + 1) (j + 1) • y ^ (j + 1) =
      (∑' j : ℕ, y ^ j) - omitted := by
    rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]
    simp only [pow_zero, Nat.zero_ne_one, ite_false, sub_zero]
    congr 1
    apply tsum_congr
    intro j
    by_cases he : Odd (i + 1) <;> cases j <;> simp [pondWeight, omitted, he]
  simp only [pow_mul]
  change (if Odd (i + 1) then 1 - y + y ^ 2 else 1) =
    (1 - y) * (1 + ∑' j : ℕ, pondWeight (i + 1) (j + 1) • y ^ (j + 1))
  rw [hfactor, mul_sub, mul_comm (1 - y) (∑' j : ℕ, y ^ j),
    WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hy]
  by_cases he : Odd (i + 1) <;> simp [omitted, he]
  ring

private theorem hasProd_evenEuler (k : ℕ) (hk : 0 < k) :
    HasProd (fun i : ℕ => if Even (i + 1) then 1 - ((X : ℤ⟦X⟧) ^ (i + 1)) ^ k else 1)
      (𝔣 (2 * k)) := by
  rw [← one_mul (𝔣 (2 * k))]
  apply HasProd.even_mul_odd
  · apply hasProd_one.congr_fun
    intro i
    simp [parity_simps]
  · apply (hasProd_euler (2 * k) (by omega)).congr_fun
    intro i
    rw [ite_eq_left (show Even (2 * i + 1 + 1) from ⟨i + 1, by omega⟩), ← pow_mul, ← pow_mul]
    ring_nf

private theorem pond_genFun_identity :
    𝔣 2 ^ 2 * 𝔣 3 * 𝔣 12 * (PowerSeries.mk fun n => (pondCount n : ℤ)) = 𝔣 4 * 𝔣 6 ^ 2 := by
  have lhs := (((hasProd_euler 3 (by decide)).mul hasProd_pond_correction).mul
    ((hasProd_evenEuler 1 (by decide)).mul (hasProd_euler 2 (by decide)))).mul
    (hasProd_evenEuler 6 (by decide))
  have rhs := (((hasProd_euler 1 (by decide)).mul (hasProd_evenEuler 2 (by decide))).mul
    (hasProd_evenEuler 3 (by decide))).mul (hasProd_euler 6 (by decide))
  have key : 𝔣 1 * (𝔣 2 ^ 2 * 𝔣 3 * 𝔣 12 * (PowerSeries.mk fun n => (pondCount n : ℤ))) =
      𝔣 1 * (𝔣 4 * 𝔣 6 ^ 2) := by
    have := HasProd.unique lhs (rhs.congr_fun fun i => by
      by_cases he : Odd (i + 1)
      · have hne : ¬ Even (i + 1) := Nat.not_even_iff_odd.mpr he
        simp only [he, hne, ite_true, ite_false]
        ring
      · have hev : Even (i + 1) := Nat.not_odd_iff_even.mp he
        simp only [he, hev, ite_true, ite_false]
        ring)
    linear_combination this
  exact (isUnit_qEulerProduct le_rfl).mul_left_cancel key

/-! ### Mod-3 dissection machinery for internal congruences -/

local notation "R3" => (ZMod 3)⟦X⟧

private instance : CharP R3 3 := charP_of_injective_ringHom C_injective 3

private noncomputable def e3 (k : ℕ) : R3 :=
  map (Int.castRingHom (ZMod 3)) (qEulerProduct k)

private theorem e3_constant (k : ℕ) (hk : 1 ≤ k) : constantCoeff (e3 k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp only [e3, coeff_map, coeff_zero_eq_constantCoeff,
    constantCoeff_qEulerProduct hk, Int.coe_castRingHom, Int.cast_one]

private theorem e3_cube (k : ℕ) (hk : 1 ≤ k) : e3 k ^ 3 = e3 (3 * k) := by
  ext n
  have h := qEulerProduct_pow_prime_pow_congruence 3 1 1 k (by decide)
    (by decide) (by decide) hk n
  have hc : ((coeff n (qEulerProduct k ^ 3) : ℤ) : ZMod 3) =
      ((coeff n (qEulerProduct (3 * k)) : ℤ) : ZMod 3) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 3).mpr
    simpa only [pow_one, mul_one, Nat.sub_self, pow_zero] using h
  simpa only [e3, ← map_pow, coeff_map, Int.coe_castRingHom] using hc

private theorem e3_expand (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    e3 (p * k) = expand p (by omega) (e3 k) := by
  simp only [e3, qEulerProduct_eq_expand (p * k) (by positivity),
    qEulerProduct_eq_expand k (by omega), expand_mul_eq_comp p (by omega) k (by omega),
    AlgHom.comp_apply, map_expand]

private noncomputable def u3 (k : ℕ) : R3ˣ :=
  if hk : 1 ≤ k then
    { val := e3 k
      inv := invOfUnit (e3 k) 1
      val_inv := mul_invOfUnit (e3 k) 1 (by simpa using e3_constant k hk)
      inv_val := invOfUnit_mul (e3 k) 1 (by simpa using e3_constant k hk) }
  else 1

private theorem coe_u3 (k : ℕ) (hk : 1 ≤ k) : (u3 k : R3) = e3 k := by
  simp [u3, hk]

private theorem u3_cube (k : ℕ) (hk : 1 ≤ k) : u3 k ^ 3 = u3 (3 * k) := by
  apply Units.val_injective
  simpa only [Units.val_pow_eq_pow_val, coe_u3 k hk, coe_u3 (3 * k) (by omega)] using e3_cube k hk

private theorem u3_expand (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    u3 (p * k) = Units.map (expand p (by omega)).toMonoidHom (u3 k) := by
  apply Units.val_injective
  simpa [Units.coe_map, coe_u3 k hk, coe_u3 (p * k) (by nlinarith)] using e3_expand p k hp hk

private noncomputable def triple3 : R3 →+* R3 := (expand 3 (by decide)).toRingHom

private noncomputable def double3 : R3 →+* R3 := (expand 2 (by decide)).toRingHom

private theorem triple3_X : triple3 (X : R3) = X ^ 3 := by simp [triple3]

private theorem double3_X : double3 (X : R3) = X ^ 2 := by simp [double3]

private theorem triple3_cube (f : R3) : triple3 f = f ^ 3 := by
  simpa [triple3, ZMod.card] using FiniteField.PowerSeries.expand_card f

private theorem double3_triple3 (f : R3) : double3 (triple3 f) = triple3 (double3 f) := by
  rw [triple3_cube, map_pow, triple3_cube]

private noncomputable def slice3 (r : ℕ) : R3 →+ R3 where
  toFun f := mk fun n => coeff (3 * n + r) f
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

private theorem coeff_slice3 (r n : ℕ) (f : R3) :
    coeff n (slice3 r f) = coeff (3 * n + r) f := by
  change coeff n (mk fun k => coeff (3 * k + r) f) = coeff (3 * n + r) f
  simp only [coeff_mk]

private theorem slice3_shift (r s : ℕ) (f : R3) (hr : r < 3) (hs : s < 3) :
    slice3 r (X ^ s * triple3 f) = if r = s then f else 0 := by
  by_cases hrs : r = s
  · rw [ite_eq_left hrs]
    subst s
    ext n
    rw [coeff_slice3]
    have hle : r ≤ 3 * n + r := by omega
    simp [coeff_X_pow_mul', hle, triple3, coeff_expand_mul]
  · rw [ite_eq_right hrs]
    ext n
    rw [coeff_slice3, map_zero]
    by_cases hle : s ≤ 3 * n + r
    · have hdiv : ¬ 3 ∣ 3 * n + r - s := by omega
      simp [coeff_X_pow_mul', triple3, hle, coeff_expand, hdiv]
    · simp [coeff_X_pow_mul', hle]

private theorem slice3_triple (r : ℕ) (f : R3) (hr : r < 3) :
    slice3 r (triple3 f) = if r = 0 then f else 0 := by
  simpa using slice3_shift r 0 f hr (by decide)

private theorem slice3_X (r : ℕ) (f : R3) (hr : r < 3) :
    slice3 r (X * triple3 f) = if r = 1 then f else 0 := by
  simpa using slice3_shift r 1 f hr (by decide)

private theorem reconstruct3 (f : R3) : f = triple3 (slice3 0 f) +
    X * triple3 (slice3 1 f) + X ^ 2 * triple3 (slice3 2 f) := by
  ext n
  have htr (g : R3) (k : ℕ) :
      coeff k (triple3 g) = if 3 ∣ k then coeff (k / 3) g else 0 := by
    simpa [triple3] using coeff_expand 3 (by decide) g (n := k)
  have hX (g : R3) (k : ℕ) :
      coeff k (X * g) = if 1 ≤ k then coeff (k - 1) g else 0 := by
    simpa using coeff_X_pow_mul' g 1 k
  simp only [map_add, hX, coeff_X_pow_mul', htr, coeff_slice3]
  split_ifs <;> simp only [add_zero, zero_add] <;>
    first | omega | (apply congrArg (fun k : ℕ => coeff k f); omega)

private theorem slice3_mul_triple (r : ℕ) (f g : R3) (hr : r < 3) :
    slice3 r (triple3 f * g) = f * slice3 r g := by
  have h : triple3 f * g = triple3 (f * slice3 0 g) + X * triple3 (f * slice3 1 g) +
      X ^ 2 * triple3 (f * slice3 2 g) := by
    conv_lhs => rw [reconstruct3 g]
    simp only [map_mul]
    ring
  rw [h]
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  all_goals
    simp (disch := omega) only [map_add, slice3_triple, slice3_X, slice3_shift]
    simp

private theorem three_eq_zero_R3 : (3 : R3) = 0 := CharP.cast_eq_zero R3 3

private theorem two_eq_neg_one_R3 : (2 : R3) = -1 := by
  linear_combination three_eq_zero_R3

private theorem u3_div_eq_div {a b c d : R3ˣ} (h : (a : R3) * (d : R3) = (c : R3) * (b : R3)) :
    a / b = c / d := by
  have hab : a * d = c * b := Units.val_injective (by simpa only [Units.val_mul] using h)
  rw [div_eq_iff_eq_mul, div_mul_eq_mul_div, eq_comm, div_eq_iff_eq_mul, hab, mul_comm]

private theorem triple3_val (x y : R3ˣ) (h : Units.map triple3.toMonoidHom x = y) :
    triple3 (x : R3) = (y : R3) :=
  congrArg Units.val h

private theorem double3_val (x y : R3ˣ) (h : Units.map double3.toMonoidHom x = y) :
    double3 (x : R3) = (y : R3) :=
  congrArg Units.val h

private theorem psi3_split :
    ((u3 2 ^ 2 / u3 1 : R3ˣ) : R3) =
      triple3 ((u3 2 * u3 3 ^ 2 / (u3 1 * u3 6) : R3ˣ) : R3) +
        X * triple3 ((u3 6 ^ 2 / u3 3 : R3ˣ) : R3) := by
  have h := congrArg (map (Int.castRingHom (ZMod 3))) f2_sq_div_f1_dissection
  simp only [map_mul, map_pow, map_add, map_X] at h
  have ha : triple3 ((u3 2 * u3 3 ^ 2 / (u3 1 * u3 6) : R3ˣ) : R3) =
      ((u3 6 * u3 9 ^ 2 / (u3 3 * u3 18) : R3ˣ) : R3) := by
    apply triple3_val
    simp only [triple3, map_mul, map_pow, map_div, ← u3_expand 3 2 (by decide) (by decide),
      ← u3_expand 3 3 (by decide) (by decide), ← u3_expand 3 1 (by decide) (by decide),
      ← u3_expand 3 6 (by decide) (by decide)]
  have hb : triple3 ((u3 6 ^ 2 / u3 3 : R3ˣ) : R3) = ((u3 18 ^ 2 / u3 9 : R3ˣ) : R3) := by
    apply triple3_val
    simp only [triple3, map_pow, map_div, ← u3_expand 3 6 (by decide) (by decide),
      ← u3_expand 3 3 (by decide) (by decide)]
  rw [ha, hb]
  apply mul_left_cancel₀ (Units.ne_zero (u3 1 * u3 3 * u3 9 * u3 18))
  rw [mul_add, ← Units.val_mul, ← Units.val_mul, mul_left_comm _ X, ← Units.val_mul]
  have he1 : (u3 1 * u3 3 * u3 9 * u3 18) * (u3 2 ^ 2 / u3 1) = u3 2 ^ 2 * u3 3 * u3 9 * u3 18 := by
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have he2 : (u3 1 * u3 3 * u3 9 * u3 18) * (u3 6 * u3 9 ^ 2 / (u3 3 * u3 18)) =
      u3 1 * u3 6 * u3 9 ^ 3 := by
    simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]
  have he3 : (u3 1 * u3 3 * u3 9 * u3 18) * (u3 18 ^ 2 / u3 9) = u3 1 * u3 3 * u3 18 ^ 3 := by
    simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]
  rw [he1, he2, he3]
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, coe_u3 1 (by decide), coe_u3 2 (by decide),
    coe_u3 3 (by decide), coe_u3 6 (by decide), coe_u3 9 (by decide), coe_u3 18 (by decide), e3,
    mul_assoc] using h

private theorem theta3_split :
    ((u3 1 ^ 2 / u3 2 : R3ˣ) : R3) =
      triple3 ((u3 3 ^ 2 / u3 6 : R3ˣ) : R3) +
        X * triple3 ((u3 1 * u3 6 ^ 2 / (u3 2 * u3 3) : R3ˣ) : R3) := by
  have h := congrArg (map (Int.castRingHom (ZMod 3))) qEulerProduct_sq_div_three_dissection
  simp only [map_mul, map_pow, map_sub, map_X, map_ofNat] at h
  have ha : triple3 ((u3 3 ^ 2 / u3 6 : R3ˣ) : R3) = ((u3 9 ^ 2 / u3 18 : R3ˣ) : R3) := by
    apply triple3_val
    simp only [triple3, map_pow, map_div, ← u3_expand 3 3 (by decide) (by decide),
      ← u3_expand 3 6 (by decide) (by decide)]
  have hb : triple3 ((u3 1 * u3 6 ^ 2 / (u3 2 * u3 3) : R3ˣ) : R3) =
      ((u3 3 * u3 18 ^ 2 / (u3 6 * u3 9) : R3ˣ) : R3) := by
    apply triple3_val
    simp only [triple3, map_mul, map_pow, map_div, ← u3_expand 3 1 (by decide) (by decide),
      ← u3_expand 3 6 (by decide) (by decide), ← u3_expand 3 2 (by decide) (by decide),
      ← u3_expand 3 3 (by decide) (by decide)]
  rw [ha, hb]
  apply mul_left_cancel₀ (Units.ne_zero (u3 2 * u3 6 * u3 9 * u3 18))
  rw [mul_add, ← Units.val_mul, ← Units.val_mul, mul_left_comm _ X, ← Units.val_mul]
  have he1 : (u3 2 * u3 6 * u3 9 * u3 18) * (u3 1 ^ 2 / u3 2) =
      u3 1 ^ 2 * u3 6 * u3 9 * u3 18 := by
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have he2 : (u3 2 * u3 6 * u3 9 * u3 18) * (u3 9 ^ 2 / u3 18) = u3 2 * u3 6 * u3 9 ^ 3 := by
    simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]
  have he3 : (u3 2 * u3 6 * u3 9 * u3 18) * (u3 3 * u3 18 ^ 2 / (u3 6 * u3 9)) =
      u3 2 * u3 3 * u3 18 ^ 3 := by
    simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]
  rw [he1, he2, he3]
  have h' : e3 1 ^ 2 * e3 6 * e3 9 * e3 18 =
      e3 2 * e3 6 * e3 9 ^ 3 + X * (e3 2 * e3 3 * e3 18 ^ 3) := by
    change e3 1 ^ 2 * e3 6 * e3 9 * e3 18 =
      e3 2 * e3 6 * e3 9 ^ 3 - 2 * X * e3 2 * e3 3 * e3 18 ^ 3 at h
    linear_combination h - (X * e3 2 * e3 3 * e3 18 ^ 3) * three_eq_zero_R3
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, coe_u3 1 (by decide), coe_u3 2 (by decide),
    coe_u3 3 (by decide), coe_u3 6 (by decide), coe_u3 9 (by decide), coe_u3 18 (by decide),
    mul_assoc] using h'

private theorem product3_split :
    ((u3 1 * u3 2 : R3ˣ) : R3) =
      triple3 ((u3 2 * u3 3 ^ 4 / (u3 1 * u3 6 ^ 2) : R3ˣ) : R3) -
        X * triple3 ((u3 3 * u3 6 : R3ˣ) : R3) +
        X ^ 2 * triple3 ((u3 1 * u3 6 ^ 4 / (u3 2 * u3 3 ^ 2) : R3ˣ) : R3) := by
  have h := congrArg (map (Int.castRingHom (ZMod 3))) f1_f2_dissection
  simp only [map_mul, map_pow, map_sub, map_X, map_ofNat] at h
  have ha : triple3 ((u3 2 * u3 3 ^ 4 / (u3 1 * u3 6 ^ 2) : R3ˣ) : R3) =
      ((u3 6 * u3 9 ^ 4 / (u3 3 * u3 18 ^ 2) : R3ˣ) : R3) := by
    apply triple3_val
    simp only [triple3, map_mul, map_pow, map_div, ← u3_expand 3 2 (by decide) (by decide),
      ← u3_expand 3 3 (by decide) (by decide), ← u3_expand 3 1 (by decide) (by decide),
      ← u3_expand 3 6 (by decide) (by decide)]
  have hb : triple3 ((u3 3 * u3 6 : R3ˣ) : R3) = ((u3 9 * u3 18 : R3ˣ) : R3) := by
    apply triple3_val
    simp only [triple3, map_mul, ← u3_expand 3 3 (by decide) (by decide),
      ← u3_expand 3 6 (by decide) (by decide)]
  have hc : triple3 ((u3 1 * u3 6 ^ 4 / (u3 2 * u3 3 ^ 2) : R3ˣ) : R3) =
      ((u3 3 * u3 18 ^ 4 / (u3 6 * u3 9 ^ 2) : R3ˣ) : R3) := by
    apply triple3_val
    simp only [triple3, map_mul, map_pow, map_div, ← u3_expand 3 1 (by decide) (by decide),
      ← u3_expand 3 6 (by decide) (by decide), ← u3_expand 3 2 (by decide) (by decide),
      ← u3_expand 3 3 (by decide) (by decide)]
  rw [ha, hb, hc]
  apply mul_left_cancel₀ (Units.ne_zero (u3 3 * u3 6 * u3 9 ^ 2 * u3 18 ^ 2))
  rw [mul_add, mul_sub, ← Units.val_mul, ← Units.val_mul, mul_left_comm _ X, ← Units.val_mul,
    mul_left_comm _ (X ^ 2), ← Units.val_mul]
  have he1 : (u3 3 * u3 6 * u3 9 ^ 2 * u3 18 ^ 2) * (u3 1 * u3 2) =
      u3 1 * u3 2 * u3 3 * u3 6 * u3 9 ^ 2 * u3 18 ^ 2 := by
    apply Units.val_injective; simp only [Units.val_mul, Units.val_pow_eq_pow_val]; ring
  have he2 : (u3 3 * u3 6 * u3 9 ^ 2 * u3 18 ^ 2) * (u3 6 * u3 9 ^ 4 / (u3 3 * u3 18 ^ 2)) =
      u3 6 ^ 2 * u3 9 ^ 6 := by
    simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]
  have he3 : (u3 3 * u3 6 * u3 9 ^ 2 * u3 18 ^ 2) * (u3 9 * u3 18) =
      u3 3 * u3 6 * u3 9 ^ 3 * u3 18 ^ 3 := by
    apply Units.val_injective; simp only [Units.val_mul, Units.val_pow_eq_pow_val]; ring
  have he4 : (u3 3 * u3 6 * u3 9 ^ 2 * u3 18 ^ 2) * (u3 3 * u3 18 ^ 4 / (u3 6 * u3 9 ^ 2)) =
      u3 3 ^ 2 * u3 18 ^ 6 := by
    simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]
  rw [he1, he2, he3, he4]
  have h' : e3 1 * e3 2 * e3 3 * e3 6 * e3 9 ^ 2 * e3 18 ^ 2 =
      e3 6 ^ 2 * e3 9 ^ 6 - X * (e3 3 * e3 6 * e3 9 ^ 3 * e3 18 ^ 3) +
        X ^ 2 * (e3 3 ^ 2 * e3 18 ^ 6) := by
    change e3 1 * e3 2 * e3 3 * e3 6 * e3 9 ^ 2 * e3 18 ^ 2 =
      e3 6 ^ 2 * e3 9 ^ 6 - X * e3 3 * e3 6 * e3 9 ^ 3 * e3 18 ^ 3 -
        2 * X ^ 2 * e3 3 ^ 2 * e3 18 ^ 6 at h
    linear_combination h - (X ^ 2 * e3 3 ^ 2 * e3 18 ^ 6) * three_eq_zero_R3
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, coe_u3 1 (by decide), coe_u3 2 (by decide),
    coe_u3 3 (by decide), coe_u3 6 (by decide), coe_u3 9 (by decide), coe_u3 18 (by decide),
    mul_assoc] using h'

private noncomputable def pondSeries3 : R3 :=
  map (Int.castRingHom (ZMod 3)) (mk fun n => (pondCount n : ℤ))

private noncomputable def pendSeries3 : R3 :=
  map (Int.castRingHom (ZMod 3)) (mk fun n => (pendCount n : ℤ))

private theorem pondSeries3_eq : pondSeries3 = ((u3 2 ^ 4 / (u3 3 * u3 4 ^ 2) : R3ˣ) : R3) := by
  have hg := congrArg (map (Int.castRingHom (ZMod 3))) pond_genFun_identity
  simp only [map_mul, map_pow] at hg
  have h : ((u3 2 ^ 2 * u3 3 * u3 12 : R3ˣ) : R3) * pondSeries3 =
      ((u3 4 * u3 6 ^ 2 : R3ˣ) : R3) := by
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, coe_u3 2 (by decide), coe_u3 3 (by decide),
      coe_u3 4 (by decide), coe_u3 6 (by decide), coe_u3 12 (by decide), e3, pondSeries3,
      mul_assoc] using hg
  apply mul_left_cancel₀ (Units.ne_zero (u3 2 ^ 2 * u3 3 * u3 12))
  rw [h, ← Units.val_mul]
  apply congrArg Units.val
  rw [← u3_cube 2 (by decide), ← u3_cube 4 (by decide)]
  simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]

private theorem slice3_two_pond :
    slice3 2 pondSeries3 = 2 * ((u3 2 * u3 6 * u3 12 / (u3 1 * u3 4) : R3ˣ) : R3) := by
  have hd : double3 ((u3 1 ^ 2 / u3 2 : R3ˣ) : R3) =
      triple3 (double3 ((u3 3 ^ 2 / u3 6 : R3ˣ) : R3)) +
        X ^ 2 * triple3 (double3 ((u3 1 * u3 6 ^ 2 / (u3 2 * u3 3) : R3ˣ) : R3)) := by
    simpa only [map_add, map_mul, double3_X, double3_triple3] using congrArg double3 theta3_split
  have hL : double3 ((u3 1 ^ 2 / u3 2 : R3ˣ) : R3) = ((u3 2 ^ 2 / u3 4 : R3ˣ) : R3) := by
    apply double3_val
    simp only [double3, map_pow, map_div, ← u3_expand 2 1 (by decide) (by decide),
      ← u3_expand 2 2 (by decide) (by decide)]
  have hA : double3 ((u3 3 ^ 2 / u3 6 : R3ˣ) : R3) = ((u3 6 ^ 2 / u3 12 : R3ˣ) : R3) := by
    apply double3_val
    simp only [double3, map_pow, map_div, ← u3_expand 2 3 (by decide) (by decide),
      ← u3_expand 2 6 (by decide) (by decide)]
  have hB : double3 ((u3 1 * u3 6 ^ 2 / (u3 2 * u3 3) : R3ˣ) : R3) =
      ((u3 2 * u3 12 ^ 2 / (u3 4 * u3 6) : R3ˣ) : R3) := by
    apply double3_val
    simp only [double3, map_mul, map_pow, map_div, ← u3_expand 2 1 (by decide) (by decide),
      ← u3_expand 2 6 (by decide) (by decide), ← u3_expand 2 2 (by decide) (by decide),
      ← u3_expand 2 3 (by decide) (by decide)]
  have hinv : triple3 (((u3 1)⁻¹ : R3ˣ) : R3) = (((u3 3)⁻¹ : R3ˣ) : R3) := by
    apply triple3_val
    simp only [triple3, map_inv, ← u3_expand 3 1 (by decide) (by decide)]
  let a : R3 := ((u3 6 ^ 2 / u3 12 : R3ˣ) : R3)
  let b : R3 := ((u3 2 * u3 12 ^ 2 / (u3 4 * u3 6) : R3ˣ) : R3)
  let v : R3 := (((u3 1)⁻¹ : R3ˣ) : R3)
  have hP : pondSeries3 = triple3 (a ^ 2 * v) + X ^ 2 * triple3 (2 * a * b * v) +
      X * triple3 (X * (b ^ 2 * v)) := by
    have h1 : pondSeries3 = (((u3 2 ^ 2 / u3 4 : R3ˣ) : R3) ^ 2) * (((u3 3)⁻¹ : R3ˣ) : R3) := by
      rw [pondSeries3_eq, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
      apply congrArg Units.val
      simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]
    rw [h1, ← hL, hd, hA, hB, ← hinv]
    simp only [a, b, v, map_mul, map_pow, map_ofNat, triple3_X]
    ring
  rw [hP, map_add, map_add, slice3_triple 2 _ (by decide),
    slice3_shift 2 2 _ (by decide) (by decide), slice3_X 2 _ (by decide)]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, zero_add, add_zero]
  simp only [a, b, v, mul_assoc]
  rw [← Units.val_mul, ← Units.val_mul]
  congr 1
  apply congrArg Units.val
  simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]

private theorem slice3_two_two_pond :
    slice3 2 (slice3 2 pondSeries3) =
      2 * ((u3 2 ^ 2 * u3 3 ^ 2 * u3 12 ^ 2 / (u3 1 * u3 6 ^ 2) : R3ˣ) : R3) := by
  have hψ2 : double3 ((u3 2 ^ 2 / u3 1 : R3ˣ) : R3) =
      triple3 (double3 ((u3 2 * u3 3 ^ 2 / (u3 1 * u3 6) : R3ˣ) : R3)) +
        X ^ 2 * triple3 (double3 ((u3 6 ^ 2 / u3 3 : R3ˣ) : R3)) := by
    simpa only [map_add, map_mul, double3_X, double3_triple3] using congrArg double3 psi3_split
  have hL : double3 ((u3 2 ^ 2 / u3 1 : R3ˣ) : R3) = ((u3 4 ^ 2 / u3 2 : R3ˣ) : R3) := by
    apply double3_val
    simp only [double3, map_pow, map_div, ← u3_expand 2 2 (by decide) (by decide),
      ← u3_expand 2 1 (by decide) (by decide)]
  have hA2 : double3 ((u3 2 * u3 3 ^ 2 / (u3 1 * u3 6) : R3ˣ) : R3) =
      ((u3 4 * u3 6 ^ 2 / (u3 2 * u3 12) : R3ˣ) : R3) := by
    apply double3_val
    simp only [double3, map_mul, map_pow, map_div, ← u3_expand 2 2 (by decide) (by decide),
      ← u3_expand 2 3 (by decide) (by decide), ← u3_expand 2 1 (by decide) (by decide),
      ← u3_expand 2 6 (by decide) (by decide)]
  have hB2 : double3 ((u3 6 ^ 2 / u3 3 : R3ˣ) : R3) = ((u3 12 ^ 2 / u3 6 : R3ˣ) : R3) := by
    apply double3_val
    simp only [double3, map_pow, map_div, ← u3_expand 2 6 (by decide) (by decide),
      ← u3_expand 2 3 (by decide) (by decide)]
  have h26 : triple3 ((u3 2 : R3ˣ) : R3) = ((u3 6 : R3ˣ) : R3) := by
    apply triple3_val
    simp only [triple3, ← u3_expand 3 2 (by decide) (by decide)]
  let a1 : R3 := ((u3 2 * u3 3 ^ 2 / (u3 1 * u3 6) : R3ˣ) : R3)
  let b1 : R3 := ((u3 6 ^ 2 / u3 3 : R3ˣ) : R3)
  let a2 : R3 := ((u3 4 * u3 6 ^ 2 / (u3 2 * u3 12) : R3ˣ) : R3)
  let b2 : R3 := ((u3 12 ^ 2 / u3 6 : R3ˣ) : R3)
  let v : R3 := ((u3 2 : R3ˣ) : R3)
  have hG : slice3 2 pondSeries3 =
      triple3 (2 * v * a1 * a2) + X * triple3 (2 * v * b1 * a2) +
        X ^ 2 * triple3 (2 * v * a1 * b2) + triple3 (X * (2 * v * b1 * b2)) := by
    have hfac : slice3 2 pondSeries3 =
        2 * ((u3 6 : R3ˣ) : R3) * ((u3 2 ^ 2 / u3 1 : R3ˣ) : R3) *
          ((u3 4 ^ 2 / u3 2 : R3ˣ) : R3) := by
      rw [slice3_two_pond, mul_assoc (2 : R3), mul_assoc (2 : R3), ← Units.val_mul,
        ← Units.val_mul]
      congr 1
      apply congrArg Units.val
      rw [← u3_cube 4 (by decide)]
      simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]
    rw [hfac, ← h26, psi3_split, ← hL, hψ2, hA2, hB2]
    simp only [a1, b1, a2, b2, v, map_mul, map_ofNat, triple3_X]
    ring
  rw [hG, map_add, map_add, map_add, slice3_triple 2 _ (by decide), slice3_X 2 _ (by decide),
    slice3_shift 2 2 _ (by decide) (by decide), slice3_triple 2 _ (by decide)]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, zero_add, add_zero]
  simp only [a1, b2, v, mul_assoc]
  rw [← Units.val_mul, ← Units.val_mul]
  congr 1
  apply congrArg Units.val
  simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]

private theorem slice3_one_two_two_pond :
    slice3 1 (slice3 2 (slice3 2 pondSeries3)) = slice3 2 pondSeries3 := by
  have hk : triple3 ((u3 1 * u3 4 ^ 2 / u3 2 : R3ˣ) : R3) =
      ((u3 3 * u3 12 ^ 2 / u3 6 : R3ˣ) : R3) := by
    apply triple3_val
    simp only [triple3, map_mul, map_pow, map_div, ← u3_expand 3 1 (by decide) (by decide),
      ← u3_expand 3 4 (by decide) (by decide), ← u3_expand 3 2 (by decide) (by decide)]
  have hH : slice3 2 (slice3 2 pondSeries3) =
      triple3 (2 * ((u3 1 * u3 4 ^ 2 / u3 2 : R3ˣ) : R3) * ((u3 3 ^ 2 / u3 6 : R3ˣ) : R3)) +
        X * triple3 (2 * ((u3 1 * u3 4 ^ 2 / u3 2 : R3ˣ) : R3) *
          ((u3 1 * u3 6 ^ 2 / (u3 2 * u3 3) : R3ˣ) : R3)) := by
    have hfac : slice3 2 (slice3 2 pondSeries3) =
        2 * ((u3 3 * u3 12 ^ 2 / u3 6 : R3ˣ) : R3) * ((u3 1 ^ 2 / u3 2 : R3ˣ) : R3) := by
      rw [slice3_two_two_pond, mul_assoc (2 : R3), ← Units.val_mul]
      congr 1
      apply congrArg Units.val
      rw [div_mul_div_comm]
      apply u3_div_eq_div
      rw [← u3_cube 1 (by decide), ← u3_cube 2 (by decide)]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val]
      ring
    rw [hfac, ← hk, theta3_split]
    simp only [map_mul, map_ofNat]
    ring
  rw [hH, map_add, slice3_triple 1 _ (by decide), slice3_X 1 _ (by decide)]
  simp only [one_ne_zero, ↓reduceIte, zero_add]
  rw [slice3_two_pond, mul_assoc (2 : R3), ← Units.val_mul]
  apply congrArg (2 * ·)
  apply congrArg Units.val
  rw [div_mul_div_comm]
  apply u3_div_eq_div
  rw [← u3_cube 4 (by decide), ← u3_cube 2 (by decide), ← u3_cube 1 (by decide)]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  ring

/-! ### Mod-3 internal congruence for PEND partitions -/

private theorem pendSeries3_eq :
    pendSeries3 = ((u3 2 ^ 2 / u3 1 * (u3 4 ^ 2 / u3 2) / u3 6 : R3ˣ) : R3) := by
  have hg := congrArg (map (Int.castRingHom (ZMod 3))) pendCount_generatingFunction
  simp only [map_mul] at hg
  have h : ((u3 1 * u3 4 * u3 6 : R3ˣ) : R3) * pendSeries3 = ((u3 2 * u3 12 : R3ˣ) : R3) := by
    simpa only [Units.val_mul, coe_u3 1 (by decide), coe_u3 2 (by decide), coe_u3 4 (by decide),
      coe_u3 6 (by decide), coe_u3 12 (by decide), e3, pendSeries3, mul_assoc] using hg
  apply mul_left_cancel₀ (Units.ne_zero (u3 1 * u3 4 * u3 6))
  rw [h, ← Units.val_mul]
  apply congrArg Units.val
  rw [← u3_cube 4 (by decide)]
  simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]

private theorem slice3_one_pend :
    slice3 1 pendSeries3 = ((u3 2 * u3 4 * u3 18 / (u3 3 * u3 12) : R3ˣ) : R3) := by
  have hψ2 : double3 ((u3 2 ^ 2 / u3 1 : R3ˣ) : R3) =
      triple3 (double3 ((u3 2 * u3 3 ^ 2 / (u3 1 * u3 6) : R3ˣ) : R3)) +
        X ^ 2 * triple3 (double3 ((u3 6 ^ 2 / u3 3 : R3ˣ) : R3)) := by
    simpa only [map_add, map_mul, double3_X, double3_triple3] using congrArg double3 psi3_split
  have hL : double3 ((u3 2 ^ 2 / u3 1 : R3ˣ) : R3) = ((u3 4 ^ 2 / u3 2 : R3ˣ) : R3) := by
    apply double3_val
    simp only [double3, map_pow, map_div, ← u3_expand 2 2 (by decide) (by decide),
      ← u3_expand 2 1 (by decide) (by decide)]
  have hA2 : double3 ((u3 2 * u3 3 ^ 2 / (u3 1 * u3 6) : R3ˣ) : R3) =
      ((u3 4 * u3 6 ^ 2 / (u3 2 * u3 12) : R3ˣ) : R3) := by
    apply double3_val
    simp only [double3, map_mul, map_pow, map_div, ← u3_expand 2 2 (by decide) (by decide),
      ← u3_expand 2 3 (by decide) (by decide), ← u3_expand 2 1 (by decide) (by decide),
      ← u3_expand 2 6 (by decide) (by decide)]
  have hinv : triple3 (((u3 2)⁻¹ : R3ˣ) : R3) = (((u3 6)⁻¹ : R3ˣ) : R3) := by
    apply triple3_val
    simp only [triple3, map_inv, ← u3_expand 3 2 (by decide) (by decide)]
  let a : R3 := ((u3 2 * u3 3 ^ 2 / (u3 1 * u3 6) : R3ˣ) : R3)
  let b : R3 := ((u3 6 ^ 2 / u3 3 : R3ˣ) : R3)
  let c : R3 := double3 ((u3 2 * u3 3 ^ 2 / (u3 1 * u3 6) : R3ˣ) : R3)
  let d : R3 := double3 ((u3 6 ^ 2 / u3 3 : R3ˣ) : R3)
  let v : R3 := (((u3 2)⁻¹ : R3ˣ) : R3)
  have hp : pendSeries3 =
      triple3 (a * c * v) + X * triple3 (b * c * v) +
        X ^ 2 * triple3 (a * d * v) + triple3 (X * (b * d * v)) := by
    have h1 : pendSeries3 =
        ((u3 2 ^ 2 / u3 1 : R3ˣ) : R3) * ((u3 4 ^ 2 / u3 2 : R3ˣ) : R3) *
          (((u3 6)⁻¹ : R3ˣ) : R3) := by
      rw [pendSeries3_eq, ← Units.val_mul, ← Units.val_mul]
      simp [div_eq_mul_inv]
    rw [h1, psi3_split, ← hL, hψ2, ← hinv]
    simp only [a, b, c, d, v, map_mul, triple3_X]
    ring
  rw [hp, map_add, map_add, map_add, slice3_triple 1 _ (by decide), slice3_X 1 _ (by decide),
    slice3_shift 1 2 _ (by decide) (by decide), slice3_triple 1 _ (by decide)]
  simp only [one_ne_zero, ↓reduceIte, show (1 : ℕ) ≠ 2 by decide, zero_add, add_zero]
  simp only [b, c, v, hA2]
  rw [← Units.val_mul, ← Units.val_mul]
  apply congrArg Units.val
  rw [← u3_cube 6 (by decide), ← u3_cube 2 (by decide)]
  simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]

private theorem slice3_zero_one_pend :
    slice3 0 (slice3 1 pendSeries3) = ((u3 6 ^ 5 / (u3 1 * u3 2 * u3 12 ^ 2) : R3ˣ) : R3) := by
  let k : R3ˣ := u3 6 / (u3 1 * u3 4)
  have ht : double3 ((u3 1 * u3 2 : R3ˣ) : R3) = ((u3 2 * u3 4 : R3ˣ) : R3) := by
    apply double3_val
    simp only [double3, map_mul, ← u3_expand 2 1 (by decide) (by decide),
      ← u3_expand 2 2 (by decide) (by decide)]
  have hk : triple3 (k : R3) = ((u3 18 / (u3 3 * u3 12) : R3ˣ) : R3) := by
    apply triple3_val
    simp only [k, triple3, map_mul, map_div, ← u3_expand 3 6 (by decide) (by decide),
      ← u3_expand 3 1 (by decide) (by decide), ← u3_expand 3 4 (by decide) (by decide)]
  have hd : double3 ((u3 1 * u3 2 : R3ˣ) : R3) =
      triple3 (double3 ((u3 2 * u3 3 ^ 4 / (u3 1 * u3 6 ^ 2) : R3ˣ) : R3)) -
        X ^ 2 * triple3 (double3 ((u3 3 * u3 6 : R3ˣ) : R3)) +
        X ^ 4 * triple3 (double3 ((u3 1 * u3 6 ^ 4 / (u3 2 * u3 3 ^ 2) : R3ˣ) : R3)) := by
    simpa only [map_add, map_sub, map_mul, map_pow, double3_X, double3_triple3, ← pow_mul,
      show 2 * 2 = 4 by decide] using congrArg double3 product3_split
  let a : R3 := double3 ((u3 2 * u3 3 ^ 4 / (u3 1 * u3 6 ^ 2) : R3ˣ) : R3) * (k : R3)
  let b : R3 := double3 ((u3 3 * u3 6 : R3ˣ) : R3) * (k : R3)
  let c : R3 := double3 ((u3 1 * u3 6 ^ 4 / (u3 2 * u3 3 ^ 2) : R3ˣ) : R3) * (k : R3)
  have hseries : slice3 1 pendSeries3 = triple3 a - X ^ 2 * triple3 b + X * triple3 (X * c) := by
    have hp : slice3 1 pendSeries3 = double3 ((u3 1 * u3 2 : R3ˣ) : R3) * triple3 (k : R3) := by
      rw [slice3_one_pend, ht, hk, ← Units.val_mul]
      apply congrArg Units.val
      simp [div_eq_mul_inv, mul_assoc]
    rw [hp, hd]
    simp only [a, b, c, map_mul, triple3_X]
    ring
  rw [hseries, map_add, map_sub, slice3_triple 0 _ (by decide),
    slice3_shift 0 2 _ (by decide) (by decide), slice3_X 0 _ (by decide)]
  simp only [↓reduceIte, show (0 : ℕ) ≠ 2 by decide, zero_ne_one, sub_zero, add_zero]
  have hA : double3 ((u3 2 * u3 3 ^ 4 / (u3 1 * u3 6 ^ 2) : R3ˣ) : R3) =
      ((u3 4 * u3 6 ^ 4 / (u3 2 * u3 12 ^ 2) : R3ˣ) : R3) := by
    apply double3_val
    simp only [double3, map_mul, map_pow, map_div, ← u3_expand 2 2 (by decide) (by decide),
      ← u3_expand 2 3 (by decide) (by decide), ← u3_expand 2 1 (by decide) (by decide),
      ← u3_expand 2 6 (by decide) (by decide)]
  change double3 ((u3 2 * u3 3 ^ 4 / (u3 1 * u3 6 ^ 2) : R3ˣ) : R3) * (k : R3) = _
  rw [hA, ← Units.val_mul]
  apply congrArg Units.val
  simp [k, div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]

private theorem slice3_one_inv_product :
    slice3 1 (((u3 1 * u3 2)⁻¹ : R3ˣ) : R3) =
      ((u3 3 ^ 6 / (u3 1 ^ 5 * u3 2 ^ 3) : R3ˣ) : R3) +
        X * ((u3 6 ^ 9 / (u3 1 ^ 2 * u3 2 ^ 6 * u3 3 ^ 3) : R3ˣ) : R3) := by
  let pA : R3ˣ := u3 2 * u3 3 ^ 4 / (u3 1 * u3 6 ^ 2)
  let pB : R3ˣ := u3 3 * u3 6
  let pC : R3ˣ := u3 1 * u3 6 ^ 4 / (u3 2 * u3 3 ^ 2)
  have hAC : (pA : R3) * (pC : R3) = (pB : R3) ^ 2 := by
    rw [← Units.val_mul, ← Units.val_pow_eq_pow_val]
    apply congrArg Units.val
    simp [pA, pB, pC, div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]
  have hACt : triple3 (pA : R3) * triple3 (pC : R3) = triple3 (pB : R3) ^ 2 := by
    rw [← map_mul, hAC, map_pow]
  have hsq : ((u3 1 * u3 2 : R3ˣ) : R3) ^ 2 =
      triple3 (pA : R3) ^ 2 + X * (triple3 (pA : R3) * triple3 (pB : R3)) +
        X ^ 3 * (triple3 (pB : R3) * triple3 (pC : R3)) +
        X ^ 4 * triple3 (pC : R3) ^ 2 := by
    rw [product3_split]
    calc
      _ = triple3 (pA : R3) ^ 2 - 2 * X * (triple3 (pA : R3) * triple3 (pB : R3)) +
          X ^ 2 * (triple3 (pB : R3) ^ 2 + 2 * (triple3 (pA : R3) * triple3 (pC : R3))) -
          2 * X ^ 3 * (triple3 (pB : R3) * triple3 (pC : R3)) +
          X ^ 4 * triple3 (pC : R3) ^ 2 := by ring
      _ = _ := by rw [two_eq_neg_one_R3, hACt]; ring
  let v : R3 := (((u3 1 * u3 2)⁻¹ : R3ˣ) : R3)
  have hpow : v = triple3 v * ((u3 1 * u3 2 : R3ˣ) : R3) ^ 2 := by
    have hu : ((u3 1 * u3 2)⁻¹ : R3ˣ) = (u3 1 * u3 2)⁻¹ ^ 3 * (u3 1 * u3 2) ^ 2 := by
      rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one]
    simpa only [v, triple3_cube, Units.val_mul, Units.val_pow_eq_pow_val] using
      congrArg Units.val hu
  have hseries : v = triple3 (v * (pA : R3) ^ 2) +
      X * triple3 (v * (pA : R3) * (pB : R3)) +
      triple3 (X * (v * (pB : R3) * (pC : R3))) +
      X * triple3 (X * (v * (pC : R3) ^ 2)) := by
    conv_lhs => rw [hpow, hsq]
    simp only [map_mul, map_pow, triple3_X]
    ring
  change slice3 1 v = _
  rw [hseries, map_add, map_add, map_add, slice3_triple 1 _ (by decide), slice3_X 1 _ (by decide),
    slice3_triple 1 _ (by decide), slice3_X 1 _ (by decide)]
  simp only [one_ne_zero, ↓reduceIte, zero_add, add_zero]
  have h1 : v * (pA : R3) * (pB : R3) = ((u3 3 ^ 6 / (u3 1 ^ 5 * u3 2 ^ 3) : R3ˣ) : R3) := by
    simp only [v, ← Units.val_mul]
    apply congrArg Units.val
    dsimp only [pA, pB]
    rw [inv_mul_eq_div, div_mul_eq_mul_div, div_mul_eq_mul_div (u3 2 * u3 3 ^ 4), div_div]
    apply u3_div_eq_div
    rw [← u3_cube 2 (by decide), ← u3_cube 1 (by decide)]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  have h2 : v * (pC : R3) ^ 2 =
      ((u3 6 ^ 9 / (u3 1 ^ 2 * u3 2 ^ 6 * u3 3 ^ 3) : R3ˣ) : R3) := by
    simp only [v, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    apply congrArg Units.val
    dsimp only [pC]
    rw [div_pow, inv_mul_eq_div, div_div]
    apply u3_div_eq_div
    rw [← u3_cube 2 (by decide), ← u3_cube 1 (by decide)]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  rw [h1, h2]

private theorem slice3_one_zero_one_pend :
    slice3 1 (slice3 0 (slice3 1 pendSeries3)) = slice3 1 pendSeries3 := by
  let k : R3ˣ := u3 2 ^ 5 / u3 4 ^ 2
  have hk : triple3 (k : R3) = ((u3 6 ^ 5 / u3 12 ^ 2 : R3ˣ) : R3) := by
    apply triple3_val
    simp only [k, triple3, map_pow, map_div, ← u3_expand 3 2 (by decide) (by decide),
      ← u3_expand 3 4 (by decide) (by decide)]
  have hp : slice3 0 (slice3 1 pendSeries3) =
      triple3 (k : R3) * (((u3 1 * u3 2)⁻¹ : R3ˣ) : R3) := by
    rw [slice3_zero_one_pend, hk, ← Units.val_mul]
    apply congrArg Units.val
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  rw [hp, slice3_mul_triple 1 (k : R3) _ (by decide), slice3_one_inv_product, slice3_one_pend]
  have hpsi : ((u3 2 ^ 2 / u3 1 : R3ˣ) : R3) =
      ((u3 6 * u3 9 ^ 2 / (u3 3 * u3 18) : R3ˣ) : R3) +
        X * ((u3 18 ^ 2 / u3 9 : R3ˣ) : R3) := by
    have ha : triple3 ((u3 2 * u3 3 ^ 2 / (u3 1 * u3 6) : R3ˣ) : R3) =
        ((u3 6 * u3 9 ^ 2 / (u3 3 * u3 18) : R3ˣ) : R3) := by
      apply triple3_val
      simp only [triple3, map_mul, map_pow, map_div, ← u3_expand 3 2 (by decide) (by decide),
        ← u3_expand 3 3 (by decide) (by decide), ← u3_expand 3 1 (by decide) (by decide),
        ← u3_expand 3 6 (by decide) (by decide)]
    have hb : triple3 ((u3 6 ^ 2 / u3 3 : R3ˣ) : R3) = ((u3 18 ^ 2 / u3 9 : R3ˣ) : R3) := by
      apply triple3_val
      simp only [triple3, map_pow, map_div, ← u3_expand 3 6 (by decide) (by decide),
        ← u3_expand 3 3 (by decide) (by decide)]
    simpa only [ha, hb] using psi3_split
  let c : R3ˣ := u3 4 * u3 18 / (u3 2 * u3 3 * u3 12) * u3 1
  have h1 : k * (u3 3 ^ 6 / (u3 1 ^ 5 * u3 2 ^ 3)) =
      c * (u3 6 * u3 9 ^ 2 / (u3 3 * u3 18)) := by
    dsimp only [k, c]
    rw [div_mul_div_comm, div_mul_eq_mul_div (u3 4 * u3 18), div_mul_div_comm]
    apply u3_div_eq_div
    rw [← u3_cube 6 (by decide), ← u3_cube 3 (by decide), ← u3_cube 4 (by decide),
      ← u3_cube 2 (by decide), ← u3_cube 1 (by decide)]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  have h2 : k * (u3 6 ^ 9 / (u3 1 ^ 2 * u3 2 ^ 6 * u3 3 ^ 3)) =
      c * (u3 18 ^ 2 / u3 9) := by
    dsimp only [k, c]
    rw [div_mul_div_comm, div_mul_eq_mul_div (u3 4 * u3 18), div_mul_div_comm]
    apply u3_div_eq_div
    rw [← u3_cube 6 (by decide), ← u3_cube 3 (by decide), ← u3_cube 4 (by decide),
      ← u3_cube 2 (by decide), ← u3_cube 1 (by decide)]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  have h3 : c * (u3 2 ^ 2 / u3 1) = u3 2 * u3 4 * u3 18 / (u3 3 * u3 12) := by
    dsimp only [c]
    simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]
  calc
    (k : R3) * (((u3 3 ^ 6 / (u3 1 ^ 5 * u3 2 ^ 3) : R3ˣ) : R3) +
        X * ((u3 6 ^ 9 / (u3 1 ^ 2 * u3 2 ^ 6 * u3 3 ^ 3) : R3ˣ) : R3))
      = ((k * (u3 3 ^ 6 / (u3 1 ^ 5 * u3 2 ^ 3)) : R3ˣ) : R3) +
          X * ((k * (u3 6 ^ 9 / (u3 1 ^ 2 * u3 2 ^ 6 * u3 3 ^ 3)) : R3ˣ) : R3) := by
        simp only [Units.val_mul]; ring
    _ = (c : R3) * (((u3 6 * u3 9 ^ 2 / (u3 3 * u3 18) : R3ˣ) : R3) +
          X * ((u3 18 ^ 2 / u3 9 : R3ˣ) : R3)) := by
        rw [h1, h2]; simp only [Units.val_mul]; ring
    _ = (c : R3) * ((u3 2 ^ 2 / u3 1 : R3ˣ) : R3) := by rw [← hpsi]
    _ = ((u3 2 * u3 4 * u3 18 / (u3 3 * u3 12) : R3ˣ) : R3) := by rw [← Units.val_mul, h3]

end PondPendCongruencesComplete

@[expose] public section

open PondPendCongruencesComplete

/-- **Internal congruence modulo 3 for POND partitions.** Let $\mathrm{pond}(m)$ be the number
of POND partitions of $m$. For every natural number $n$,
$\mathrm{pond}(27n + 17) \equiv \mathrm{pond}(3n + 2) \pmod{3}$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Theorem 3 (`jis-2024-24.4.7-thm-3`). -/
public theorem pondCount_internal_congruence (n : ℕ) :
    pondCount (27 * n + 17) ≡ pondCount (3 * n + 2) [MOD 3] := by
  have h := congrArg (coeff n) slice3_one_two_two_pond
  rw [coeff_slice3, coeff_slice3, coeff_slice3, coeff_slice3] at h
  have hn : 3 * (3 * (3 * n + 1) + 2) + 2 = 27 * n + 17 := by omega
  apply (ZMod.natCast_eq_natCast_iff _ _ 3).mp
  simpa only [hn, pondSeries3, coeff_map, coeff_mk, Int.coe_castRingHom, Int.cast_natCast] using h

/-- **Internal congruence modulo 3 for PEND partitions.** Let $\mathrm{pend}(m)$ be the number
of PEND partitions of $m$. For every natural number $n$,
$\mathrm{pend}(27n + 10) \equiv \mathrm{pend}(3n + 1) \pmod{3}$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Theorem 4 (`jis-2024-24.4.7-thm-4`). -/
public theorem pendCount_internal_congruence (n : ℕ) :
    pendCount (27 * n + 10) ≡ pendCount (3 * n + 1) [MOD 3] := by
  have h := congrArg (coeff n) slice3_one_zero_one_pend
  rw [coeff_slice3, coeff_slice3, coeff_slice3, coeff_slice3] at h
  have hn : 3 * (3 * (3 * n + 1) + 0) + 1 = 27 * n + 10 := by omega
  apply (ZMod.natCast_eq_natCast_iff _ _ 3).mp
  simpa only [hn, pendSeries3, coeff_map, coeff_mk, Int.coe_castRingHom, Int.cast_natCast] using h

/-- **Infinite family of congruences modulo 3 for PEND partitions.** Let $\mathrm{pend}(m)$ be
the number of PEND partitions of $m$. For all natural numbers $\alpha \ge 1$ and $n$,
$\mathrm{pend}\left(3^{2\alpha+1} n + (17 \cdot 3^{2\alpha} - 1)/8\right) \equiv 0 \pmod{3}$.

The division by $8$ is exact, since $3^{2\alpha} \equiv 1 \pmod{8}$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Theorem 6 (`jis-2024-24.4.7-thm-6`). -/
public theorem pendCount_infinite_family (α n : ℕ) (hα : 1 ≤ α) :
    pendCount (3 ^ (2 * α + 1) * n + (17 * 3 ^ (2 * α) - 1) / 8) ≡ 0 [MOD 3] := by
  have hden (a : ℕ) :
      8 * ((17 * 3 ^ (2 * a) - 1) / 8) = 17 * 3 ^ (2 * a) - 1 := by
    have hmod : 3 ^ (2 * a) % 8 = 1 := by
      have h := (show Nat.ModEq 8 9 1 by decide).pow a
      simpa only [Nat.ModEq, one_pow, pow_mul, show 3 ^ 2 = 9 by decide,
        show 1 % 8 = 1 by decide] using h
    have hpos : 1 ≤ 3 ^ (2 * a) := Nat.one_le_pow _ _ (by decide)
    omega
  induction α, hα using Nat.le_induction with
  | base => simpa using pendCount_twentySeven_mul_add_nineteen n
  | succ a ha ih =>
    let j := 3 ^ (2 * a + 1) * n + (17 * 3 ^ (2 * a) - 1) / 8
    have hpos : 1 ≤ 3 ^ (2 * a) := Nat.one_le_pow _ _ (by decide)
    have hj : j % 3 = 1 := by
      have hp : 3 ^ (2 * a) % 3 = 0 := by
        obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        rw [hb, show 2 * (b + 1) = 2 * b + 1 + 1 by omega, pow_succ]
        omega
      have hpow : 3 ^ (2 * a + 1) = 3 * 3 ^ (2 * a) := by rw [pow_succ]; omega
      have hd := hden a
      dsimp [j]
      rw [hpow, mul_assoc]
      omega
    have hrec : 3 ^ (2 * (a + 1) + 1) * n +
        (17 * 3 ^ (2 * (a + 1)) - 1) / 8 = 27 * (j / 3) + 10 := by
      have hp : 3 ^ (2 * (a + 1)) = 9 * 3 ^ (2 * a) := by
        rw [show 2 * (a + 1) = 2 * a + 2 by omega, pow_add]
        ring
      have hq : 3 ^ (2 * (a + 1) + 1) = 9 * 3 ^ (2 * a + 1) := by
        rw [show 2 * (a + 1) + 1 = (2 * a + 1) + 2 by omega, pow_add]
        ring
      have hd := hden a
      have he := hden (a + 1)
      rw [hp, show 17 * (9 * 3 ^ (2 * a)) = 153 * 3 ^ (2 * a) by ring] at he
      rw [hq, mul_assoc]
      dsimp [j] at hj ⊢
      omega
    rw [hrec]
    have h := pendCount_internal_congruence (j / 3)
    have he : 3 * (j / 3) + 1 = j := by omega
    rw [he] at h
    exact h.trans ih

/-- **3-dissection of $f_2 / (f_1 f_4)$.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ denote the
Euler products in $\mathbb{Z}[[q]]$. Then
$f_2 f_3^4 f_9^3 f_{12}^4 f_{18}^3 f_{36}^3 = f_1 f_3^2 f_4 f_{12}^2 f_{18}^{12} +
q f_1 f_3 f_4 f_6^2 f_9^3 f_{12} f_{18}^6 f_{36}^3 + q^2 f_1 f_4 f_6^4 f_9^6 f_{36}^6$.

Since each $f_k$ with $k \ge 1$ has constant term $1$, dividing both sides by
$f_1 f_3^4 f_4 f_9^3 f_{12}^4 f_{18}^3 f_{36}^3$ shows that this is equivalent to
$f_2 / (f_1 f_4) = f_{18}^9 / (f_3^2 f_9^3 f_{12}^2 f_{36}^3) +
q f_6^2 f_{18}^3 / (f_3^3 f_{12}^3) + q^2 f_6^4 f_9^3 f_{36}^3 / (f_3^4 f_{12}^4 f_{18}^3)$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 7 (`jis-2024-24.4.7-lem-7`). -/
public theorem f2_div_f1_f4_dissection :
    𝔣 2 * 𝔣 3 ^ 4 * 𝔣 9 ^ 3 * 𝔣 12 ^ 4 * 𝔣 18 ^ 3 * 𝔣 36 ^ 3 =
      𝔣 1 * 𝔣 3 ^ 2 * 𝔣 4 * 𝔣 12 ^ 2 * 𝔣 18 ^ 12
      + X * 𝔣 1 * 𝔣 3 * 𝔣 4 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 12 * 𝔣 18 ^ 6 * 𝔣 36 ^ 3
      + X ^ 2 * 𝔣 1 * 𝔣 4 * 𝔣 6 ^ 4 * 𝔣 9 ^ 6 * 𝔣 36 ^ 6 := by
  let f (k : ℕ) : MvPolynomial (Option ℕ) ℤ := MvPolynomial.X (some (k - 1))
  let x : MvPolynomial (Option ℕ) ℤ := MvPolynomial.X none
  have h := eulerPolynomial_zero
    (f 2 * f 3 ^ 4 * f 9 ^ 3 * f 12 ^ 4 * f 18 ^ 3 * f 36 ^ 3 -
      (f 1 * f 3 ^ 2 * f 4 * f 12 ^ 2 * f 18 ^ 12
      + x * f 1 * f 3 * f 4 * f 6 ^ 2 * f 9 ^ 3 * f 12 * f 18 ^ 6 * f 36 ^ 3
      + x ^ 2 * f 1 * f 4 * f 6 ^ 4 * f 9 ^ 6 * f 36 ^ 6))
    (fun q _ hq => by
      simpa [f, x, analyticVar, sub_eq_zero] using analytic_f2_div_f1_f4 q hq)
  simpa [f, x, eulerVar, sub_eq_zero] using h

/-- **3-dissection of $1 / (f_1 f_2)$.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ denote the
Euler products in $\mathbb{Z}[[q]]$. Then
$f_3^6 f_6^6 f_9^3 f_{18}^3 = f_1 f_2 f_6^4 f_9^{12} + q f_1 f_2 f_3 f_6^3 f_9^9 f_{18}^3 +
3 q^2 f_1 f_2 f_3^2 f_6^2 f_9^6 f_{18}^6 - 2 q^3 f_1 f_2 f_3^3 f_6 f_9^3 f_{18}^9 +
4 q^4 f_1 f_2 f_3^4 f_{18}^{12}$.

Since each $f_k$ with $k \ge 1$ has constant term $1$, dividing both sides by
$f_1 f_2 f_3^6 f_6^6 f_9^3 f_{18}^3$ shows that this is equivalent to
$1 / (f_1 f_2) = f_9^9 / (f_3^6 f_6^2 f_{18}^3) + q f_9^6 / (f_3^5 f_6^3) +
3 q^2 f_9^3 f_{18}^3 / (f_3^4 f_6^4) - 2 q^3 f_{18}^6 / (f_3^3 f_6^5) +
4 q^4 f_{18}^9 / (f_3^2 f_6^6 f_9^3)$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 9 (`jis-2024-24.4.7-lem-9`). -/
public theorem one_div_f1_f2_dissection :
    𝔣 3 ^ 6 * 𝔣 6 ^ 6 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3 =
      𝔣 1 * 𝔣 2 * 𝔣 6 ^ 4 * 𝔣 9 ^ 12
      + X * 𝔣 1 * 𝔣 2 * 𝔣 3 * 𝔣 6 ^ 3 * 𝔣 9 ^ 9 * 𝔣 18 ^ 3
      + 3 * X ^ 2 * 𝔣 1 * 𝔣 2 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 * 𝔣 9 ^ 6 * 𝔣 18 ^ 6
      - 2 * X ^ 3 * 𝔣 1 * 𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 * 𝔣 9 ^ 3 * 𝔣 18 ^ 9
      + 4 * X ^ 4 * 𝔣 1 * 𝔣 2 * 𝔣 3 ^ 4 * 𝔣 18 ^ 12 := by
  let f (k : ℕ) : MvPolynomial (Option ℕ) ℤ := MvPolynomial.X (some (k - 1))
  let x : MvPolynomial (Option ℕ) ℤ := MvPolynomial.X none
  have h := eulerPolynomial_zero
    (f 3 ^ 6 * f 6 ^ 6 * f 9 ^ 3 * f 18 ^ 3 -
      (f 1 * f 2 * f 6 ^ 4 * f 9 ^ 12
      + x * f 1 * f 2 * f 3 * f 6 ^ 3 * f 9 ^ 9 * f 18 ^ 3
      + 3 * x ^ 2 * f 1 * f 2 * f 3 ^ 2 * f 6 ^ 2 * f 9 ^ 6 * f 18 ^ 6
      - 2 * x ^ 3 * f 1 * f 2 * f 3 ^ 3 * f 6 * f 9 ^ 3 * f 18 ^ 9
      + 4 * x ^ 4 * f 1 * f 2 * f 3 ^ 4 * f 18 ^ 12))
    (fun q _ hq => by
      simpa [f, x, analyticVar, sub_eq_zero] using analytic_one_div_f1_f2 q hq)
  simpa [f, x, eulerVar, sub_eq_zero] using h

/-- **3-dissection of $f_2 / f_1^2$.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ denote the
Euler products in $\mathbb{Z}[[q]]$. Then
$f_2 f_3^8 f_{18}^3 = f_1^2 f_6^4 f_9^6 + 2 q f_1^2 f_3 f_6^3 f_9^3 f_{18}^3 +
4 q^2 f_1^2 f_3^2 f_6^2 f_{18}^6$.

Since each $f_k$ with $k \ge 1$ has constant term $1$, dividing both sides by
$f_1^2 f_3^8 f_{18}^3$ shows that this is equivalent to
$f_2 / f_1^2 = f_6^4 f_9^6 / (f_3^8 f_{18}^3) + 2 q f_6^3 f_9^3 / f_3^7 +
4 q^2 f_6^2 f_{18}^3 / f_3^6$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 11 (`jis-2024-24.4.7-lem-11`). -/
public theorem f2_div_f1_sq_dissection :
    𝔣 2 * 𝔣 3 ^ 8 * 𝔣 18 ^ 3 =
      𝔣 1 ^ 2 * 𝔣 6 ^ 4 * 𝔣 9 ^ 6
      + 2 * X * 𝔣 1 ^ 2 * 𝔣 3 * 𝔣 6 ^ 3 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3
      + 4 * X ^ 2 * 𝔣 1 ^ 2 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 * 𝔣 18 ^ 6 := by
  let f (k : ℕ) : MvPolynomial (Option ℕ) ℤ := MvPolynomial.X (some (k - 1))
  let x : MvPolynomial (Option ℕ) ℤ := MvPolynomial.X none
  have h := eulerPolynomial_zero
    (f 2 * f 3 ^ 8 * f 18 ^ 3 -
      (f 1 ^ 2 * f 6 ^ 4 * f 9 ^ 6
      + 2 * x * f 1 ^ 2 * f 3 * f 6 ^ 3 * f 9 ^ 3 * f 18 ^ 3
      + 4 * x ^ 2 * f 1 ^ 2 * f 3 ^ 2 * f 6 ^ 2 * f 18 ^ 6))
    (fun q hq0 hq => by
      simpa [f, x, analyticVar, sub_eq_zero] using analytic_f2_div_f1_sq q hq0 hq)
  simpa [f, x, eulerVar, sub_eq_zero] using h

/-- **3-dissection of $f_4 / f_1$.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ denote the
Euler products in $\mathbb{Z}[[q]]$. Then
$f_3^4 f_4 f_{18}^2 f_{36}^2 = f_1 f_3 f_{12} f_{18}^6 + q f_1 f_6^2 f_9^3 f_{36}^3 +
2 q^2 f_1 f_3 f_6 f_{18}^3 f_{36}^3$.

Since each $f_k$ with $k \ge 1$ has constant term $1$, dividing both sides by
$f_1 f_3^4 f_{18}^2 f_{36}^2$ shows that this is equivalent to
$f_4 / f_1 = f_{12} f_{18}^4 / (f_3^3 f_{36}^2) + q f_6^2 f_9^3 f_{36} / (f_3^4 f_{18}^2) +
2 q^2 f_6 f_{18} f_{36} / f_3^3$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 13 (`jis-2024-24.4.7-lem-13`). -/
public theorem f4_div_f1_dissection :
    𝔣 3 ^ 4 * 𝔣 4 * 𝔣 18 ^ 2 * 𝔣 36 ^ 2 =
      𝔣 1 * 𝔣 3 * 𝔣 12 * 𝔣 18 ^ 6
      + X * 𝔣 1 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 36 ^ 3
      + 2 * X ^ 2 * 𝔣 1 * 𝔣 3 * 𝔣 6 * 𝔣 18 ^ 3 * 𝔣 36 ^ 3 := by
  let f (k : ℕ) : MvPolynomial (Option ℕ) ℤ := MvPolynomial.X (some (k - 1))
  let x : MvPolynomial (Option ℕ) ℤ := MvPolynomial.X none
  have h := eulerPolynomial_zero
    (f 3 ^ 4 * f 4 * f 18 ^ 2 * f 36 ^ 2 -
      (f 1 * f 3 * f 12 * f 18 ^ 6
      + x * f 1 * f 6 ^ 2 * f 9 ^ 3 * f 36 ^ 3
      + 2 * x ^ 2 * f 1 * f 3 * f 6 * f 18 ^ 3 * f 36 ^ 3))
    (fun q _ hq => by
      simpa [f, x, analyticVar, sub_eq_zero] using analytic_f4_div_f1 q hq)
  simpa [f, x, eulerVar, sub_eq_zero] using h

/-- **2-dissection of $f_3^3 / f_1$.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ denote the
Euler products in $\mathbb{Z}[[q]]$. Then
$f_2^2 f_3^3 f_4 f_{12} - q f_1 f_2^2 f_{12}^4 = f_1 f_4^4 f_6^2$.

Since each $f_k$ with $k \ge 1$ has constant term $1$, dividing both sides by
$f_1 f_2^2 f_4 f_{12}$ shows that this is equivalent to
$f_3^3 / f_1 - q f_{12}^3 / f_4 = f_4^3 f_6^2 / (f_2^2 f_{12})$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 15 (`jis-2024-24.4.7-lem-15`). -/
public theorem f3_cube_div_f1_sub :
    𝔣 2 ^ 2 * 𝔣 3 ^ 3 * 𝔣 4 * 𝔣 12
      - X * 𝔣 1 * 𝔣 2 ^ 2 * 𝔣 12 ^ 4 =
      𝔣 1 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2 := by
  obtain ⟨hr1, hr2⟩ := formal_euler_relations
  have hsn := formal_six_nine_relation
  have hsq : (𝔣 2 ^ 2 * 𝔣 3 ^ 3 * 𝔣 4 * 𝔣 12 - X * 𝔣 1 * 𝔣 2 ^ 2 * 𝔣 12 ^ 4 -
      𝔣 1 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2) *
      (𝔣 2 ^ 2 * 𝔣 3 ^ 3 * 𝔣 4 * 𝔣 12 - X * 𝔣 1 * 𝔣 2 ^ 2 * 𝔣 12 ^ 4 +
      𝔣 1 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2) = 0 := by
    have h2 : (2 * 𝔣 12) *
        ((𝔣 2 ^ 2 * 𝔣 3 ^ 3 * 𝔣 4 * 𝔣 12 - X * 𝔣 1 * 𝔣 2 ^ 2 * 𝔣 12 ^ 4) ^ 2 -
          (𝔣 1 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2) ^ 2) = 0 := by
      linear_combination (𝔣 2 * 𝔣 4 ^ 2) * hr1 +
        (𝔣 2 ^ 2 * 𝔣 3 ^ 2 * 𝔣 4 * 𝔣 12 ^ 3) * hr2 +
        (2 * 𝔣 1 ^ 2) * hsn
    have hnz : (2 : ℤ⟦X⟧) * 𝔣 12 ≠ 0 := by
      apply mul_ne_zero
      · intro h0
        have hc := congrArg constantCoeff h0
        simp only [map_ofNat, map_zero] at hc
        norm_num at hc
      · exact (isUnit_qEulerProduct (by decide)).ne_zero
    have hdiff := (mul_eq_zero.mp h2).resolve_left hnz
    linear_combination hdiff
  rcases mul_eq_zero.mp hsq with hminus | hplus
  · exact sub_eq_zero.mp hminus
  · exfalso
    have hc := congrArg constantCoeff hplus
    simp only [map_add, map_sub, map_mul, map_pow, map_zero, constantCoeff_X, zero_mul, sub_zero,
      constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 2),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 3),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 4),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 6),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 12)] at hc
    norm_num at hc

/-- **Generating function for POND partitions.** Let $\mathrm{pond}(n)$ be the number of POND
partitions of $n$, and let $f_k = \prod_{m \ge 1} (1 - q^{km})$. Then, as integer power series
in $q$, $f_2^2 f_3 f_{12} \sum_{n \ge 0} \mathrm{pond}(n) q^n = f_4 f_6^2$. This is the identity
$\sum_{n \ge 0} \mathrm{pond}(n) q^n = f_4 f_6^2 / (f_2^2 f_3 f_{12})$ with the denominator
cleared.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Theorem 17
(`jis-2024-24.4.7-thm-17`). -/
public theorem pondCount_generatingFunction :
    𝔣 2 ^ 2 * 𝔣 3 * 𝔣 12 * (PowerSeries.mk fun n => (pondCount n : ℤ)) =
      𝔣 4 * 𝔣 6 ^ 2 :=
  pond_genFun_identity

end

end MetaMathlibExt
