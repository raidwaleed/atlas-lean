/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceCharacteristicRoots
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.Recurrences.SubsequenceSecondOrderRecurrence
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceDivisibility
public import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceInitialZero
public import MathlibExt.NumberTheory.Recurrences.RegularRecurrencePeriods
public import MathlibExt.NumberTheory.Recurrences.UniformDistributionMod
public import MathlibExt.NumberTheory.VelezUniformDistributionUniformlyDistributedModTwoPowIff

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniform distribution in second-order linear recurrences (Vélez, Bumby, Somer–Křížek)

This file formalizes the uniform distribution criteria and subsequence distribution theorems for
second-order linear recurrences `w (n + 2) = a * w (n + 1) + b * w n` modulo prime powers `p ^ e`
with `p ∤ b`, following Somer and Křížek (INTEGERS 25, 2025, Article A1).
-/

namespace MetaMathlibExt

@[expose] public section

/-- A constant sequence has restricted period `1` modulo every `m` (witnessed by the multiplier
`1`).

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Section 1. -/
public theorem recurrenceRestrictedPeriodMod_const (c : ℤ) (m : ℕ) :
    recurrenceRestrictedPeriodMod (fun _ => c) m = 1 := by
  have hmem : 1 ∈ {f | 0 < f ∧ ∃ M : ℤ, IsCoprime M m ∧
      ∀ n : ℕ, (fun _ : ℕ => c) (n + f) ≡ M * (fun _ : ℕ => c) n [ZMOD m]} :=
    ⟨one_pos, 1, isCoprime_one_left, fun _ => by simp [Int.ModEq.refl]⟩
  apply le_antisymm (Nat.sInf_le hmem)
  refine Nat.one_le_iff_ne_zero.mpr fun h => ?_
  rcases Nat.sInf_eq_zero.mp h with h0 | h0
  · exact lt_irrefl 0 h0.1
  · exact (Set.eq_empty_iff_forall_notMem.mp h0) 1 hmem

section Helpers

open Matrix

/-- Companion matrix `!![0, 1; b, a]` for `w (n + 2) = a * w (n + 1) + b * w n` over any ring. -/
private def compMat {R : Type*} [CommRing R] (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; b, a]

/-- Casting `compMat` across a ring homomorphism. -/
private lemma compMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) :
    (compMat a b).map f = compMat (f a) (f b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [compMat]

/-- Casting powers of `compMat` across a ring homomorphism. -/
private lemma compMat_pow_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : R) (k : ℕ) :
    ((compMat a b) ^ k).map f = (compMat (f a) (f b)) ^ k := by
  have h := RingHom.map_pow (f.mapMatrix) (compMat a b) k
  simpa [RingHom.mapMatrix_apply, compMat_map] using h

private lemma zmod3_sq_eq_one_of_ne_zero (x : ZMod 3) (h : x ≠ 0) : x ^ 2 = 1 := by
  revert x h; decide

private lemma zmod2_eq_one_of_ne_zero (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  revert x h; decide

private lemma zmod2_eq_add_one_of_ne (u v : ZMod 2) (h : v ≠ u) : v = u + 1 := by
  revert u v h; decide

/-- Cayley–Hamilton for `compMat`: `A ^ 2 = a • A + b • 1`. -/
private lemma compMat_sq {R : Type*} [CommRing R] (a b : R) :
    (compMat a b) ^ 2 = a • compMat a b + b • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [compMat, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma compMat_sq_zmod2_01 : (compMat (0 : ZMod 2) 1) ^ 2 = 1 := by
  rw [compMat_sq]; ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma compMat_cube_zmod2_11 : (compMat (1 : ZMod 2) 1) ^ 3 = 1 := by
  rw [pow_succ, compMat_sq]; ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Shifting a recurrence vector by `compMat`. -/
private lemma compMat_mulVec {R : Type*} [CommRing R] {a b : R} {u : ℕ → R}
    (hu : ∀ n, u (n + 2) = a * u (n + 1) + b * u n) (n : ℕ) :
    compMat a b *ᵥ ![u n, u (n + 1)] = ![u (n + 1), u (n + 2)] := by
  ext i
  fin_cases i
  · simp [compMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [compMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu n]; ring

/-- Shifting a recurrence vector by `compMat ^ k`. -/
private lemma compMat_pow_mulVec {R : Type*} [CommRing R] {a b : R} {u : ℕ → R}
    (hu : ∀ n, u (n + 2) = a * u (n + 1) + b * u n) (k n : ℕ) :
    (compMat a b) ^ k *ᵥ ![u n, u (n + 1)] = ![u (n + k), u (n + k + 1)] := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih n, compMat_mulVec hu (n + k)]
    rw [show n + (k + 1) = n + k + 1 by omega]

/-- Left-multiplying the initial-pair matrix `!![u 0, u 1; u 1, u 2]` by `compMat ^ k`. -/
private lemma compMat_pow_mul_init {R : Type*} [CommRing R] {a b : R} {u : ℕ → R}
    (hu : ∀ n, u (n + 2) = a * u (n + 1) + b * u n) (k : ℕ) :
    (compMat a b) ^ k * !![u 0, u 1; u 1, u 2] = !![u k, u (k + 1); u (k + 1), u (k + 2)] := by
  ext i j
  fin_cases j
  · have h := congrFun (compMat_pow_mulVec hu k 0) i
    fin_cases i <;>
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  · have h := congrFun (compMat_pow_mulVec hu k 1) i
    fin_cases i
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Nat.add_comm] using h
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        show 1 + k + 1 = k + 2 by omega] using h

/-- `2 × 2` matrix inverse from an invertible determinant in any commutative ring. -/
private lemma exists_mul_eq_one_of_isUnit_det {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (hdet : IsUnit (M 0 0 * M 1 1 - M 0 1 * M 1 0)) :
    ∃ N : Matrix (Fin 2) (Fin 2) R, M * N = 1 ∧ N * M = 1 := by
  obtain ⟨d, hd⟩ := hdet
  let N : Matrix (Fin 2) (Fin 2) R := ((d⁻¹ : Rˣ) : R) • !![M 1 1, -M 0 1; -M 1 0, M 0 0]
  have hdinv : ((d⁻¹ : Rˣ) : R) * (d : R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨N, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -((d⁻¹ : Rˣ) : R) * hd + hdinv
    · ring
    · ring
    · linear_combination -((d⁻¹ : Rˣ) : R) * hd + hdinv
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -((d⁻¹ : Rˣ) : R) * hd + hdinv
    · ring
    · ring
    · linear_combination -((d⁻¹ : Rˣ) : R) * hd + hdinv

/-- An integer `z` not divisible by prime `p` is a unit in `ZMod (p ^ e)`. -/
private lemma isUnit_zmod_prime_pow_of_not_dvd {p e : ℕ} [Fact p.Prime] {z : ℤ}
    (hz : ¬ (p : ℤ) ∣ z) : IsUnit (z : ZMod (p ^ e)) := by
  have hp : p.Prime := Fact.out
  have hcop : IsCoprime z (p ^ e : ℕ) := by
    have h1 : IsCoprime z (p : ℤ) :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hz |>.symm
    simpa [Nat.cast_pow] using h1.pow_right (n := e)
  obtain ⟨u, v, huv⟩ := hcop
  have huv' : (u : ZMod (p ^ e)) * (z : ZMod (p ^ e)) = 1 := by
    have h := congrArg (fun t : ℤ => (t : ZMod (p ^ e))) huv
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      add_zero, Int.cast_one] at h
    exact h
  exact isUnit_iff_exists_inv.mpr ⟨(u : ZMod (p ^ e)), by rw [mul_comm]; exact huv'⟩

/-- `IsCoprime M (p ^ e)` iff `(M : ZMod (p ^ e))` is a unit (for `1 ≤ e`). -/
private lemma isCoprime_prime_pow_iff_isUnit {p e : ℕ} [Fact p.Prime] {M : ℤ} :
    IsCoprime M (p ^ e : ℕ) ↔ IsUnit (M : ZMod (p ^ e)) := by
  constructor
  · rintro ⟨u, v, huv⟩
    have h := congrArg (fun t : ℤ => (t : ZMod (p ^ e))) huv
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      add_zero, Int.cast_one] at h
    exact isUnit_iff_exists_inv.mpr ⟨(u : ZMod (p ^ e)), by rw [mul_comm]; exact h⟩
  · intro hU
    by_cases he : e = 0
    · subst he; simp [isCoprime_one_right]
    have hp : p.Prime := Fact.out
    have hndvd : ¬ (p : ℤ) ∣ M := by
      intro hdvd
      obtain ⟨k, rfl⟩ := hdvd
      obtain ⟨u, hu⟩ := hU
      have hmul : (((p : ℤ) * k : ℤ) : ZMod (p ^ e)) * (u⁻¹ : (ZMod (p ^ e))ˣ) = 1 := by
        rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hpow : ((((p : ℤ) * k : ℤ) : ZMod (p ^ e)) * (u⁻¹ : (ZMod (p ^ e))ˣ)) ^ e = 1 := by
        rw [hmul, one_pow]
      have hzero : ((p : ℤ) : ZMod (p ^ e)) ^ e = 0 := by
        norm_cast; exact ZMod.natCast_self (p ^ e)
      rw [mul_pow, Int.cast_mul, mul_pow, hzero, zero_mul, zero_mul] at hpow
      have hne : (0 : ZMod (p ^ e)) ≠ 1 := by
        have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
        have hgt : 1 < p ^ e := one_lt_pow₀ hp.one_lt he
        have : Nontrivial (ZMod (p ^ e)) := ZMod.nontrivial_iff.mpr hgt.ne'
        exact zero_ne_one
      exact hne hpow
    have h1 : IsCoprime M (p : ℤ) :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hndvd |>.symm
    simpa [Nat.cast_pow] using h1.pow_right (n := e)

/-- Reducing `w (n + 2) = a * w (n + 1) + b * w n` to `ZMod m`. -/
private lemma rec_zmod {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) (m : ℕ) (n : ℕ) :
    (w (n + 2) : ZMod m) = (a : ZMod m) * (w (n + 1) : ZMod m) + (b : ZMod m) * (w n : ZMod m) := by
  simpa only [Int.cast_add, Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod m)) (hw n)

/-- Periodicity characterization for a `p`-regular recurrence modulo `p ^ e`. -/
private lemma isPeriod_iff_compMat_pow_eq_one_of_isRegular {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {p e : ℕ} [Fact p.Prime]
    (hreg : IsRegularMod w p) (ℓ : ℕ) :
    (∀ n : ℕ, w (n + ℓ) ≡ w n [ZMOD (p ^ e : ℕ)]) ↔
      (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))) ^ ℓ = 1 := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)) := compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))
  let W : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)) :=
    !![(w 0 : ZMod (p ^ e)), (w 1 : ZMod (p ^ e)); (w 1 : ZMod (p ^ e)), (w 2 : ZMod (p ^ e))]
  have hdet : IsUnit (W 0 0 * W 1 1 - W 0 1 * W 1 0) := by
    have h := isUnit_zmod_prime_pow_of_not_dvd (p := p) (e := e) hreg
    simpa [W, sq] using h
  obtain ⟨Winv, hWWinv, _⟩ := exists_mul_eq_one_of_isUnit_det W hdet
  constructor
  · intro hper
    have hAW : A ^ ℓ * W = W := by
      rw [show A ^ ℓ * W =
          (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))) ^ ℓ *
            !![(fun n => (w n : ZMod (p ^ e))) 0, (fun n => (w n : ZMod (p ^ e))) 1;
               (fun n => (w n : ZMod (p ^ e))) 1, (fun n => (w n : ZMod (p ^ e))) 2] from rfl,
        compMat_pow_mul_init (u := fun n => (w n : ZMod (p ^ e))) (rec_zmod hw (p ^ e)) ℓ]
      have h0 : (w ℓ : ZMod (p ^ e)) = (w 0 : ZMod (p ^ e)) := by
        simpa [zero_add] using (ZMod.intCast_eq_intCast_iff (w (0 + ℓ)) (w 0) (p ^ e)).mpr (hper 0)
      have h1 : (w (ℓ + 1) : ZMod (p ^ e)) = (w 1 : ZMod (p ^ e)) := by
        simpa [Nat.add_comm] using
          (ZMod.intCast_eq_intCast_iff (w (1 + ℓ)) (w 1) (p ^ e)).mpr (hper 1)
      have h2 : (w (ℓ + 2) : ZMod (p ^ e)) = (w 2 : ZMod (p ^ e)) := by
        simpa [Nat.add_comm] using
          (ZMod.intCast_eq_intCast_iff (w (2 + ℓ)) (w 2) (p ^ e)).mpr (hper 2)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [W, h0, h1, h2]
    calc
      A ^ ℓ = A ^ ℓ * 1 := (Matrix.mul_one _).symm
      _ = A ^ ℓ * (W * Winv) := by rw [hWWinv]
      _ = (A ^ ℓ * W) * Winv := (Matrix.mul_assoc _ _ _).symm
      _ = W * Winv := by rw [hAW]
      _ = 1 := hWWinv
  · intro hA n
    rw [← ZMod.intCast_eq_intCast_iff]
    have h := congrFun
      (compMat_pow_mulVec (u := fun n => (w n : ZMod (p ^ e))) (rec_zmod hw (p ^ e)) ℓ n) 0
    rw [hA, Matrix.one_mulVec] at h
    simpa using h.symm

/-- Restricted-period characterization for a `p`-regular recurrence modulo `p ^ e`. -/
private lemma isRestrictedPeriod_iff_compMat_pow_eq_scalar_of_isRegular {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {p e : ℕ} [Fact p.Prime]
    (hreg : IsRegularMod w p) (f : ℕ) :
    (∃ M : ℤ, IsCoprime M (p ^ e : ℕ) ∧ ∀ n : ℕ, w (n + f) ≡ M * w n [ZMOD (p ^ e : ℕ)]) ↔
      ∃ M : (ZMod (p ^ e))ˣ,
        (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))) ^ f = (M : ZMod (p ^ e)) • 1 := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)) := compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))
  let W : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)) :=
    !![(w 0 : ZMod (p ^ e)), (w 1 : ZMod (p ^ e)); (w 1 : ZMod (p ^ e)), (w 2 : ZMod (p ^ e))]
  have hdet : IsUnit (W 0 0 * W 1 1 - W 0 1 * W 1 0) := by
    have h := isUnit_zmod_prime_pow_of_not_dvd (p := p) (e := e) hreg
    simpa [W, sq] using h
  obtain ⟨Winv, hWWinv, _⟩ := exists_mul_eq_one_of_isUnit_det W hdet
  constructor
  · rintro ⟨M, hcop, hper⟩
    obtain ⟨u, hu⟩ := isCoprime_prime_pow_iff_isUnit.mp hcop
    refine ⟨u, ?_⟩
    have hAW : A ^ f * W = (u : ZMod (p ^ e)) • W := by
      rw [show A ^ f * W =
          (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))) ^ f *
            !![(fun n => (w n : ZMod (p ^ e))) 0, (fun n => (w n : ZMod (p ^ e))) 1;
               (fun n => (w n : ZMod (p ^ e))) 1, (fun n => (w n : ZMod (p ^ e))) 2] from rfl,
        compMat_pow_mul_init (u := fun n => (w n : ZMod (p ^ e))) (rec_zmod hw (p ^ e)) f]
      have h0 : (w f : ZMod (p ^ e)) = (u : ZMod (p ^ e)) * (w 0 : ZMod (p ^ e)) := by
        simpa [zero_add, hu] using
          (ZMod.intCast_eq_intCast_iff (w (0 + f)) (M * w 0) (p ^ e)).mpr (hper 0)
      have h1 : (w (f + 1) : ZMod (p ^ e)) = (u : ZMod (p ^ e)) * (w 1 : ZMod (p ^ e)) := by
        simpa [Nat.add_comm, hu] using
          (ZMod.intCast_eq_intCast_iff (w (1 + f)) (M * w 1) (p ^ e)).mpr (hper 1)
      have h2 : (w (f + 2) : ZMod (p ^ e)) = (u : ZMod (p ^ e)) * (w 2 : ZMod (p ^ e)) := by
        simpa [Nat.add_comm, hu] using
          (ZMod.intCast_eq_intCast_iff (w (2 + f)) (M * w 2) (p ^ e)).mpr (hper 2)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [W, h0, h1, h2]
    calc
      A ^ f = A ^ f * (W * Winv) := by rw [hWWinv, Matrix.mul_one]
      _ = (A ^ f * W) * Winv := (Matrix.mul_assoc _ _ _).symm
      _ = ((u : ZMod (p ^ e)) • W) * Winv := by rw [hAW]
      _ = (u : ZMod (p ^ e)) • (W * Winv) := Matrix.smul_mul _ _ _
      _ = (u : ZMod (p ^ e)) • 1 := by rw [hWWinv]
  · rintro ⟨u, hA⟩
    have : NeZero (p ^ e) := ⟨pow_ne_zero e (Fact.out : p.Prime).ne_zero⟩
    let M : ℤ := ((u : ZMod (p ^ e)).val : ℤ)
    have hMcast : (M : ZMod (p ^ e)) = (u : ZMod (p ^ e)) := by
      simp only [M, Int.cast_natCast, ZMod.natCast_zmod_val]
    refine ⟨M, isCoprime_prime_pow_iff_isUnit.mpr (by rw [hMcast]; exact u.isUnit), fun n => ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, hMcast]
    have h := congrFun
      (compMat_pow_mulVec (u := fun n => (w n : ZMod (p ^ e))) (rec_zmod hw (p ^ e)) f n) 0
    rw [hA, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    simpa using h.symm

/-- `compMat a b` is a unit in `Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))` when `p ∤ b`. -/
private lemma isUnit_compMat_zmod {a b : ℤ} {p e : ℕ} [Fact p.Prime] (hb : ¬ (p : ℤ) ∣ b) :
    IsUnit (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))) := by
  have hdet : IsUnit (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e)) 0 0 *
      compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e)) 1 1 -
      compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e)) 0 1 *
      compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e)) 1 0) := by
    have h := isUnit_zmod_prime_pow_of_not_dvd (p := p) (e := e) hb
    simpa [compMat] using h.neg
  obtain ⟨N, hMN, hNM⟩ := exists_mul_eq_one_of_isUnit_det _ hdet
  exact ⟨⟨compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e)), N, hMN, hNM⟩, rfl⟩

/-- Every recurrence with `p ∤ b` has positive period modulo `p ^ e`. -/
private lemma recurrencePeriodMod_pos_of_not_dvd {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {p e : ℕ} [Fact p.Prime]
    (hb : ¬ (p : ℤ) ∣ b) :
    0 < recurrencePeriodMod w (p ^ e) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨U, hU⟩ := isUnit_compMat_zmod (a := a) (b := b) (p := p) (e := e) hb
  have hord_pos : 0 < orderOf U := orderOf_pos U
  have hpow : (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))) ^ orderOf U = 1 := by
    rw [← hU, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have hmem : orderOf U ∈ {ℓ | 0 < ℓ ∧ ∀ n : ℕ, w (n + ℓ) ≡ w n [ZMOD (p ^ e : ℕ)]} := by
    refine ⟨hord_pos, fun n => ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    have h := congrFun (compMat_pow_mulVec (u := fun n => (w n : ZMod (p ^ e)))
      (rec_zmod hw (p ^ e)) (orderOf U) n) 0
    rw [hpow, Matrix.one_mulVec] at h
    simpa using h.symm
  exact (Nat.sInf_mem (s := {ℓ | 0 < ℓ ∧ ∀ n : ℕ, w (n + ℓ) ≡ w n [ZMOD (p ^ e : ℕ)]})
    ⟨orderOf U, hmem⟩).1

/-- `recurrencePeriodMod w m` is itself a period when it is positive. -/
private lemma recurrencePeriodMod_isPeriod {w : ℕ → ℤ} {m : ℕ}
    (hpos : 0 < recurrencePeriodMod w m) :
    ∀ n : ℕ, w (n + recurrencePeriodMod w m) ≡ w n [ZMOD m] := by
  have hne : {ℓ | 0 < ℓ ∧ ∀ n : ℕ, w (n + ℓ) ≡ w n [ZMOD m]}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [recurrencePeriodMod, h] at hpos
  exact (Nat.sInf_mem hne).2

/-- Any period modulo `m` is divisible by `recurrencePeriodMod w m` (when it is positive). -/
private lemma recurrencePeriodMod_dvd {w : ℕ → ℤ} {m ℓ : ℕ}
    (hpos : 0 < recurrencePeriodMod w m)
    (hper : ∀ n : ℕ, w (n + ℓ) ≡ w n [ZMOD m]) :
    recurrencePeriodMod w m ∣ ℓ := by
  set L := recurrencePeriodMod w m
  have hLper : ∀ n, w (n + L) ≡ w n [ZMOD m] := recurrencePeriodMod_isPeriod hpos
  have hLmul : ∀ q n, w (n + q * L) ≡ w n [ZMOD m] := by
    intro q
    induction q with
    | zero => intro n; simp [Int.ModEq.refl]
    | succ q ih =>
      intro n
      have h1 := hLper (n + q * L)
      rw [show n + (q + 1) * L = n + q * L + L by ring]
      exact h1.trans (ih n)
  have hrem_per : ∀ n, w (n + ℓ % L) ≡ w n [ZMOD m] := by
    intro n
    have hdiv : ℓ % L + (ℓ / L) * L = ℓ := by
      have := Nat.div_add_mod ℓ L; linarith
    have h1 := hLmul (ℓ / L) (n + ℓ % L)
    rw [show n + ℓ % L + ℓ / L * L = n + ℓ by linarith] at h1
    exact h1.symm.trans (hper n)
  by_contra hndvd
  have hrem_pos : 0 < ℓ % L := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
  have hle : L ≤ ℓ % L := Nat.sInf_le ⟨hrem_pos, hrem_per⟩
  exact absurd hle (not_le_of_gt (Nat.mod_lt ℓ hpos))

/-- For a `p`-regular recurrence, `recurrencePeriodMod w (p ^ e)` equals the order of `compMat`
in `GL_2(ZMod (p ^ e))` (expressed via `pow_eq_one`). -/
private lemma recurrencePeriodMod_eq_of_compMat_order {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {p e : ℕ} [Fact p.Prime]
    (hb : ¬ (p : ℤ) ∣ b) (hreg : IsRegularMod w p) {L : ℕ} (hLpos : 0 < L)
    (hL1 : (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))) ^ L = 1)
    (hLmin : ∀ k : ℕ, 0 < k → (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))) ^ k = 1 → L ≤ k) :
    recurrencePeriodMod w (p ^ e) = L := by
  have hpos := recurrencePeriodMod_pos_of_not_dvd hw (p := p) (e := e) hb
  apply le_antisymm
  · exact Nat.sInf_le ⟨hLpos, (isPeriod_iff_compMat_pow_eq_one_of_isRegular hw hreg L).mpr hL1⟩
  · exact hLmin _ hpos ((isPeriod_iff_compMat_pow_eq_one_of_isRegular hw hreg _).mp
      (recurrencePeriodMod_isPeriod hpos))

/-- For a `p`-regular recurrence, `recurrenceRestrictedPeriodMod w (p ^ e)` equals `f` if `A ^ f`
is a unit scalar matrix and no smaller positive power is. -/
private lemma recurrenceRestrictedPeriodMod_eq_of_compMat {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {p e : ℕ} [Fact p.Prime]
    (hreg : IsRegularMod w p) {f : ℕ} (hfpos : 0 < f)
    (hf1 : ∃ M : (ZMod (p ^ e))ˣ,
      (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))) ^ f = (M : ZMod (p ^ e)) • 1)
    (hfmin : ∀ k : ℕ, 0 < k → (∃ M : (ZMod (p ^ e))ˣ,
      (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))) ^ k = (M : ZMod (p ^ e)) • 1) → f ≤ k) :
    recurrenceRestrictedPeriodMod w (p ^ e) = f := by
  have hmem : f ∈ {k | 0 < k ∧ ∃ M : ℤ, IsCoprime M (p ^ e : ℕ) ∧
      ∀ n : ℕ, w (n + k) ≡ M * w n [ZMOD (p ^ e : ℕ)]} :=
    ⟨hfpos, (isRestrictedPeriod_iff_compMat_pow_eq_scalar_of_isRegular hw hreg f).mpr hf1⟩
  apply le_antisymm (Nat.sInf_le hmem)
  have hs := Nat.sInf_mem ⟨f, hmem⟩
  exact hfmin _ hs.1
    ((isRestrictedPeriod_iff_compMat_pow_eq_scalar_of_isRegular hw hreg _).mp hs.2)

/-- `residueCount` over a multiple of a period scales linearly. -/
private lemma residueCount_mul_period {w : ℕ → ℤ} {m L : ℕ}
    (hper : ∀ n, w (n + L) ≡ w n [ZMOD m]) (k : ℕ) (x : ℤ) :
    residueCount w m (k * L) x = k * residueCount w m L x := by
  induction k with
  | zero => simp [residueCount]
  | succ k ih =>
    have hsplit : Finset.range ((k + 1) * L) =
        Finset.range (k * L) ∪ (Finset.range L).image (fun j => k * L + j) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hn
        by_cases hlt : n < k * L
        · exact Or.inl hlt
        · refine Or.inr ⟨n - k * L, ?_, by omega⟩
          have : (k + 1) * L = k * L + L := by ring
          omega
      · rintro (hlt | ⟨j, hj, rfl⟩)
        · nlinarith
        · nlinarith
    have hdisj : Disjoint (Finset.range (k * L))
        ((Finset.range L).image (fun j => k * L + j)) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_range, Finset.mem_image] at hn1 hn2
      rcases hn2 with ⟨j, _, rfl⟩
      omega
    have hLmul : ∀ q n, w (n + q * L) ≡ w n [ZMOD m] := by
      intro q
      induction q with
      | zero => intro n; simp [Int.ModEq.refl]
      | succ q ihq =>
        intro n
        rw [show n + (q + 1) * L = n + q * L + L by ring]
        exact (hper _).trans (ihq n)
    have himg : (((Finset.range L).image (fun j => k * L + j)).filter
        fun n => w n ≡ x [ZMOD m]).card = residueCount w m L x := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
      dsimp [residueCount]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      have hshift : w (k * L + j) ≡ w j [ZMOD m] := by
        simpa [Nat.add_comm] using hLmul k j
      constructor
      · rintro ⟨hj, hmod⟩
        exact ⟨hj, hshift.symm.trans hmod⟩
      · rintro ⟨hj, hmod⟩
        exact ⟨hj, hshift.trans hmod⟩
    dsimp [residueCount] at ih ⊢
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih, himg]
    dsimp [residueCount]
    ring

/-- Sum of `residueCount` over all lifts of `x` mod `m` to `m * k` equals `residueCount` mod `m`. -/
private lemma sum_residueCount_lifts {w : ℕ → ℤ} {m k L : ℕ} (hm : 0 < m) (hk : 0 < k) (x : ℤ) :
    ∑ j ∈ Finset.range k, residueCount w (m * k) L (x + j * m) = residueCount w m L x := by
  dsimp [residueCount]
  rw [← Finset.card_biUnion]
  · congr 1
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨j, _, hnL, hmod⟩
      refine ⟨hnL, ?_⟩
      have h1 : w n ≡ x + j * m [ZMOD m] := hmod.of_dvd (by exact_mod_cast dvd_mul_right m k)
      have h2 : (x + j * m : ℤ) ≡ x [ZMOD m] := by
        rw [Int.modEq_iff_dvd]; exact ⟨-j, by ring⟩
      exact h1.trans h2
    · rintro ⟨hnL, hmod⟩
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
      have hq' : w n = x + m * q := by linarith
      let j : ℕ := (q % (k : ℤ)).toNat
      have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
      have hj_nn : 0 ≤ q % (k : ℤ) := Int.emod_nonneg q hkZ.ne'
      have hj_lt : q % (k : ℤ) < k := Int.emod_lt_of_pos q hkZ
      have hj_val : (j : ℤ) = q % (k : ℤ) := Int.toNat_of_nonneg hj_nn
      refine ⟨j, by omega, hnL, ?_⟩
      rw [Int.modEq_iff_dvd]
      refine ⟨-(q / (k : ℤ)), ?_⟩
      have hdiv := Int.emod_add_mul_ediv q (k : ℤ)
      nlinarith
  · intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [Finset.mem_filter] at hn₁ hn₂
    have hmod : (x + j₁ * m : ℤ) ≡ x + j₂ * m [ZMOD (m * k : ℕ)] := hn₁.2.symm.trans hn₂.2
    rw [Int.modEq_iff_dvd] at hmod
    obtain ⟨t, ht⟩ := hmod
    have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    have hdiff : ((j₂ : ℤ) - (j₁ : ℤ)) = (k : ℤ) * t := by
      have : (m : ℤ) * ((j₂ : ℤ) - (j₁ : ℤ)) = (m : ℤ) * ((k : ℤ) * t) := by
        push_cast at ht; linarith
      exact mul_left_cancel₀ hmZ.ne' this
    have hk_dvd : (k : ℤ) ∣ (j₂ : ℤ) - (j₁ : ℤ) := ⟨t, hdiff⟩
    have hlt1 : -(k : ℤ) < (j₂ : ℤ) - (j₁ : ℤ) := by omega
    have hlt2 : (j₂ : ℤ) - (j₁ : ℤ) < (k : ℤ) := by omega
    have hzero : (j₂ : ℤ) - (j₁ : ℤ) = 0 := by
      rcases lt_trichotomy t 0 with htneg | rfl | htpos
      · nlinarith
      · linarith
      · nlinarith
    omega

/-- Uniform distribution modulo `m * k` implies uniform distribution modulo `m` (for `m, k > 0`). -/
private lemma isUniformlyDistributedMod_of_dvd {w : ℕ → ℤ} {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hud : IsUniformlyDistributedMod w (m * k)) :
    IsUniformlyDistributedMod w m := by
  have hper_mk := recurrencePeriodMod_isPeriod hud.1
  have hper_m : ∀ n, w (n + recurrencePeriodMod w (m * k)) ≡ w n [ZMOD m] :=
    fun n => (hper_mk n).of_dvd (by exact_mod_cast dvd_mul_right m k)
  have hpos_m : 0 < recurrencePeriodMod w m :=
    (Nat.sInf_mem (s := {ℓ | 0 < ℓ ∧ ∀ n : ℕ, w (n + ℓ) ≡ w n [ZMOD m]})
      ⟨recurrencePeriodMod w (m * k), hud.1, hper_m⟩).1
  refine ⟨hpos_m, fun x => ?_⟩
  obtain ⟨q, hq⟩ := recurrencePeriodMod_dvd hpos_m hper_m
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    exact hud.1.ne' hq
  have hsum := sum_residueCount_lifts (w := w) (L := recurrencePeriodMod w (m * k)) hm hk x
  have hconst : ∀ j ∈ Finset.range k,
      m * k * residueCount w (m * k) (recurrencePeriodMod w (m * k)) (x + j * m) =
        recurrencePeriodMod w (m * k) := fun j _ => hud.2 _
  have hmul_sum : m * k * residueCount w m (recurrencePeriodMod w (m * k)) x =
      k * recurrencePeriodMod w (m * k) := by
    rw [← hsum, Finset.mul_sum]
    calc
      ∑ j ∈ Finset.range k, m * k * residueCount w (m * k) (recurrencePeriodMod w (m * k))
          (x + j * m) = ∑ _j ∈ Finset.range k, recurrencePeriodMod w (m * k) :=
        Finset.sum_congr rfl hconst
      _ = k * recurrencePeriodMod w (m * k) := by simp
  have hmul_m : m * residueCount w m (recurrencePeriodMod w (m * k)) x =
      recurrencePeriodMod w (m * k) := by
    have h1 : k * (m * residueCount w m (recurrencePeriodMod w (m * k)) x) =
        k * recurrencePeriodMod w (m * k) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hk h1
  rw [hq, mul_comm (recurrencePeriodMod w m) q,
    residueCount_mul_period (recurrencePeriodMod_isPeriod hpos_m) q x] at hmul_m
  have h2 : q * (m * residueCount w m (recurrencePeriodMod w m) x) =
      q * recurrencePeriodMod w m := by linarith
  exact Nat.eq_of_mul_eq_mul_left hq_pos h2

/-- If `w` is uniformly distributed modulo `p` (`p` prime, `p ∤ b`), then `w` is `p`-regular. -/
private lemma isRegularMod_of_isUniformlyDistributedMod {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {p : ℕ} [Fact p.Prime]
    (hb : ¬ (p : ℤ) ∣ b) (hud : IsUniformlyDistributedMod w p) :
    IsRegularMod w p := by
  by_contra hirr
  rcases dvd_all_or_not_dvd_all_of_not_isRegularMod hw hb hirr with hall | hnone
  · have hzero : residueCount w p (recurrencePeriodMod w p) 1 = 0 := by
      rw [residueCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n _ hmod
      have h1 : (p : ℤ) ∣ 1 := by
        have hsub : (p : ℤ) ∣ 1 - w n := Int.modEq_iff_dvd.mp hmod
        have := dvd_add hsub (hall n)
        simpa using this
      have hp : p.Prime := Fact.out
      have := Int.le_of_dvd one_pos h1
      have := hp.two_le
      omega
    have h := hud.2 1
    rw [hzero, mul_zero] at h
    exact hud.1.ne h
  · have hzero : residueCount w p (recurrencePeriodMod w p) 0 = 0 := by
      rw [residueCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n _ hmod
      exact hnone n (Int.modEq_zero_iff_dvd.mp hmod)
    have h := hud.2 0
    rw [hzero, mul_zero] at h
    exact hud.1.ne h

/-- Closed form modulo an odd prime `p` when `p ∣ a ^ 2 + 4 * b`:
`(w n : ZMod p) = α ^ n * (w 0 + n * (α⁻¹ * w 1 - w 0))` where `α = a * 2⁻¹`. -/
private lemma closed_form_zmod_prime_of_dvd_discr {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hb : ¬ (p : ℤ) ∣ b) (hD : (p : ℤ) ∣ a ^ 2 + 4 * b) :
    let α : ZMod p := (a : ZMod p) * (2 : ZMod p)⁻¹
    α ≠ 0 ∧ ∀ n : ℕ,
      (w n : ZMod p) = α ^ n * ((w 0 : ZMod p) + n * (α⁻¹ * (w 1 : ZMod p) - w 0)) := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hD' : (a : ZMod p) ^ 2 + 4 * (b : ZMod p) = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + 4 * b) p).mpr hD
    simpa only [Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using h
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro ha0
    rw [ha0, zero_pow (by decide), zero_add] at hD'
    have h4 : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by ring
      rw [this]; exact pow_ne_zero 2 h2
    exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp ((mul_eq_zero.mp hD').resolve_left h4))
  set α : ZMod p := (a : ZMod p) * (2 : ZMod p)⁻¹
  have hα : α ≠ 0 := mul_ne_zero ha_ne (inv_ne_zero h2)
  have ha_eq : (a : ZMod p) = 2 * α := by dsimp [α]; field_simp
  have hb_eq : (b : ZMod p) = -(α ^ 2) := by
    dsimp [α]; field_simp; linear_combination hD'
  refine ⟨hα, fun n => ?_⟩
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [pow_one, Nat.cast_one, one_mul]
    rw [mul_add, mul_sub, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
    ring
  | more n ih0 ih1 =>
    rw [rec_zmod hw p n, ha_eq, hb_eq, ih1, ih0]
    push_cast
    rw [pow_succ, pow_succ]
    ring

/-- For an odd prime `p` with `p ∤ b` and `p ∤ a ^ 2 + 4 * b`, we have `A ^ (p ^ 2 - 1) = 1`
over `ZMod p`. -/
private lemma compMat_pow_prime_sq_sub_one_eq_one {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hb : ¬ (p : ℤ) ∣ b) (hD : ¬ (p : ℤ) ∣ a ^ 2 + 4 * b) :
    (compMat (a : ZMod p) (b : ZMod p)) ^ (p ^ 2 - 1) = 1 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let A : Matrix (Fin 2) (Fin 2) (ZMod p) := compMat (a : ZMod p) (b : ZMod p)
  have hA2 : A ^ 2 = (a : ZMod p) • A + (b : ZMod p) • 1 := compMat_sq _ _
  let T : Matrix (Fin 2) (Fin 2) (ZMod p) := (2 : ZMod p) • A - (a : ZMod p) • 1
  have hT2 : T ^ 2 = ((a ^ 2 + 4 * b : ℤ) : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    dsimp [T]
    rw [sq, sub_mul, mul_sub, mul_sub]
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [A, compMat]; ring)
  have hTp : T ^ p = (2 : ZMod p) • A ^ p - (a : ZMod p) • 1 := by
    have hcomm : Commute ((2 : ZMod p) • A)
        (-(a : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) := by
      rw [Commute, SemiconjBy]
      ext i j; fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
    have hT_eq : T = (2 : ZMod p) • A +
        (-(a : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) := by
      ext i j; simp [T, sub_eq_add_neg]
    rw [hT_eq, hcomm.add_pow]
    have hmid : ∀ k ∈ Finset.Ioo 0 p,
        ((2 : ZMod p) • A) ^ k * (-(a : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) ^ (p - k) *
          (p.choose k : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
      intro k hk
      rw [Finset.mem_Ioo] at hk
      have hdvd : p ∣ p.choose k := hp.dvd_choose_self hk.1.ne' hk.2
      have hcz : (p.choose k : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
        have hz : ((p.choose k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
        ext i j; simp [Matrix.natCast_apply, hz]
      rw [hcz, mul_zero]
    rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    have hsum0 : ∑ k ∈ Finset.Ico 1 p,
        ((2 : ZMod p) • A) ^ k * (-(a : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) ^ (p - k) *
          (p.choose k : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact hmid k (Finset.mem_Ioo.mpr ⟨hk.1, hk.2⟩)
    rw [hsum0, add_zero, Nat.sub_zero, Nat.sub_self, pow_zero, pow_zero, one_mul, mul_one,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one, mul_one,
      smul_pow, smul_pow, one_pow, ZMod.pow_card, ZMod.pow_card, add_comm, sub_eq_add_neg,
      neg_smul]
  have hTp2 : T ^ p = (((a ^ 2 + 4 * b : ℤ) : ZMod p) ^ ((p - 1) / 2)) • T := by
    have hexp : 2 * ((p - 1) / 2) + 1 = p := by
      have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      omega
    calc
      T ^ p = T ^ (2 * ((p - 1) / 2) + 1) := by rw [hexp]
      _ = (T ^ 2) ^ ((p - 1) / 2) * T := by rw [pow_succ, pow_mul]
      _ = (((a ^ 2 + 4 * b : ℤ) : ZMod p) ^ ((p - 1) / 2)) • T := by
        rw [hT2, smul_pow, one_pow, Matrix.smul_mul, Matrix.one_mul]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hD_ne : ((a ^ 2 + 4 * b : ℤ) : ZMod p) ≠ 0 :=
    fun h => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  have hDsq : (((a ^ 2 + 4 * b : ℤ) : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    have h2div : (p - 1) / 2 * 2 = p - 1 := by
      have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      omega
    rw [h2div]
    exact ZMod.pow_card_sub_one_eq_one hD_ne
  rcases sq_eq_one_iff.mp hDsq with h1 | hm1
  · rw [h1, one_smul] at hTp2
    have h2Ap : (2 : ZMod p) • A ^ p = (2 : ZMod p) • A := by
      have h : (2 : ZMod p) • A ^ p - (a : ZMod p) • 1 = (2 : ZMod p) • A - (a : ZMod p) • 1 := by
        rw [← hTp, hTp2]
      exact sub_left_inj.mp h
    have hAp : A ^ p = A := by
      have := congrArg ((2 : ZMod p)⁻¹ • ·) h2Ap
      simpa [smul_smul, inv_mul_cancel₀ h2] using this
    have hA_det : IsUnit (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
      have h : IsUnit (-(b : ZMod p)) := by
        rw [isUnit_iff_ne_zero, neg_ne_zero]
        exact fun h0 => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0)
      simpa [A, compMat] using h
    obtain ⟨Ainv, hAAinv, _⟩ := exists_mul_eq_one_of_isUnit_det A hA_det
    have hAp1 : A ^ (p - 1) = 1 := by
      calc
        A ^ (p - 1) = A ^ (p - 1) * (A * Ainv) := by rw [hAAinv, Matrix.mul_one]
        _ = (A ^ (p - 1) * A) * Ainv := (Matrix.mul_assoc _ _ _).symm
        _ = A ^ p * Ainv := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
        _ = A * Ainv := by rw [hAp]
        _ = 1 := hAAinv
    have hdvd : p - 1 ∣ p ^ 2 - 1 := ⟨p + 1, by
      have hp2_ge : 1 ≤ p ^ 2 := by have := hp.two_le; nlinarith
      zify [hp.pos, hp2_ge]; ring⟩
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul, hAp1, one_pow]
  · rw [hm1, neg_one_smul] at hTp2
    have h2Ap : (2 : ZMod p) • A ^ p = (2 : ZMod p) • ((a : ZMod p) • 1 - A) := by
      have h : (2 : ZMod p) • A ^ p - (a : ZMod p) • 1 =
          -((2 : ZMod p) • A - (a : ZMod p) • 1) := by
        rw [← hTp, hTp2]
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hij ⊢
      linear_combination hij
    have hAp : A ^ p = (a : ZMod p) • 1 - A := by
      have := congrArg ((2 : ZMod p)⁻¹ • ·) h2Ap
      simpa [smul_smul, inv_mul_cancel₀ h2] using this
    have hAp1 : A ^ (p + 1) = (-(b : ZMod p)) • 1 := by
      rw [pow_succ, hAp, sub_mul, Matrix.smul_mul, Matrix.one_mul, ← sq, hA2]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hexp : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      have hp2_ge : 1 ≤ p ^ 2 := by have := hp.two_le; nlinarith
      zify [hp.pos, hp2_ge]; ring
    rw [hexp, pow_mul, hAp1, smul_pow, one_pow]
    have hb_ne : (-(b : ZMod p)) ≠ 0 := by
      rw [neg_ne_zero]
      exact fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)
    rw [ZMod.pow_card_sub_one_eq_one hb_ne, one_smul]

end Helpers

/-- **Lemma 2.2 (v).** If `b` is odd and `w₀, w₁` are not both even, then `w` is `2`-irregular
iff `a` is even, `b` is odd and `w₀, w₁` are odd; in that case `2 ∣ D` and every `w_n` is odd.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Lemma 2.2 (v) (`integers-2025-A1-lem-2-2`). -/
public theorem not_isRegularMod_two_iff
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) (hb : ¬ (2 : ℤ) ∣ b)
        (hw01 : ¬ ((2 : ℤ) ∣ w 0 ∧ (2 : ℤ) ∣ w 1)) :
    (¬ IsRegularMod w 2 ↔ (2 : ℤ) ∣ a ∧ ¬ (2 : ℤ) ∣ b ∧ ¬ (2 : ℤ) ∣ w 0 ∧ ¬ (2 : ℤ) ∣ w 1) ∧
      (¬ IsRegularMod w 2 → (2 : ℤ) ∣ a ^ 2 + 4 * b ∧ ∀ n : ℕ, ¬ (2 : ℤ) ∣ w n) := by
  have hb' : (b : ZMod 2) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp h)
  have hw01' : ¬ ((w 0 : ZMod 2) = 0 ∧ (w 1 : ZMod 2) = 0) := by
    rintro ⟨h0, h1⟩
    exact hw01 ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd (w 0) 2).mp h0,
      (ZMod.intCast_zmod_eq_zero_iff_dvd (w 1) 2).mp h1⟩
  have hrec0 : (w 2 : ZMod 2) =
      (a : ZMod 2) * (w 1 : ZMod 2) + (b : ZMod 2) * (w 0 : ZMod 2) := by
    simpa using rec_zmod hw 2 0
  have hfin : ∀ a b x y : ZMod 2, b ≠ 0 → ¬ (x = 0 ∧ y = 0) →
      (x * (a * y + b * x) - y ^ 2 = 0 ↔ a = 0 ∧ b ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0) := by decide
  have hiff : ¬ IsRegularMod w 2 ↔
      (2 : ℤ) ∣ a ∧ ¬ (2 : ℤ) ∣ b ∧ ¬ (2 : ℤ) ∣ w 0 ∧ ¬ (2 : ℤ) ∣ w 1 := by
    rw [not_isRegularMod_iff_cast_det_eq_zero, hrec0,
      hfin (a : ZMod 2) (b : ZMod 2) (w 0 : ZMod 2) (w 1 : ZMod 2) hb' hw01']
    simp only [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_cast
  refine ⟨hiff, fun hirr => ?_⟩
  obtain ⟨ha, _, hw0, _⟩ := hiff.mp hirr
  refine ⟨?_, (dvd_all_or_not_dvd_all_of_not_isRegularMod hw hb hirr).resolve_left
    (fun h => hw0 (h 0))⟩
  obtain ⟨k, rfl⟩ := ha
  exact ⟨2 * k ^ 2 + 2 * b, by ring⟩

/-- **Theorem 2.3 (i).** For a prime `p` with `p ∤ b` and `D = a² + 4b`: `w(a, b)` is uniformly
distributed modulo `p` iff `p ∣ D` and `w` is `p`-regular. In this case `h(p) = p`; if `p ≥ 3` then
`a ≢ 0 (mod p)` and `E(p) = λ(p)/p = ord_p(a/2)`; if `p = 2` then `E(p) = 1`; and `E(p) ∣ p - 1`.
(The equalities `E(p) = ord_p(M_w(p)) = ord_p(α)` and `α ≡ β ≡ a/2` are not formalized.) Here
`w_{n+2} = a w_{n+1} + b w_n`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Theorem 2.3 (i) (`integers-2025-A1-thm-2-3`). -/
public theorem uniformlyDistributedMod_prime_iff
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {p : ℕ} [Fact p.Prime]
        (hb : ¬ (p : ℤ) ∣ b) :
    let E := recurrencePeriodMod w p / p
    (IsUniformlyDistributedMod w p ↔ (p : ℤ) ∣ a ^ 2 + 4 * b ∧ IsRegularMod w p) ∧
      (IsUniformlyDistributedMod w p →
        recurrenceRestrictedPeriodMod w p = p ∧
          (3 ≤ p → ¬ (p : ℤ) ∣ a ∧ E = orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹)) ∧
          (p = 2 → E = 1) ∧ E ∣ p - 1) := by
  have hp : p.Prime := Fact.out
  have hmain : (p : ℤ) ∣ a ^ 2 + 4 * b → IsRegularMod w p →
      IsUniformlyDistributedMod w p ∧
      recurrenceRestrictedPeriodMod w p = p ∧
      (3 ≤ p → ¬ (p : ℤ) ∣ a ∧
        recurrencePeriodMod w p / p = orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹)) ∧
      (p = 2 → recurrencePeriodMod w p / p = 1) ∧
      recurrencePeriodMod w p / p ∣ p - 1 := by
    intro hD hreg
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨ha, hreg_iff⟩ := isRegularMod_two_iff_of_two_dvd_discr hw hb hD
      have hne01 : ¬ w 0 ≡ w 1 [ZMOD (2 : ℕ)] := hreg_iff.mp hreg
      have ha0 : (a : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mpr ha
      have hb1 : (b : ZMod 2) = 1 :=
        zmod2_eq_one_of_ne_zero _ (fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp h))
      have hA2 : (compMat (a : ZMod 2) (b : ZMod 2)) ^ 2 = 1 := by
        rw [ha0, hb1]; exact compMat_sq_zmod2_01
      have hA1 : ∀ M : (ZMod 2)ˣ, (compMat (a : ZMod 2) (b : ZMod 2)) ^ 1 ≠ (M : ZMod 2) • 1 := by
        intro M h
        have h01 := congrFun (congrFun h 0) 1
        simp [compMat] at h01
      have hper : recurrencePeriodMod w 2 = 2 := by
        have h := recurrencePeriodMod_eq_of_compMat_order hw (p := 2) (e := 1) hb hreg
          (L := 2) (by norm_num) (by simpa using hA2) (fun k hk1 hk => by
            by_contra hlt
            have hk1' : k = 1 := by omega
            subst hk1'
            exact hA1 1 (by simpa using hk))
        simpa using h
      have hres : recurrenceRestrictedPeriodMod w 2 = 2 := by
        have h := recurrenceRestrictedPeriodMod_eq_of_compMat hw (p := 2) (e := 1) hreg
          (f := 2) (by norm_num) ⟨1, by simpa using hA2⟩ (fun k hk1 ⟨M, hM⟩ => by
            by_contra hlt
            have hk1' : k = 1 := by omega
            subst hk1'
            exact hA1 M (by simpa using hM))
        simpa using h
      have hud : IsUniformlyDistributedMod w 2 := by
        refine ⟨by rw [hper]; norm_num, fun x => ?_⟩
        rw [hper]
        have hrc : residueCount w 2 2 x = 1 := by
          dsimp [residueCount]
          have h01 : (w 0 : ZMod 2) ≠ (w 1 : ZMod 2) :=
            fun h => hne01 ((ZMod.intCast_eq_intCast_iff (w 0) (w 1) 2).mp h)
          have hfin : ∀ u v y : ZMod 2, u ≠ v →
              (if u = y then 1 else 0) + (if v = y then 1 else 0) = 1 := by decide
          have hrange2 : Finset.range 2 = {0, 1} := by decide
          rw [hrange2, Finset.filter_insert, Finset.filter_singleton]
          split_ifs with h0 h1 h1
          · exact absurd (((ZMod.intCast_eq_intCast_iff _ _ 2).mpr h0).trans
              ((ZMod.intCast_eq_intCast_iff _ _ 2).mpr h1).symm) h01
          · rfl
          · rfl
          · have h0' : (w 0 : ZMod 2) ≠ (x : ZMod 2) :=
              fun h => h0 ((ZMod.intCast_eq_intCast_iff _ _ 2).mp h)
            have h1' : (w 1 : ZMod 2) ≠ (x : ZMod 2) :=
              fun h => h1 ((ZMod.intCast_eq_intCast_iff _ _ 2).mp h)
            have := hfin (w 0 : ZMod 2) (w 1 : ZMod 2) (x : ZMod 2) h01
            rw [ite_eq_right_iff.mpr (fun h => absurd h h0'),
              ite_eq_right_iff.mpr (fun h => absurd h h1')] at this
            norm_num at this
        omega
      exact ⟨hud, hres, fun h => by omega, fun _ => by rw [hper], by rw [hper]⟩
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      obtain ⟨hα_ne, hcf⟩ := closed_form_zmod_prime_of_dvd_discr hw hp2 hb hD
      set α : ZMod p := (a : ZMod p) * (2 : ZMod p)⁻¹
      have hha : ¬ (p : ℤ) ∣ a := by
        intro ha
        have ha0 : (a : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr ha
        exact hα_ne (by simp [α, ha0])
      set c : ZMod p := α⁻¹ * (w 1 : ZMod p) - (w 0 : ZMod p)
      have hc_ne : c ≠ 0 := by
        intro hc0
        have hw1 : (w 1 : ZMod p) = α * (w 0 : ZMod p) := by
          have h1 : α⁻¹ * (w 1 : ZMod p) = (w 0 : ZMod p) := sub_eq_zero.mp hc0
          calc (w 1 : ZMod p) = α * (α⁻¹ * (w 1 : ZMod p)) := by
                rw [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]
            _ = α * (w 0 : ZMod p) := by rw [h1]
        have h2 := (not_isRegularMod_iff_of_dvd_discr hw hp2 hb
          (fun ⟨h0, h1⟩ => hreg (by
            have h0' := (ZMod.intCast_zmod_eq_zero_iff_dvd (w 0) p).mpr h0
            have h1' := (ZMod.intCast_zmod_eq_zero_iff_dvd (w 1) p).mpr h1
            have hirr : ¬ IsRegularMod w p :=
              not_isRegularMod_iff_cast_det_eq_zero.mpr (by simp [h0', h1'])
            exact absurd hreg hirr)) hD).2.1
        exact h2.mpr hw1 hreg
      have hfin_ord : IsOfFinOrder α :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, by omega, ZMod.pow_card_sub_one_eq_one hα_ne⟩
      have hord_pos : 0 < orderOf α := hfin_ord.orderOf_pos
      have hord_dvd : orderOf α ∣ p - 1 := by
        rw [orderOf_dvd_iff_pow_eq_one]
        exact ZMod.pow_card_sub_one_eq_one hα_ne
      have hcop_ord_p : Nat.Coprime (orderOf α) p := by
        have hle : orderOf α ≤ p - 1 := Nat.le_of_dvd (by omega) hord_dvd
        exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hord_pos (by omega))).symm
      -- Restricted period `h(p) = p`.
      have hres_p : ∀ n, w (n + p) ≡ ((α.val : ℤ)) * w n [ZMOD (p : ℕ)] := by
        intro n
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
          hcf (n + p), hcf n, pow_add, ZMod.pow_card]
        push_cast; simp; ring
      have hres : recurrenceRestrictedPeriodMod w p = p := by
        have hMcop : IsCoprime (α.val : ℤ) (p : ℕ) := by
          have h := isCoprime_prime_pow_iff_isUnit (p := p) (e := 1) (M := (α.val : ℤ))
          rw [pow_one] at h
          exact h.mpr (by
            simp only [Int.cast_natCast, ZMod.natCast_zmod_val, isUnit_iff_ne_zero]
            exact hα_ne)
        have hmem : p ∈ {f | 0 < f ∧ ∃ M : ℤ, IsCoprime M p ∧
            ∀ n : ℕ, w (n + f) ≡ M * w n [ZMOD p]} := ⟨hp.pos, α.val, hMcop, hres_p⟩
        apply le_antisymm (Nat.sInf_le hmem)
        have hs := Nat.sInf_mem ⟨p, hmem⟩
        obtain ⟨M, _, hM⟩ := hs.2
        have hfpos : 0 < recurrenceRestrictedPeriodMod w p := hs.1
        set f := recurrenceRestrictedPeriodMod w p
        have h0 : (w f : ZMod p) = (M : ZMod p) * (w 0 : ZMod p) := by
          simpa [zero_add] using (ZMod.intCast_eq_intCast_iff (w (0 + f)) (M * w 0) p).mpr (hM 0)
        have h1 : (w (1 + f) : ZMod p) = (M : ZMod p) * (w 1 : ZMod p) := by
          simpa using (ZMod.intCast_eq_intCast_iff (w (1 + f)) (M * w 1) p).mpr (hM 1)
        rw [hcf f] at h0
        rw [hcf (1 + f), hcf 1] at h1
        have hf0 : (f : ZMod p) * c = 0 := by
          have hmul : α ^ (1 + f) * ((w 0 : ZMod p) + (1 + f : ℕ) * c) -
              α * (α ^ f * ((w 0 : ZMod p) + (f : ℕ) * c)) =
              (M : ZMod p) * (α * ((w 0 : ZMod p) + c) - α * (w 0 : ZMod p)) := by
            have h1' : α ^ (1 + f) * ((w 0 : ZMod p) + (1 + f : ℕ) * c) =
                (M : ZMod p) * (α ^ 1 * ((w 0 : ZMod p) + (1 : ℕ) * c)) := h1
            linear_combination h1' - α * h0
          have hM_eq : (M : ZMod p) = α ^ f := by
            have h2 : α ^ (1 + f) * c = (M : ZMod p) * (α * c) := by
              push_cast at hmul
              linear_combination hmul
            have h3 : (α ^ f - (M : ZMod p)) * (α * c) = 0 := by
              rw [show α ^ (1 + f) = α * α ^ f by rw [pow_add, pow_one]] at h2
              linear_combination h2
            exact (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right
              (mul_ne_zero hα_ne hc_ne))).symm
          rw [hM_eq] at h0
          have h4 : α ^ f * ((f : ZMod p) * c) = 0 := by linear_combination h0
          exact (mul_eq_zero.mp h4).resolve_left (pow_ne_zero f hα_ne)
        have hf_dvd : p ∣ f := (ZMod.natCast_eq_zero_iff f p).mp
          ((mul_eq_zero.mp hf0).resolve_right hc_ne)
        exact Nat.le_of_dvd hfpos hf_dvd
      -- Period `λ(p) = p * orderOf α`.
      have hper_pE : ∀ n, w (n + p * orderOf α) ≡ w n [ZMOD (p : ℕ)] := by
        intro n
        rw [← ZMod.intCast_eq_intCast_iff, hcf (n + p * orderOf α), hcf n, pow_add,
          pow_mul, ZMod.pow_card, pow_orderOf_eq_one, mul_one]
        push_cast; simp
      have hper : recurrencePeriodMod w p = p * orderOf α := by
        have hmem : p * orderOf α ∈ {ℓ | 0 < ℓ ∧ ∀ n : ℕ, w (n + ℓ) ≡ w n [ZMOD p]} :=
          ⟨Nat.mul_pos hp.pos hord_pos, hper_pE⟩
        apply le_antisymm (Nat.sInf_le hmem)
        have hs := Nat.sInf_mem ⟨p * orderOf α, hmem⟩
        set L := recurrencePeriodMod w p
        have hL_dvd_res : p ∣ L := by
          have h0 : (w L : ZMod p) = (w 0 : ZMod p) := by
            simpa [zero_add] using (ZMod.intCast_eq_intCast_iff (w (0 + L)) (w 0) p).mpr (hs.2 0)
          have h1 : (w (1 + L) : ZMod p) = (w 1 : ZMod p) := by
            simpa using (ZMod.intCast_eq_intCast_iff (w (1 + L)) (w 1) p).mpr (hs.2 1)
          rw [hcf L] at h0
          rw [hcf (1 + L), hcf 1] at h1
          have hαL : α ^ L = 1 := by
            have h2 : α ^ (1 + L) * c = α * c := by
              have hsub : α ^ (1 + L) * ((w 0 : ZMod p) + (1 + L : ℕ) * c) -
                  α * (α ^ L * ((w 0 : ZMod p) + (L : ℕ) * c)) =
                  α ^ 1 * ((w 0 : ZMod p) + (1 : ℕ) * c) - α * (w 0 : ZMod p) := by
                linear_combination h1 - α * h0
              push_cast at hsub; linear_combination hsub
            have h3 : (α ^ L - 1) * (α * c) = 0 := by
              rw [show α ^ (1 + L) = α * α ^ L by rw [pow_add, pow_one]] at h2
              linear_combination h2
            exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right (mul_ne_zero hα_ne hc_ne))
          rw [hαL, one_mul] at h0
          have hLc : (L : ZMod p) * c = 0 := by linear_combination h0
          exact (ZMod.natCast_eq_zero_iff L p).mp ((mul_eq_zero.mp hLc).resolve_right hc_ne)
        have hord_dvd_L : orderOf α ∣ L := by
          rw [orderOf_dvd_iff_pow_eq_one]
          have h0 : (w L : ZMod p) = (w 0 : ZMod p) := by
            simpa [zero_add] using (ZMod.intCast_eq_intCast_iff (w (0 + L)) (w 0) p).mpr (hs.2 0)
          have h1 : (w (1 + L) : ZMod p) = (w 1 : ZMod p) := by
            simpa using (ZMod.intCast_eq_intCast_iff (w (1 + L)) (w 1) p).mpr (hs.2 1)
          rw [hcf L] at h0; rw [hcf (1 + L), hcf 1] at h1
          have hsub : α ^ (1 + L) * ((w 0 : ZMod p) + (1 + L : ℕ) * c) -
              α * (α ^ L * ((w 0 : ZMod p) + (L : ℕ) * c)) =
              α ^ 1 * ((w 0 : ZMod p) + (1 : ℕ) * c) - α * (w 0 : ZMod p) := by
            linear_combination h1 - α * h0
          have h2 : (α ^ L - 1) * (α * c) = 0 := by
            push_cast at hsub
            rw [show α ^ (1 + L) = α * α ^ L by rw [pow_add, pow_one]] at hsub
            linear_combination hsub
          exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (mul_ne_zero hα_ne hc_ne))
        exact Nat.le_of_dvd hs.1 (hcop_ord_p.symm.mul_dvd_of_dvd_of_dvd hL_dvd_res hord_dvd_L)
      -- Uniform distribution modulo `p`: split `range (p * E)` by `n = j + k * E`.
      have hud : IsUniformlyDistributedMod w p := by
        refine ⟨by rw [hper]; exact Nat.mul_pos hp.pos hord_pos, fun x => ?_⟩
        rw [hper]
        set E := orderOf α
        have hrc : residueCount w p (p * E) x = E := by
          dsimp [residueCount]
          have hbij : (Finset.range (p * E)).filter (fun n => w n ≡ x [ZMOD (p : ℕ)]) =
              (Finset.range E).biUnion fun j =>
                ((Finset.range p).filter (fun k => w (j + k * E) ≡ x [ZMOD (p : ℕ)])).image
                  (fun k => j + k * E) := by
            ext n
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_image]
            constructor
            · rintro ⟨hn, hmod⟩
              refine ⟨n % E, Nat.mod_lt n hord_pos, n / E, ?_, ?_⟩
              · have hdiv := Nat.div_add_mod n E
                have hcomm := Nat.mul_comm (n / E) E
                have hlt : n / E * E < p * E := by omega
                exact ⟨Nat.lt_of_mul_lt_mul_right hlt, by
                  rwa [show n % E + n / E * E = n by omega]⟩
              · have hdiv := Nat.div_add_mod n E
                have hcomm := Nat.mul_comm (n / E) E
                omega
            · rintro ⟨j, hj, k, ⟨hk, hmod⟩, rfl⟩
              exact ⟨by nlinarith, hmod⟩
          rw [hbij, Finset.card_biUnion]
          · have hcard1 : ∀ j ∈ Finset.range E,
                (((Finset.range p).filter (fun k => w (j + k * E) ≡ x [ZMOD (p : ℕ)])).image
                  (fun k => j + k * E)).card = 1 := by
              intro j _
              rw [Finset.card_image_of_injective _ (fun k₁ k₂ h => by
                have hmul : k₁ * E = k₂ * E := by omega
                exact Nat.eq_of_mul_eq_mul_right hord_pos hmul)]
              have hE_ne : (E : ZMod p) ≠ 0 := by
                intro hEz
                have hd : p ∣ E := (ZMod.natCast_eq_zero_iff E p).mp hEz
                have h1 : p ∣ 1 := by
                  have := Nat.dvd_gcd hd (dvd_refl p)
                  rwa [hcop_ord_p.gcd_eq_one] at this
                exact hp.not_dvd_one h1
              have hEc_ne : (E : ZMod p) * c ≠ 0 := mul_ne_zero hE_ne hc_ne
              let k0 : ZMod p :=
                ((x : ZMod p) * (α ^ j)⁻¹ - (w 0 : ZMod p) - (j : ZMod p) * c) *
                  ((E : ZMod p) * c)⁻¹
              have huniq : (Finset.range p).filter (fun k => w (j + k * E) ≡ x [ZMOD (p : ℕ)]) =
                  {k0.val} := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
                constructor
                · rintro ⟨hk, hmod⟩
                  have hz : (w (j + k * E) : ZMod p) = (x : ZMod p) :=
                    (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
                  have hαpow : α ^ (j + k * E) = α ^ j := by
                    rw [pow_add, mul_comm k E, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
                  rw [hcf (j + k * E), hαpow] at hz
                  push_cast at hz
                  have hk_eq : (k : ZMod p) = k0 := by
                    dsimp [k0]
                    have h1 : (w 0 : ZMod p) + ((j : ZMod p) + (k : ZMod p) * (E : ZMod p)) * c =
                        (x : ZMod p) * (α ^ j)⁻¹ := by
                      have hαj : α ^ j ≠ 0 := pow_ne_zero j hα_ne
                      calc
                        _ = (α ^ j)⁻¹ * (α ^ j * ((w 0 : ZMod p) +
                              ((j : ZMod p) + (k : ZMod p) * (E : ZMod p)) * c)) := by
                          rw [← mul_assoc, inv_mul_cancel₀ hαj, one_mul]
                        _ = (α ^ j)⁻¹ * (x : ZMod p) := by rw [hz]
                        _ = (x : ZMod p) * (α ^ j)⁻¹ := mul_comm _ _
                    have h2 : (k : ZMod p) * ((E : ZMod p) * c) =
                        (x : ZMod p) * (α ^ j)⁻¹ - (w 0 : ZMod p) - (j : ZMod p) * c := by
                      linear_combination h1
                    calc
                      (k : ZMod p) = (k : ZMod p) * ((E : ZMod p) * c) * ((E : ZMod p) * c)⁻¹ := by
                        rw [mul_assoc, mul_inv_cancel₀ hEc_ne, mul_one]
                      _ = _ := by rw [h2]
                  have hval := congrArg ZMod.val hk_eq
                  simpa [ZMod.val_natCast_of_lt hk] using hval
                · rintro rfl
                  refine ⟨ZMod.val_lt k0, (ZMod.intCast_eq_intCast_iff _ _ p).mp ?_⟩
                  have hαpow : α ^ (j + k0.val * E) = α ^ j := by
                    rw [pow_add, mul_comm k0.val E, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
                  rw [hcf (j + k0.val * E), hαpow]
                  push_cast
                  rw [ZMod.natCast_zmod_val]
                  dsimp [k0]
                  have hαj : α ^ j ≠ 0 := pow_ne_zero j hα_ne
                  field_simp
                  ring
              rw [huniq, Finset.card_singleton]
            rw [Finset.sum_congr rfl hcard1, Finset.sum_const, Finset.card_range, smul_eq_mul,
              mul_one]
          · intro j₁ hj₁ j₂ hj₂ hne
            rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
            rw [Function.onFun, Finset.disjoint_left]
            intro n hn₁ hn₂
            simp only [Finset.mem_image] at hn₁ hn₂
            rcases hn₁ with ⟨k₁, _, rfl⟩
            rcases hn₂ with ⟨k₂, _, heq⟩
            have hmod := congrArg (· % E) heq
            simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₁,
              Nat.mod_eq_of_lt hj₂] at hmod
            exact hne hmod.symm
        rw [hrc]
      have hE_eq : recurrencePeriodMod w p / p = orderOf α := by
        rw [hper, Nat.mul_div_cancel_left _ hp.pos]
      exact ⟨hud, hres, fun _ => ⟨hha, hE_eq⟩, fun h => by omega, by rw [hE_eq]; exact hord_dvd⟩
  have hiff : IsUniformlyDistributedMod w p ↔ (p : ℤ) ∣ a ^ 2 + 4 * b ∧ IsRegularMod w p := by
    constructor
    · intro hud
      have hreg := isRegularMod_of_isUniformlyDistributedMod hw hb hud
      refine ⟨?_, hreg⟩
      by_contra hD
      have hp_dvd_L : p ∣ recurrencePeriodMod w p :=
        ⟨residueCount w p (recurrencePeriodMod w p) 0, (hud.2 0).symm⟩
      by_cases hp2 : p = 2
      · subst hp2
        have ha1 : (a : ZMod 2) = 1 := by
          have ha_odd : ¬ (2 : ℤ) ∣ a := by
            intro ha
            obtain ⟨k, rfl⟩ := ha
            exact hD ⟨2 * k ^ 2 + 2 * b, by ring⟩
          exact zmod2_eq_one_of_ne_zero _
            (fun h => ha_odd ((ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h))
        have hb1 : (b : ZMod 2) = 1 :=
          zmod2_eq_one_of_ne_zero _ (fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp h))
        have hA3 : (compMat (a : ZMod 2) (b : ZMod 2)) ^ 3 = 1 := by
          rw [ha1, hb1]; exact compMat_cube_zmod2_11
        have hper3 : ∀ n, w (n + 3) ≡ w n [ZMOD (2 : ℕ)] := by
          intro n
          rw [← ZMod.intCast_eq_intCast_iff]
          have h := congrFun (compMat_pow_mulVec (u := fun k => (w k : ZMod 2))
            (rec_zmod hw 2) 3 n) 0
          rw [hA3, Matrix.one_mulVec] at h
          simpa using h.symm
        have hL_dvd3 : recurrencePeriodMod w 2 ∣ 3 := recurrencePeriodMod_dvd hud.1 hper3
        have : 2 ∣ 3 := hp_dvd_L.trans hL_dvd3
        omega
      · have hAp : (compMat (a : ZMod p) (b : ZMod p)) ^ (p ^ 2 - 1) = 1 :=
          compMat_pow_prime_sq_sub_one_eq_one hp2 hb hD
        have hper_p2 : ∀ n, w (n + (p ^ 2 - 1)) ≡ w n [ZMOD (p : ℕ)] := by
          intro n
          rw [← ZMod.intCast_eq_intCast_iff]
          have h := congrFun (compMat_pow_mulVec (u := fun k => (w k : ZMod p))
            (rec_zmod hw p) (p ^ 2 - 1) n) 0
          rw [hAp, Matrix.one_mulVec] at h
          simpa using h.symm
        have hL_dvd : recurrencePeriodMod w p ∣ p ^ 2 - 1 := recurrencePeriodMod_dvd hud.1 hper_p2
        have hp_dvd : p ∣ p ^ 2 - 1 := hp_dvd_L.trans hL_dvd
        have h1 : p ∣ 1 := by
          have hp2_ge : 1 ≤ p ^ 2 := by have := hp.two_le; nlinarith
          have h2 : p ∣ p ^ 2 := dvd_pow_self p (by decide)
          have := (Nat.dvd_sub_iff_right hp2_ge h2).mp hp_dvd
          exact this
        exact hp.not_dvd_one h1
    · rintro ⟨hD, hreg⟩
      exact (hmain hD hreg).1
  refine ⟨hiff, fun hud => ?_⟩
  obtain ⟨hD, hreg⟩ := hiff.mp hud
  exact (hmain hD hreg).2

section PrimePowerHelpers

open Matrix

/-- `recurrenceRestrictedPeriodMod` divides any restricted period modulo `p ^ e` (when `p ∤ b`
and `w` is `p`-regular). -/
private lemma recurrenceRestrictedPeriodMod_dvd_of_isRegular {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {p e f : ℕ} [Fact p.Prime]
    (hreg : IsRegularMod w p)
    (hf : ∃ M : (ZMod (p ^ e))ˣ,
      (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))) ^ f = (M : ZMod (p ^ e)) • 1)
    (hpos : 0 < recurrenceRestrictedPeriodMod w (p ^ e)) :
    recurrenceRestrictedPeriodMod w (p ^ e) ∣ f := by
  set h := recurrenceRestrictedPeriodMod w (p ^ e)
  have hne : {k | 0 < k ∧ ∃ M : ℤ, IsCoprime M (p ^ e : ℕ) ∧
      ∀ n : ℕ, w (n + k) ≡ M * w n [ZMOD (p ^ e : ℕ)]}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    dsimp [h, recurrenceRestrictedPeriodMod] at hpos
    simp only [← Nat.cast_pow] at hpos
    rw [hemp] at hpos
    simp at hpos
  have hh_mem := (Nat.sInf_mem hne).2
  obtain ⟨Mh, hAh⟩ :=
    (isRestrictedPeriod_iff_compMat_pow_eq_scalar_of_isRegular hw hreg h).mp hh_mem
  obtain ⟨Mf, hAf⟩ := hf
  let A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)) := compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))
  have hrem : A ^ (f % h) = ((Mf * (Mh ^ (f / h))⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) • 1 := by
    have hdiv : f % h + h * (f / h) = f := by
      have := Nat.div_add_mod f h; linarith
    have h1 : A ^ (f % h) * (A ^ h) ^ (f / h) = (Mf : ZMod (p ^ e)) • 1 := by
      rw [← pow_mul, ← pow_add, hdiv]; exact hAf
    rw [hAh, smul_pow, one_pow] at h1
    have hinv : (((Mh ^ (f / h))⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
        ((Mh : ZMod (p ^ e)) ^ (f / h)) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc
      A ^ (f % h) = (((Mh ^ (f / h))⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) •
          (((Mh : ZMod (p ^ e)) ^ (f / h)) • A ^ (f % h)) := by
        rw [smul_smul, hinv, one_smul]
      _ = (((Mh ^ (f / h))⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) •
          (A ^ (f % h) * (((Mh : ZMod (p ^ e)) ^ (f / h)) • 1)) := by
        rw [Matrix.mul_smul, Matrix.mul_one]
      _ = (((Mh ^ (f / h))⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) • ((Mf : ZMod (p ^ e)) • 1) := by
        rw [h1]
      _ = ((Mf * (Mh ^ (f / h))⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) • 1 := by
        rw [smul_smul, Units.val_mul, mul_comm]
  by_contra hndvd
  have hrem_pos : 0 < f % h := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
  have hle : h ≤ f % h := Nat.sInf_le ⟨hrem_pos,
    (isRestrictedPeriod_iff_compMat_pow_eq_scalar_of_isRegular hw hreg (f % h)).mpr ⟨_, hrem⟩⟩
  exact absurd hle (not_le_of_gt (Nat.mod_lt f hpos))

/-- Entrywise integer matrix congruence modulo `m`. -/
private def MatModEq (m : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ i j, M i j ≡ N i j [ZMOD (m : ℕ)]

/-- Entrywise integer matrix divisibility by `d : ℤ`. -/
private def MatDvd (d : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ i j, d ∣ M i j

private lemma matDvd_add {d : ℤ} {M N : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : MatDvd d M) (hN : MatDvd d N) : MatDvd d (M + N) :=
  fun i j => dvd_add (hM i j) (hN i j)

private lemma matDvd_smul_left {d c : ℤ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : d ∣ c) : MatDvd d (c • M) :=
  fun i j => dvd_mul_of_dvd_left h (M i j)

private lemma matDvd_mul_left {d : ℤ} {M N : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : MatDvd d M) : MatDvd d (M * N) := fun i j => by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (dvd_mul_of_dvd_left (hM i 0) _) (dvd_mul_of_dvd_left (hM i 1) _)

private lemma matDvd_mul_right {d : ℤ} {M N : Matrix (Fin 2) (Fin 2) ℤ}
    (hN : MatDvd d N) : MatDvd d (M * N) := fun i j => by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (dvd_mul_of_dvd_right (hN 0 j) _) (dvd_mul_of_dvd_right (hN 1 j) _)

private lemma matDvd_mul_mul {d₁ d₂ : ℤ} {M N : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : MatDvd d₁ M) (hN : MatDvd d₂ N) : MatDvd (d₁ * d₂) (M * N) := fun i j => by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (mul_dvd_mul (hM i 0) (hN 0 j)) (mul_dvd_mul (hM i 1) (hN 1 j))

private lemma matDvd_sum {ι : Type*} {s : Finset ι} {d : ℤ}
    {f : ι → Matrix (Fin 2) (Fin 2) ℤ} (hf : ∀ x ∈ s, MatDvd d (f x)) :
    MatDvd d (∑ x ∈ s, f x) := fun i j => by
  rw [Matrix.sum_apply]
  exact Finset.dvd_sum (fun x hx => hf x hx i j)

private lemma exists_smul_of_matDvd {d : ℤ} {M : Matrix (Fin 2) (Fin 2) ℤ} (h : MatDvd d M) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℤ, M = d • Q := by
  refine ⟨Matrix.of fun i j => M i j / d, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact (Int.mul_ediv_cancel' (h i j)).symm

/-- Odd-prime matrix lifting step: `(1 + p^k • M)^p = 1 + p^(k+1) • M'` with `M' ≡ M [ZMOD p]`. -/
private lemma matrix_lift_step_odd {p k : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hk : 1 ≤ k)
    (M : Matrix (Fin 2) (Fin 2) ℤ) :
    ∃ M' : Matrix (Fin 2) (Fin 2) ℤ,
      (1 + ((p : ℤ) ^ k) • M) ^ p = 1 + ((p : ℤ) ^ (k + 1)) • M' ∧ MatModEq p M' M := by
  have hp : p.Prime := Fact.out
  have hcomm : Commute (((p : ℤ) ^ k) • M) (1 : Matrix (Fin 2) (Fin 2) ℤ) := Commute.one_right _
  rw [add_comm (1 : Matrix (Fin 2) (Fin 2) ℤ), hcomm.add_pow]
  have hp2 : 2 ≤ p := by omega
  have hsplit : ∑ m ∈ Finset.range (p + 1),
      (((p : ℤ) ^ k) • M) ^ m * 1 ^ (p - m) * (p.choose m : Matrix (Fin 2) (Fin 2) ℤ) =
      1 + ((p : ℤ) ^ (k + 1)) • M +
        ∑ m ∈ Finset.Ico 2 (p + 1),
          (((p : ℤ) ^ k) • M) ^ m * 1 ^ (p - m) * (p.choose m : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p + 1)]
    have h0 : (((p : ℤ) ^ k) • M) ^ 0 * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (p - 0) *
        (p.choose 0 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by simp
    have h1 : (((p : ℤ) ^ k) • M) ^ 1 * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (p - 1) *
        (p.choose 1 : Matrix (Fin 2) (Fin 2) ℤ) = ((p : ℤ) ^ (k + 1)) • M := by
      simp only [pow_one, one_pow, mul_one, Nat.choose_one_right]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.natCast_apply, smul_eq_mul,
          Fin.sum_univ_two, pow_succ, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceEq, ↓reduceIte]; ring)
    rw [h0, h1, add_assoc]
  rw [hsplit]
  have hdvd : MatDvd ((p : ℤ) ^ (k + 2))
      (∑ m ∈ Finset.Ico 2 (p + 1),
        (((p : ℤ) ^ k) • M) ^ m * 1 ^ (p - m) * (p.choose m : Matrix (Fin 2) (Fin 2) ℤ)) := by
    apply matDvd_sum
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hterm : (((p : ℤ) ^ k) • M) ^ m * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (p - m) *
        (p.choose m : Matrix (Fin 2) (Fin 2) ℤ) =
        (((p.choose m : ℤ) * ((p : ℤ) ^ k) ^ m) • (M ^ m)) := by
      rw [smul_pow, one_pow, mul_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.natCast_apply, smul_eq_mul,
          Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceEq, ↓reduceIte]; ring)
    rw [hterm]
    apply matDvd_smul_left
    by_cases hm2 : m = 2
    · subst hm2
      have hch : (p : ℤ) ∣ (p.choose 2 : ℤ) := by
        exact_mod_cast hp.dvd_choose_self (by norm_num) (by omega)
      have hpow : (p : ℤ) ^ (k + 1) ∣ ((p : ℤ) ^ k) ^ 2 := by
        rw [← pow_mul]; exact pow_dvd_pow (p : ℤ) (by omega)
      have := mul_dvd_mul hch hpow
      rwa [show (p : ℤ) * (p : ℤ) ^ (k + 1) = (p : ℤ) ^ (k + 2) by rw [pow_succ']; ring] at this
    · have hm3 : 3 ≤ m := by omega
      have hpow : (p : ℤ) ^ (k + 2) ∣ ((p : ℤ) ^ k) ^ m := by
        rw [← pow_mul]; exact pow_dvd_pow (p : ℤ) (by nlinarith)
      exact dvd_mul_of_dvd_right hpow _
  obtain ⟨Q, hQ⟩ := exists_smul_of_matDvd hdvd
  rw [hQ]
  refine ⟨M + (p : ℤ) • Q, ?_, fun i j => ?_⟩
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Int.modEq_iff_dvd]
    exact ⟨-Q i j, by ring⟩

/-- Prime-2 matrix lifting step: `(1 + 2^k • M)^2 = 1 + 2^(k+1) • M'` with `M' ≡ M [ZMOD 2]`
when `k ≥ 2` or `2 ∣ M ^ 2`. -/
private lemma matrix_lift_step_two {k : ℕ} (hk : 1 ≤ k) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM2 : 2 ≤ k ∨ MatDvd 2 (M ^ 2)) :
    ∃ M' : Matrix (Fin 2) (Fin 2) ℤ,
      (1 + ((2 : ℤ) ^ k) • M) ^ 2 = 1 + ((2 : ℤ) ^ (k + 1)) • M' ∧ MatModEq 2 M' M := by
  have hsq : (1 + ((2 : ℤ) ^ k) • M) ^ 2 =
      1 + ((2 : ℤ) ^ (k + 1)) • M + ((2 : ℤ) ^ (2 * k)) • (M ^ 2) := by
    rw [sq, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, ← sq]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ, two_mul, pow_add]
    ring
  rw [hsq]
  have hdvd : MatDvd ((2 : ℤ) ^ (k + 2)) (((2 : ℤ) ^ (2 * k)) • (M ^ 2)) := by
    rcases hM2 with hk2 | h2
    · exact matDvd_smul_left (pow_dvd_pow (2 : ℤ) (by omega))
    · intro i j
      simp only [Matrix.smul_apply, smul_eq_mul]
      have h1 : (2 : ℤ) ^ (k + 1) ∣ (2 : ℤ) ^ (2 * k) := pow_dvd_pow (2 : ℤ) (by omega)
      have := mul_dvd_mul h1 (h2 i j)
      rwa [show (2 : ℤ) ^ (k + 1) * 2 = (2 : ℤ) ^ (k + 2) by ring] at this
  obtain ⟨Q, hQ⟩ := exists_smul_of_matDvd hdvd
  rw [hQ]
  refine ⟨M + (2 : ℤ) • Q, ?_, fun i j => ?_⟩
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Int.modEq_iff_dvd]
    exact ⟨-Q i j, by ring⟩

/-- Iterated matrix lifting from `k = 1` to all `k ≥ 1`. -/
private lemma matrix_lift_iter {p : ℕ} [Fact p.Prime] {B N : Matrix (Fin 2) (Fin 2) ℤ} {c : ℤ}
    (h1 : ∃ M₁ : Matrix (Fin 2) (Fin 2) ℤ,
      B ^ p = 1 + (p : ℤ) • M₁ ∧ MatModEq p M₁ (c • N) ∧ (p = 2 → MatDvd 2 (M₁ ^ 2))) :
    ∀ k : ℕ, 1 ≤ k → ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      B ^ (p ^ k) = 1 + ((p : ℤ) ^ k) • M ∧ MatModEq p M (c • N) := by
  have hp : p.Prime := Fact.out
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨M₁, hB1, hmod1, _⟩ := h1
      exact ⟨M₁, by simpa using hB1, hmod1⟩
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨Mk, hBk, hmodk⟩ := ih hk1
      rw [pow_succ, pow_mul, hBk]
      by_cases hp2 : p = 2
      · subst hp2
        have hstep : 2 ≤ k ∨ MatDvd 2 (Mk ^ 2) := by
          by_cases hk2 : 2 ≤ k
          · exact Or.inl hk2
          · have hk_eq : k = 1 := by omega
            subst hk_eq
            obtain ⟨M₁, hB1, _, hM1_sq⟩ := h1
            have hM_eq : Mk = M₁ := by
              rw [pow_one] at hBk
              have hBk' : B ^ 2 = 1 + (2 : ℤ) • Mk := by
                simpa only [pow_one, Nat.cast_ofNat] using hBk
              have hEq : (1 : Matrix (Fin 2) (Fin 2) ℤ) + (2 : ℤ) • Mk =
                  1 + (2 : ℤ) • M₁ := by
                rw [← hBk', hB1]; simp only [Nat.cast_ofNat]
              ext i j
              have hij := congrFun (congrFun hEq i) j
              simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
              linarith
            exact Or.inr (hM_eq ▸ hM1_sq rfl)
        obtain ⟨M', hB', hmod'⟩ := matrix_lift_step_two hk1 Mk hstep
        exact ⟨M', hB', fun i j => (hmod' i j).trans (hmodk i j)⟩
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        obtain ⟨M', hB', hmod'⟩ := matrix_lift_step_odd (p := p) hp3 hk1 Mk
        exact ⟨M', hB', fun i j => (hmod' i j).trans (hmodk i j)⟩

/-- From matrix lifting `B ^ (p^k) = 1 + p^k • M_k` with `M_k ≡ c • (B - 1) [ZMOD p]` (`p ∤ c`),
the recurrence `y` with companion matrix `B` is periodic of period `p^e` and bijective on
`Finset.range (p^e) → ZMod (p^e)` for every `e ≥ 1`. -/
private lemma bijection_of_matrix_lift {p : ℕ} [Fact p.Prime] {A' B' : ℤ} {y : ℕ → ℤ}
    (hy : ∀ n, y (n + 2) = A' * y (n + 1) + B' * y n)
    (hA' : A' ≡ 2 [ZMOD (p : ℕ)]) (hB' : B' ≡ -1 [ZMOD (p : ℕ)])
    (hdiff : ¬ (p : ℤ) ∣ y 1 - y 0) {c : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    (hlift : ∀ k : ℕ, 1 ≤ k → ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      (compMat A' B') ^ (p ^ k) = 1 + ((p : ℤ) ^ k) • M ∧
        MatModEq p M (c • (compMat A' B' - 1))) :
    ∀ e : ℕ, 1 ≤ e →
      (∀ n : ℕ, y (n + p ^ e) ≡ y n [ZMOD (p ^ e : ℕ)]) ∧
      (∀ x : ℤ, residueCount y (p ^ e) (p ^ e) x = 1) := by
  have hp : p.Prime := Fact.out
  have hlin_p : ∀ n : ℕ, y n ≡ y 0 + n * (y 1 - y 0) [ZMOD (p : ℕ)] := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp [Int.ModEq.refl]
    | one => simp [Int.ModEq.refl]
    | more n ih0 ih1 =>
      rw [← ZMod.intCast_eq_intCast_iff] at ih0 ih1 hA' hB' ⊢
      rw [rec_zmod hy p n, hA', hB', ih1, ih0]
      push_cast; ring
  have hper_all : ∀ e : ℕ, 1 ≤ e → ∀ n : ℕ, y (n + p ^ e) ≡ y n [ZMOD (p ^ e : ℕ)] := by
    intro e he n
    obtain ⟨M, hB, _⟩ := hlift e he
    have hvec := congrFun (compMat_pow_mulVec hy (p ^ e) n) 0
    rw [hB, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hvec
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hvec
    rw [← hvec, Int.modEq_iff_dvd]
    exact ⟨-(M *ᵥ ![y n, y (n + 1)]) 0, by push_cast; ring⟩
  have hinj : ∀ e : ℕ, 1 ≤ e →
      ∀ n₁ n₂ : ℕ, n₁ < p ^ e → n₂ < p ^ e →
        y n₁ ≡ y n₂ [ZMOD (p ^ e : ℕ)] → n₁ = n₂ := by
    intro e he
    induction e with
    | zero => omega
    | succ e ih =>
      by_cases he0 : e = 0
      · subst he0
        intro n₁ n₂ hn₁ hn₂ hmod
        rw [pow_one] at hn₁ hn₂ hmod
        have h1 := (hlin_p n₁).symm.trans (hmod.trans (hlin_p n₂))
        rw [← ZMod.intCast_eq_intCast_iff] at h1
        have hdiff_ne : ((y 1 - y 0 : ℤ) : ZMod p) ≠ 0 :=
          fun h0 => hdiff ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
        have hsub : ((n₁ : ZMod p) - (n₂ : ZMod p)) * ((y 1 - y 0 : ℤ) : ZMod p) = 0 := by
          push_cast at h1 ⊢; linear_combination h1
        have heq : (n₁ : ZMod p) = (n₂ : ZMod p) :=
          sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hdiff_ne)
        have hval := congrArg ZMod.val heq
        simpa [ZMod.val_natCast_of_lt hn₁, ZMod.val_natCast_of_lt hn₂] using hval
      · have he1 : 1 ≤ e := by omega
        intro n₁ n₂ hn₁ hn₂ hmod
        have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
        let r₁ := n₁ % p ^ e
        let j₁ := n₁ / p ^ e
        let r₂ := n₂ % p ^ e
        let j₂ := n₂ / p ^ e
        have hr₁ : r₁ < p ^ e := Nat.mod_lt n₁ hpe_pos
        have hr₂ : r₂ < p ^ e := Nat.mod_lt n₂ hpe_pos
        have hn₁_eq : r₁ + j₁ * p ^ e = n₁ := by
          dsimp [r₁, j₁]; rw [mul_comm, add_comm]; exact Nat.div_add_mod n₁ (p ^ e)
        have hn₂_eq : r₂ + j₂ * p ^ e = n₂ := by
          dsimp [r₂, j₂]; rw [mul_comm, add_comm]; exact Nat.div_add_mod n₂ (p ^ e)
        have hj₁ : j₁ < p := by
          have h1 : j₁ * p ^ e < p * p ^ e := by
            rw [pow_succ'] at hn₁; exact lt_of_le_of_lt (Nat.le_add_left _ r₁) (hn₁_eq.symm ▸ hn₁)
          exact Nat.lt_of_mul_lt_mul_right h1
        have hj₂ : j₂ < p := by
          have h1 : j₂ * p ^ e < p * p ^ e := by
            rw [pow_succ'] at hn₂; exact lt_of_le_of_lt (Nat.le_add_left _ r₂) (hn₂_eq.symm ▸ hn₂)
          exact Nat.lt_of_mul_lt_mul_right h1
        have hper_mul : ∀ q r, y (r + q * p ^ e) ≡ y r [ZMOD (p ^ e : ℕ)] := by
          intro q
          induction q with
          | zero => intro r; simp [Int.ModEq.refl]
          | succ q ihq =>
            intro r
            rw [show r + (q + 1) * p ^ e = (r + q * p ^ e) + p ^ e by ring]
            exact (hper_all e he1 _).trans (ihq r)
        have hr_eq : r₁ = r₂ := by
          apply ih he1 r₁ r₂ hr₁ hr₂
          have hmod_e : y n₁ ≡ y n₂ [ZMOD (p ^ e : ℕ)] :=
            hmod.of_dvd (by exact_mod_cast pow_dvd_pow p (Nat.le_succ e))
          have h1 : y n₁ ≡ y r₁ [ZMOD (p ^ e : ℕ)] := by
            rw [← hn₁_eq]; exact hper_mul j₁ r₁
          have h2 : y n₂ ≡ y r₂ [ZMOD (p ^ e : ℕ)] := by
            rw [← hn₂_eq]; exact hper_mul j₂ r₂
          exact h1.symm.trans (hmod_e.trans h2)
        -- Now compute `y (r₁ + j * p^e)` mod `p^(e+1)`.
        obtain ⟨Me, hBe, hMe_mod⟩ := hlift e he1
        have hpow_j : ∀ j : ℕ, ∃ Q : Matrix (Fin 2) (Fin 2) ℤ,
            (compMat A' B') ^ (j * p ^ e) =
              1 + ((j : ℤ) * (p : ℤ) ^ e) • Me + ((p : ℤ) ^ (e + 1)) • Q := by
          intro j
          induction j with
          | zero => refine ⟨0, by simp⟩
          | succ j ihj =>
            obtain ⟨Qj, hQj⟩ := ihj
            rw [show (j + 1) * p ^ e = j * p ^ e + p ^ e by ring, pow_add, hQj, hBe]
            have hrem : (1 + ((j : ℤ) * (p : ℤ) ^ e) • Me + ((p : ℤ) ^ (e + 1)) • Qj) *
                (1 + ((p : ℤ) ^ e) • Me) =
                1 + (((j + 1 : ℕ) : ℤ) * (p : ℤ) ^ e) • Me +
                  (((p : ℤ) ^ (e + 1)) • (Qj + ((p : ℤ) ^ e) • (Qj * Me)) +
                    ((j : ℤ) * (p : ℤ) ^ (2 * e)) • (Me * Me)) := by
              push_cast
              simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
                Matrix.mul_smul]
              ext i j'
              simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ, pow_mul]
              ring
            rw [hrem]
            have hdvd2 : MatDvd ((p : ℤ) ^ (e + 1))
                (((p : ℤ) ^ (e + 1)) • (Qj + ((p : ℤ) ^ e) • (Qj * Me)) +
                  ((j : ℤ) * (p : ℤ) ^ (2 * e)) • (Me * Me)) :=
              matDvd_add (matDvd_smul_left (dvd_refl _))
                (matDvd_smul_left (dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) (by omega)) _))
            obtain ⟨Q', hQ'⟩ := exists_smul_of_matDvd hdvd2
            exact ⟨Q', by rw [hQ']⟩
        have hy_step : ∀ j : ℕ,
            y (r₁ + j * p ^ e) ≡
              y r₁ + (j : ℤ) * (p : ℤ) ^ e * (Me 0 0 * y r₁ + Me 0 1 * y (r₁ + 1))
                [ZMOD (p ^ (e + 1) : ℕ)] := by
          intro j
          obtain ⟨Qj, hQj⟩ := hpow_j j
          have hvec := congrFun (compMat_pow_mulVec hy (j * p ^ e) r₁) 0
          rw [hQj, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
            Matrix.smul_mulVec, Matrix.smul_mulVec] at hvec
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hvec
          rw [← hvec, Int.modEq_iff_dvd]
          refine ⟨-(Qj 0 0 * y r₁ + Qj 0 1 * y (r₁ + 1)), ?_⟩
          push_cast; ring
        have hstep1 := hy_step j₁
        have hstep2 := hy_step j₂
        rw [hn₁_eq] at hstep1
        rw [hr_eq, hn₂_eq] at hstep2
        rw [← hr_eq] at hstep2
        have hcomb := hstep1.symm.trans (hmod.trans hstep2)
        rw [Int.modEq_iff_dvd] at hcomb
        obtain ⟨t, ht⟩ := hcomb
        have hpeZ_ne : ((p : ℤ) ^ e) ≠ 0 := pow_ne_zero e (by exact_mod_cast hp.ne_zero)
        have hdiv_pe : ((j₂ : ℤ) - (j₁ : ℤ)) * (Me 0 0 * y r₁ + Me 0 1 * y (r₁ + 1)) =
            (p : ℤ) * t := by
          have h1 : (p : ℤ) ^ e *
              (((j₂ : ℤ) - (j₁ : ℤ)) * (Me 0 0 * y r₁ + Me 0 1 * y (r₁ + 1))) =
              (p : ℤ) ^ e * ((p : ℤ) * t) := by
            have ht' : y r₁ + (j₂ : ℤ) * (p : ℤ) ^ e * (Me 0 0 * y r₁ + Me 0 1 * y (r₁ + 1)) -
                (y r₁ + (j₁ : ℤ) * (p : ℤ) ^ e * (Me 0 0 * y r₁ + Me 0 1 * y (r₁ + 1))) =
                (p : ℤ) ^ (e + 1) * t := by push_cast at ht; exact ht
            rw [pow_succ] at ht'
            linear_combination ht'
          exact mul_left_cancel₀ hpeZ_ne h1
        have hp_dvd_prod : (p : ℤ) ∣
            ((j₂ : ℤ) - (j₁ : ℤ)) * (Me 0 0 * y r₁ + Me 0 1 * y (r₁ + 1)) := ⟨t, hdiv_pe⟩
        have hcoeff_mod : Me 0 0 * y r₁ + Me 0 1 * y (r₁ + 1) ≡
            c * (y 1 - y 0) [ZMOD (p : ℕ)] := by
          have h00 : Me 0 0 ≡ -c [ZMOD (p : ℕ)] := by
            simpa [compMat] using hMe_mod 0 0
          have h01 : Me 0 1 ≡ c [ZMOD (p : ℕ)] := by
            simpa [compMat] using hMe_mod 0 1
          have hyr1 : y (r₁ + 1) - y r₁ ≡ y 1 - y 0 [ZMOD (p : ℕ)] := by
            rw [← ZMod.intCast_eq_intCast_iff]
            have h1 := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hlin_p (r₁ + 1))
            have h0 := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hlin_p r₁)
            push_cast at h1 h0 ⊢; linear_combination h1 - h0
          rw [← ZMod.intCast_eq_intCast_iff] at h00 h01 hyr1 ⊢
          push_cast at h00 h01 hyr1 ⊢
          linear_combination y r₁ * h00 + y (r₁ + 1) * h01 + c * hyr1
        have hcoeff_ndvd : ¬ (p : ℤ) ∣ Me 0 0 * y r₁ + Me 0 1 * y (r₁ + 1) := by
          intro hd
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
          have hm := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hcoeff_mod
          rw [h0] at hm
          have hd2 : (p : ℤ) ∣ c * (y 1 - y 0) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hm.symm
          have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
          rcases hpZ.dvd_or_dvd hd2 with hc' | hd'
          · exact hc hc'
          · exact hdiff hd'
        have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
        have hp_dvd_j : (p : ℤ) ∣ (j₂ : ℤ) - (j₁ : ℤ) :=
          (hpZ.dvd_or_dvd hp_dvd_prod).resolve_right hcoeff_ndvd
        have hj_eq : j₁ = j₂ := by
          have hjeq : (j₁ : ZMod p) = (j₂ : ZMod p) := by
            rw [← sub_eq_zero]
            have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((j₂ : ℤ) - (j₁ : ℤ)) p).mpr hp_dvd_j
            push_cast at this; linear_combination -this
          have hval := congrArg ZMod.val hjeq
          simpa [ZMod.val_natCast_of_lt hj₁, ZMod.val_natCast_of_lt hj₂] using hval
        rw [← hn₁_eq, ← hn₂_eq, hr_eq, hj_eq]
  intro e he
  refine ⟨hper_all e he, fun x => ?_⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hinjOn : Set.InjOn (fun n : ℕ => (y n : ZMod (p ^ e))) (Finset.range (p ^ e)) := by
    intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hn₁ hn₂
    exact hinj e he n₁ n₂ hn₁ hn₂ ((ZMod.intCast_eq_intCast_iff _ _ (p ^ e)).mp heq)
  have himg_eq :
      (Finset.range (p ^ e)).image (fun n : ℕ => (y n : ZMod (p ^ e))) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinjOn, Finset.card_range, ZMod.card]
  have hx_mem : (x : ZMod (p ^ e)) ∈
      (Finset.range (p ^ e)).image (fun n : ℕ => (y n : ZMod (p ^ e))) := by
    rw [himg_eq]; exact Finset.mem_univ _
  obtain ⟨n0, hn0_mem, hn0_eq⟩ := Finset.mem_image.mp hx_mem
  have huniq : (Finset.range (p ^ e)).filter (fun n => y n ≡ x [ZMOD (p ^ e : ℕ)]) = {n0} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hmod⟩
      have h1 : (y n : ZMod (p ^ e)) = (y n0 : ZMod (p ^ e)) :=
        ((ZMod.intCast_eq_intCast_iff _ _ (p ^ e)).mpr hmod).trans hn0_eq.symm
      exact hinjOn hn hn0_mem h1
    · rintro rfl
      exact ⟨hn0_mem, (ZMod.intCast_eq_intCast_iff _ _ (p ^ e)).mp hn0_eq⟩
  rw [residueCount, huniq, Finset.card_singleton]

/-- Power formula for `2 • A = a • 1 + T` (`T ^ 2 = D • 1`) at prime powers `p ^ k` (`p` odd,
`p ∣ D`, `p ∤ a`, and either `5 ≤ p` or `¬ D ≡ 6 [ZMOD 9]`). -/
private lemma two_smul_compMat_prime_pow {a b : ℤ} {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (ha : ¬ (p : ℤ) ∣ a) (hD : (p : ℤ) ∣ a ^ 2 + 4 * b)
    (hD9 : 5 ≤ p ∨ ¬ a ^ 2 + 4 * b ≡ 6 [ZMOD (9 : ℕ)]) :
    let A : Matrix (Fin 2) (Fin 2) ℤ := compMat a b
    let T : Matrix (Fin 2) (Fin 2) ℤ := 2 • A - a • 1
    ∀ k : ℕ, 1 ≤ k →
      ∃ c d : ℤ, ¬ (p : ℤ) ∣ c ∧ (p : ℤ) ^ k ∣ d ∧ ¬ (p : ℤ) ^ (k + 1) ∣ d ∧
        (2 • A) ^ (p ^ k) = c • 1 + d • T := by
  have hp : p.Prime := Fact.out
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  let A : Matrix (Fin 2) (Fin 2) ℤ := compMat a b
  let T : Matrix (Fin 2) (Fin 2) ℤ := 2 • A - a • 1
  set D : ℤ := a ^ 2 + 4 * b
  have hT2 : T ^ 2 = D • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    dsimp [T, D]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [sq, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.sum_univ_two, A, compMat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceEq, ↓reduceIte]; ring)
  have hTpow : ∀ m : ℕ,
      T ^ (2 * m) = (D ^ m) • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      T ^ (2 * m + 1) = (D ^ m) • T := by
    intro m
    have hev : T ^ (2 * m) = (D ^ m) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [pow_mul, hT2, smul_pow, one_pow]
    exact ⟨hev, by rw [pow_succ, hev, Matrix.smul_mul, Matrix.one_mul]⟩
  have hsum_even_odd : ∀ (n : ℕ) (f : ℕ → Matrix (Fin 2) (Fin 2) ℤ),
      ∑ i ∈ Finset.range (2 * n), f i = ∑ m ∈ Finset.range n, (f (2 * m) + f (2 * m + 1)) := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, add_assoc]
  -- Binomial expansion of `(c • 1 + d • T) ^ p` into `c' • 1 + d' • T`.
  have hstep_gen : ∀ c d : ℤ,
      (c • (1 : Matrix (Fin 2) (Fin 2) ℤ) + d • T) ^ p =
        (∑ m ∈ Finset.range ((p + 1) / 2),
            (p.choose (2 * m) : ℤ) * c ^ (p - 2 * m) * d ^ (2 * m) * D ^ m) • 1 +
        (∑ m ∈ Finset.range ((p + 1) / 2),
            (p.choose (2 * m + 1) : ℤ) * c ^ (p - (2 * m + 1)) * d ^ (2 * m + 1) * D ^ m) • T := by
    intro c d
    have hcomm : Commute (d • T) (c • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
      rw [Commute, SemiconjBy]; ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]; ring)
    rw [add_comm (c • (1 : Matrix (Fin 2) (Fin 2) ℤ)), hcomm.add_pow]
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hcard : p + 1 = 2 * ((p + 1) / 2) := by omega
    conv_lhs => rw [hcard, hsum_even_odd]
    rw [Finset.sum_add_distrib, Finset.sum_smul, Finset.sum_smul]
    congr 1
    · apply Finset.sum_congr rfl
      intro m _
      rw [smul_pow, smul_pow, one_pow, (hTpow m).1]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.natCast_apply,
          smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceEq, ↓reduceIte]; ring)
    · apply Finset.sum_congr rfl
      intro m _
      rw [smul_pow, smul_pow, one_pow, (hTpow m).2]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.natCast_apply,
          smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceEq, ↓reduceIte]; ring)
  have hbase : ∃ c d : ℤ, ¬ (p : ℤ) ∣ c ∧ (p : ℤ) ∣ d ∧ ¬ (p : ℤ) ^ 2 ∣ d ∧
      (2 • A) ^ p = c • 1 + d • T := by
    have h2A : 2 • A = a • (1 : Matrix (Fin 2) (Fin 2) ℤ) + (1 : ℤ) • T := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, T, smul_eq_mul]
      ring
    rw [h2A, hstep_gen a 1]
    set c1 := ∑ m ∈ Finset.range ((p + 1) / 2),
      (p.choose (2 * m) : ℤ) * a ^ (p - 2 * m) * (1 : ℤ) ^ (2 * m) * D ^ m
    set d1 := ∑ m ∈ Finset.range ((p + 1) / 2),
      (p.choose (2 * m + 1) : ℤ) * a ^ (p - (2 * m + 1)) * (1 : ℤ) ^ (2 * m + 1) * D ^ m
    have hc1 : ¬ (p : ℤ) ∣ c1 := by
      have hmod : c1 ≡ a ^ p [ZMOD (p : ℕ)] := by
        dsimp [c1]
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < (p + 1) / 2)]
        have h0 : (p.choose (2 * 0) : ℤ) * a ^ (p - 2 * 0) * (1 : ℤ) ^ (2 * 0) * D ^ 0 = a ^ p := by
          simp
        rw [h0, Int.modEq_iff_dvd]
        refine ⟨-(∑ m ∈ Finset.Ico 1 ((p + 1) / 2),
            (p.choose (2 * m) : ℤ) * a ^ (p - 2 * m) * (1 : ℤ) ^ (2 * m) * D ^ m) / (p : ℤ), ?_⟩
        have hsum_dvd : (p : ℤ) ∣ ∑ m ∈ Finset.Ico 1 ((p + 1) / 2),
            (p.choose (2 * m) : ℤ) * a ^ (p - 2 * m) * (1 : ℤ) ^ (2 * m) * D ^ m := by
          apply Finset.dvd_sum
          intro m hm
          rw [Finset.mem_Ico] at hm
          exact dvd_mul_of_dvd_right (dvd_pow hD (by omega)) _
        have hcancel := Int.mul_ediv_cancel' (dvd_neg.mpr hsum_dvd)
        linarith
      intro hd
      have hpa : (p : ℤ) ∣ a ^ p := by
        have h1 := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
        rw [(ZMod.intCast_zmod_eq_zero_iff_dvd c1 p).mpr hd] at h1
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h1.symm
      exact ha (hpZ.dvd_of_dvd_pow hpa)
    have hd1_p : (p : ℤ) ∣ d1 := by
      dsimp [d1]
      apply Finset.dvd_sum
      intro m hm
      rw [Finset.mem_range] at hm
      by_cases hm0 : m = 0
      · subst hm0; simp
      · exact dvd_mul_of_dvd_right (dvd_pow hD hm0) _
    have hd1_p2 : ¬ (p : ℤ) ^ 2 ∣ d1 := by
      rcases hD9 with hp5 | hD9'
      · have hmod : d1 ≡ (p : ℤ) * a ^ (p - 1) [ZMOD (p ^ 2 : ℕ)] := by
          dsimp [d1]
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < (p + 1) / 2)]
          have h0 : (p.choose (2 * 0 + 1) : ℤ) * a ^ (p - (2 * 0 + 1)) *
              (1 : ℤ) ^ (2 * 0 + 1) * D ^ 0 = (p : ℤ) * a ^ (p - 1) := by simp
          rw [h0, Int.modEq_iff_dvd]
          have hsum_dvd : (p : ℤ) ^ 2 ∣ ∑ m ∈ Finset.Ico 1 ((p + 1) / 2),
              (p.choose (2 * m + 1) : ℤ) * a ^ (p - (2 * m + 1)) *
                (1 : ℤ) ^ (2 * m + 1) * D ^ m := by
            apply Finset.dvd_sum
            intro m hm
            rw [Finset.mem_Ico] at hm
            by_cases hlast : 2 * m + 1 = p
            · have hm2 : 2 ≤ m := by omega
              have hD2 : (p : ℤ) ^ 2 ∣ D ^ m :=
                (pow_dvd_pow (p : ℤ) hm2).trans (pow_dvd_pow_of_dvd hD m)
              exact dvd_mul_of_dvd_right hD2 _
            · have hlt : 2 * m + 1 < p := by omega
              have hch : (p : ℤ) ∣ (p.choose (2 * m + 1) : ℤ) := by
                exact_mod_cast hp.dvd_choose_self (by omega) hlt
              have hDm : (p : ℤ) ∣ D ^ m := dvd_pow hD (by omega)
              have hmul := mul_dvd_mul hch hDm
              rw [← sq] at hmul
              exact (show (p : ℤ) ^ 2 ∣ ((p.choose (2 * m + 1) : ℤ) * D ^ m) *
                  (a ^ (p - (2 * m + 1)) * (1 : ℤ) ^ (2 * m + 1)) from
                  dvd_mul_of_dvd_left hmul _).trans (by
                refine ⟨1, by ring⟩)
          have hcancel := Int.mul_ediv_cancel' (dvd_neg.mpr hsum_dvd)
          refine ⟨-(∑ m ∈ Finset.Ico 1 ((p + 1) / 2),
              (p.choose (2 * m + 1) : ℤ) * a ^ (p - (2 * m + 1)) *
                (1 : ℤ) ^ (2 * m + 1) * D ^ m) / (p : ℤ) ^ 2, ?_⟩
          push_cast; linarith
        intro hd2
        have hpa : (p : ℤ) ^ 2 ∣ (p : ℤ) * a ^ (p - 1) := by
          have h1 := Int.modEq_iff_dvd.mp hmod
          have h2 : (p : ℤ) ^ 2 ∣ (p : ℤ) * a ^ (p - 1) - d1 := by push_cast at h1; exact h1
          have := dvd_add h2 hd2
          simpa using this
        have hpa' : (p : ℤ) ∣ a ^ (p - 1) := by
          obtain ⟨q, hq⟩ := hpa
          refine ⟨q, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) ?_⟩
          linear_combination hq
        exact ha (hpZ.dvd_of_dvd_pow hpa')
      · by_cases hp3_eq : p = 3
        · subst hp3_eq
          have hd1_eq : d1 = 3 * a ^ 2 + D := by
            dsimp [d1]
            rw [Finset.sum_range_succ, Finset.sum_range_one]
            norm_num
          rw [hd1_eq]
          intro hd9
          have ha2 : a ^ 2 ≡ 1 [ZMOD (3 : ℕ)] := by
            have ha' : (a : ZMod 3) ≠ 0 :=
              fun h0 => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h0)
            exact (ZMod.intCast_eq_intCast_iff (a ^ 2) 1 3).mp (by
              simpa using zmod3_sq_eq_one_of_ne_zero (a : ZMod 3) ha')
          obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp ha2.symm
          obtain ⟨r, hr⟩ := hd9
          apply hD9'
          rw [Int.modEq_iff_dvd]
          have hq' : a ^ 2 - 1 = 3 * q := by push_cast at hq; exact hq
          have hr' : 3 * a ^ 2 + D = 9 * r := by ring_nf at hr; linarith
          exact ⟨1 - r + q, by push_cast; linarith⟩
        · have hp5 : 5 ≤ p := by
            have hne4 : p ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
            omega
          have hmod : d1 ≡ (p : ℤ) * a ^ (p - 1) [ZMOD (p ^ 2 : ℕ)] := by
            dsimp [d1]
            rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < (p + 1) / 2)]
            have h0 : (p.choose (2 * 0 + 1) : ℤ) * a ^ (p - (2 * 0 + 1)) *
                (1 : ℤ) ^ (2 * 0 + 1) * D ^ 0 = (p : ℤ) * a ^ (p - 1) := by simp
            rw [h0, Int.modEq_iff_dvd]
            have hsum_dvd : (p : ℤ) ^ 2 ∣ ∑ m ∈ Finset.Ico 1 ((p + 1) / 2),
                (p.choose (2 * m + 1) : ℤ) * a ^ (p - (2 * m + 1)) *
                  (1 : ℤ) ^ (2 * m + 1) * D ^ m := by
              apply Finset.dvd_sum
              intro m hm
              rw [Finset.mem_Ico] at hm
              by_cases hlast : 2 * m + 1 = p
              · have hm2 : 2 ≤ m := by omega
                have hD2 : (p : ℤ) ^ 2 ∣ D ^ m :=
                  (pow_dvd_pow (p : ℤ) hm2).trans (pow_dvd_pow_of_dvd hD m)
                exact dvd_mul_of_dvd_right hD2 _
              · have hlt : 2 * m + 1 < p := by omega
                have hch : (p : ℤ) ∣ (p.choose (2 * m + 1) : ℤ) := by
                  exact_mod_cast hp.dvd_choose_self (by omega) hlt
                have hDm : (p : ℤ) ∣ D ^ m := dvd_pow hD (by omega)
                have hmul := mul_dvd_mul hch hDm
                rw [← sq] at hmul
                exact (show (p : ℤ) ^ 2 ∣ ((p.choose (2 * m + 1) : ℤ) * D ^ m) *
                    (a ^ (p - (2 * m + 1)) * (1 : ℤ) ^ (2 * m + 1)) from
                    dvd_mul_of_dvd_left hmul _).trans ⟨1, by ring⟩
            have hcancel := Int.mul_ediv_cancel' (dvd_neg.mpr hsum_dvd)
            refine ⟨-(∑ m ∈ Finset.Ico 1 ((p + 1) / 2),
                (p.choose (2 * m + 1) : ℤ) * a ^ (p - (2 * m + 1)) *
                  (1 : ℤ) ^ (2 * m + 1) * D ^ m) / (p : ℤ) ^ 2, ?_⟩
            push_cast; linarith
          intro hd2
          have hpa : (p : ℤ) ^ 2 ∣ (p : ℤ) * a ^ (p - 1) := by
            have h1 := Int.modEq_iff_dvd.mp hmod
            have h2 : (p : ℤ) ^ 2 ∣ (p : ℤ) * a ^ (p - 1) - d1 := by push_cast at h1; exact h1
            simpa using dvd_add h2 hd2
          have hpa' : (p : ℤ) ∣ a ^ (p - 1) := by
            obtain ⟨q, hq⟩ := hpa
            refine ⟨q, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) ?_⟩
            linear_combination hq
          exact ha (hpZ.dvd_of_dvd_pow hpa')
    exact ⟨c1, d1, hc1, hd1_p, hd1_p2, rfl⟩
  dsimp only
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨c, d, hc, hd1, hd2, heq⟩ := hbase
      exact ⟨c, d, hc, by rw [pow_one]; exact hd1, hd2, by rw [pow_one]; exact heq⟩
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨ck, dk, hck, hdk1, hdk2, heqk⟩ := ih hk1
      have hstep_pow : (2 • A) ^ (p ^ (k + 1)) =
          (ck • (1 : Matrix (Fin 2) (Fin 2) ℤ) + dk • T) ^ p := by
        rw [pow_succ, pow_mul, heqk]
      rw [hstep_pow, hstep_gen ck dk]
      set ck' := ∑ m ∈ Finset.range ((p + 1) / 2),
        (p.choose (2 * m) : ℤ) * ck ^ (p - 2 * m) * dk ^ (2 * m) * D ^ m
      set dk' := ∑ m ∈ Finset.range ((p + 1) / 2),
        (p.choose (2 * m + 1) : ℤ) * ck ^ (p - (2 * m + 1)) * dk ^ (2 * m + 1) * D ^ m
      have hck' : ¬ (p : ℤ) ∣ ck' := by
        have hmod : ck' ≡ ck ^ p [ZMOD (p : ℕ)] := by
          dsimp [ck']
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < (p + 1) / 2)]
          have h0 : (p.choose (2 * 0) : ℤ) * ck ^ (p - 2 * 0) * dk ^ (2 * 0) * D ^ 0 = ck ^ p := by
            simp
          rw [h0, Int.modEq_iff_dvd]
          have hsum_dvd : (p : ℤ) ∣ ∑ m ∈ Finset.Ico 1 ((p + 1) / 2),
              (p.choose (2 * m) : ℤ) * ck ^ (p - 2 * m) * dk ^ (2 * m) * D ^ m := by
            apply Finset.dvd_sum
            intro m hm
            rw [Finset.mem_Ico] at hm
            exact dvd_mul_of_dvd_right (dvd_pow hD (by omega)) _
          have hcancel := Int.mul_ediv_cancel' (dvd_neg.mpr hsum_dvd)
          refine ⟨-(∑ m ∈ Finset.Ico 1 ((p + 1) / 2),
              (p.choose (2 * m) : ℤ) * ck ^ (p - 2 * m) * dk ^ (2 * m) * D ^ m) / (p : ℤ), ?_⟩
          linarith
        intro hd
        have hpc : (p : ℤ) ∣ ck ^ p := by
          have h1 := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
          rw [(ZMod.intCast_zmod_eq_zero_iff_dvd ck' p).mpr hd] at h1
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h1.symm
        exact hck (hpZ.dvd_of_dvd_pow hpc)
      have hdk'_mod : dk' ≡ (p : ℤ) * ck ^ (p - 1) * dk [ZMOD (p ^ (k + 2) : ℕ)] := by
        dsimp [dk']
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < (p + 1) / 2)]
        have h0 : (p.choose (2 * 0 + 1) : ℤ) * ck ^ (p - (2 * 0 + 1)) *
            dk ^ (2 * 0 + 1) * D ^ 0 = (p : ℤ) * ck ^ (p - 1) * dk := by simp
        rw [h0, Int.modEq_iff_dvd]
        have hsum_dvd : (p : ℤ) ^ (k + 2) ∣ ∑ m ∈ Finset.Ico 1 ((p + 1) / 2),
            (p.choose (2 * m + 1) : ℤ) * ck ^ (p - (2 * m + 1)) * dk ^ (2 * m + 1) * D ^ m := by
          apply Finset.dvd_sum
          intro m hm
          rw [Finset.mem_Ico] at hm
          have hpow1 : (p : ℤ) ^ (k + 2) ∣ dk ^ (2 * m + 1) := by
            have h1 : (p : ℤ) ^ (k * (2 * m + 1)) ∣ dk ^ (2 * m + 1) := by
              rw [pow_mul]; exact pow_dvd_pow_of_dvd hdk1 (2 * m + 1)
            exact (pow_dvd_pow (p : ℤ) (by nlinarith)).trans h1
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow1 _) _
        have hcancel := Int.mul_ediv_cancel' (dvd_neg.mpr hsum_dvd)
        refine ⟨-(∑ m ∈ Finset.Ico 1 ((p + 1) / 2),
            (p.choose (2 * m + 1) : ℤ) * ck ^ (p - (2 * m + 1)) * dk ^ (2 * m + 1) * D ^ m) /
            (p : ℤ) ^ (k + 2), ?_⟩
        push_cast; linarith
      have hdk'1 : (p : ℤ) ^ (k + 1) ∣ dk' := by
        have h1 : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) * ck ^ (p - 1) * dk := by
          have hmul : (p : ℤ) * (p : ℤ) ^ k ∣ (p : ℤ) * dk := mul_dvd_mul_left (p : ℤ) hdk1
          rw [← pow_succ'] at hmul
          exact (dvd_mul_of_dvd_left hmul (ck ^ (p - 1))).trans ⟨1, by ring⟩
        have h2 : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) * ck ^ (p - 1) * dk - dk' := by
          have hmod := (Int.modEq_iff_dvd.mp hdk'_mod)
          have hsub : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ (k + 2) := pow_dvd_pow (p : ℤ) (by omega)
          push_cast at hmod
          exact hsub.trans hmod
        simpa using dvd_sub h1 h2
      have hdk'2 : ¬ (p : ℤ) ^ (k + 2) ∣ dk' := by
        intro hd
        have h1 : (p : ℤ) ^ (k + 2) ∣ (p : ℤ) * ck ^ (p - 1) * dk := by
          have hmod := Int.modEq_iff_dvd.mp hdk'_mod
          push_cast at hmod
          simpa using dvd_add hmod hd
        have h2 : (p : ℤ) ^ (k + 1) ∣ ck ^ (p - 1) * dk := by
          obtain ⟨q, hq⟩ := h1
          refine ⟨q, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) ?_⟩
          rw [pow_succ'] at hq; linear_combination hq
        have hcop : IsCoprime (ck ^ (p - 1)) ((p : ℤ) ^ (k + 1)) := by
          have hc1 : IsCoprime ck (p : ℤ) := (hpZ.coprime_iff_not_dvd.mpr hck).symm
          exact (hc1.pow_left).pow_right
        exact hdk2 (hcop.symm.dvd_of_dvd_mul_left h2)
      exact ⟨ck', dk', hck', hdk'1, hdk'2, rfl⟩

/-- Odd-prime-power theorem (unifying `p ≥ 5` and `p = 3` with `D ≢ 6 (mod 9)`):
for `p ≥ 3`, `e ≥ 1`, `p ∤ b`, `p ∣ D`, `IsRegularMod w p`, and `(5 ≤ p ∨ ¬ D ≡ 6 [ZMOD 9])`:
- `h(p^e) = p^e`, `λ(p^e) = p^e * E`, `IsUniformlyDistributedMod w (p^e)`, and
- for every `s`, `residueCount (fun n => w (s + n * E)) (p^e) (p^e) x = 1`. -/
private lemma odd_prime_pow_ud_and_velez {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {p e : ℕ} [Fact p.Prime]
    (hp3 : 3 ≤ p) (he : 1 ≤ e) (hb : ¬ (p : ℤ) ∣ b) (hD : (p : ℤ) ∣ a ^ 2 + 4 * b)
    (hreg : IsRegularMod w p) (hD9 : 5 ≤ p ∨ ¬ a ^ 2 + 4 * b ≡ 6 [ZMOD (9 : ℕ)]) :
    let E := recurrencePeriodMod w p / p
    IsUniformlyDistributedMod w (p ^ e) ∧
      ¬ (p : ℤ) ∣ a ∧
      recurrenceRestrictedPeriodMod w (p ^ e) = p ^ e ∧
      E = orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹) ∧
      recurrencePeriodMod w (p ^ e) = p ^ e * E ∧
      E ∣ p - 1 ∧
      ∀ s : ℕ, ∀ x : ℤ, residueCount (fun n => w (s + n * E)) (p ^ e) (p ^ e) x = 1 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hiff_p, hprop_p⟩ := uniformlyDistributedMod_prime_iff hw (p := p) hb
  have hud_p : IsUniformlyDistributedMod w p := hiff_p.mpr ⟨hD, hreg⟩
  obtain ⟨_, hge3_p, _, hE_dvd⟩ := hprop_p hud_p
  obtain ⟨ha, hE_ord⟩ := hge3_p hp3
  set E := recurrencePeriodMod w p / p
  obtain ⟨hα_ne, hcf⟩ := closed_form_zmod_prime_of_dvd_discr hw hp2 hb hD
  set α : ZMod p := (a : ZMod p) * (2 : ZMod p)⁻¹
  have hfin_ord : IsOfFinOrder α :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, by omega, ZMod.pow_card_sub_one_eq_one hα_ne⟩
  have hE_pos : 0 < E := by rw [hE_ord]; exact hfin_ord.orderOf_pos
  have hcop_Ep : Nat.Coprime E p := by
    have hle : E ≤ p - 1 := Nat.le_of_dvd (by omega) hE_dvd
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hE_pos (by omega))).symm
  -- Step 1: Restricted period `h(p^e) = p^e` via `two_smul_compMat_prime_pow`.
  have h2pow_unit : ∀ k : ℕ, IsUnit ((2 : ZMod (p ^ k)) ^ (p ^ k)) := fun k => by
    have h2u : IsUnit ((2 : ℤ) : ZMod (p ^ k)) :=
      isUnit_zmod_prime_pow_of_not_dvd (p := p) (e := k) (z := 2) (by
        intro hd
        have h2le : p ∣ 2 := by exact_mod_cast hd
        have := Nat.le_of_dvd (by norm_num) h2le
        omega)
    simpa using h2u.pow (p ^ k)
  have hres_pe : recurrenceRestrictedPeriodMod w (p ^ e) = p ^ e := by
    obtain ⟨ce, de, hce, hde_dvd, _, hpow_e⟩ :=
      two_smul_compMat_prime_pow hp3 ha hD hD9 e he
    have hA_pe_scalar : ∃ M : (ZMod (p ^ e))ˣ,
        (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))) ^ (p ^ e) = (M : ZMod (p ^ e)) • 1 := by
      have hcast := congrArg (Matrix.map · (Int.castRingHom (ZMod (p ^ e)))) hpow_e
      have hde0 : (de : ZMod (p ^ e)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd de (p ^ e)).mpr (by exact_mod_cast hde_dvd)
      have hL : ((2 • compMat a b) ^ (p ^ e)).map (Int.castRingHom (ZMod (p ^ e))) =
          ((2 : ZMod (p ^ e)) ^ (p ^ e)) •
            (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))) ^ (p ^ e) := by
        rw [smul_pow]
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom]
        have hpm := congrFun (congrFun
          (compMat_pow_map (Int.castRingHom (ZMod (p ^ e))) a b (p ^ e)) i) j
        simpa using congrArg ((2 : ZMod (p ^ e)) ^ (p ^ e) * ·) hpm
      have hR : (ce • (1 : Matrix (Fin 2) (Fin 2) ℤ) + de • (2 • compMat a b - a • 1)).map
          (Int.castRingHom (ZMod (p ^ e))) = (ce : ZMod (p ^ e)) • 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
            Matrix.one_apply, Int.coe_castRingHom, smul_eq_mul, Int.cast_add, Int.cast_mul,
            Int.cast_zero, hde0, zero_mul, add_zero, mul_one, mul_zero,
            Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
      rw [hL, hR] at hcast
      obtain ⟨u2, hu2⟩ := h2pow_unit e
      obtain ⟨uc, huc⟩ := isUnit_zmod_prime_pow_of_not_dvd (p := p) (e := e) hce
      refine ⟨u2⁻¹ * uc, ?_⟩
      calc
        (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))) ^ (p ^ e) =
            ((u2⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) • ((u2 : ZMod (p ^ e)) •
              (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))) ^ (p ^ e)) := by
          rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        _ = ((u2⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) • ((ce : ZMod (p ^ e)) • 1) := by
          rw [hu2, hcast]
        _ = ((u2⁻¹ * uc : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) • 1 := by
          rw [smul_smul, ← huc, Units.val_mul]
    have hpos_res : 0 < recurrenceRestrictedPeriodMod w (p ^ e) := by
      have hmem : p ^ e ∈ {f | 0 < f ∧ ∃ M : ℤ, IsCoprime M (p ^ e : ℕ) ∧
          ∀ n : ℕ, w (n + f) ≡ M * w n [ZMOD (p ^ e : ℕ)]} :=
        ⟨pow_pos hp.pos e,
          (isRestrictedPeriod_iff_compMat_pow_eq_scalar_of_isRegular hw hreg (p ^ e)).mpr
            hA_pe_scalar⟩
      exact (Nat.sInf_mem ⟨p ^ e, hmem⟩).1
    have hdiv_pe : recurrenceRestrictedPeriodMod w (p ^ e) ∣ p ^ e :=
      recurrenceRestrictedPeriodMod_dvd_of_isRegular hw hreg hA_pe_scalar hpos_res
    obtain ⟨m, hm_le, hm_eq⟩ := (Nat.dvd_prime_pow hp).mp hdiv_pe
    by_cases hme : m = e
    · rwa [hme] at hm_eq
    · exfalso
      have hm_lt : m ≤ e - 1 := by omega
      have hne : {f | 0 < f ∧ ∃ M : ℤ, IsCoprime M (p ^ e : ℕ) ∧
          ∀ n : ℕ, w (n + f) ≡ M * w n [ZMOD (p ^ e : ℕ)]}.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        dsimp [recurrenceRestrictedPeriodMod] at hpos_res
        simp only [← Nat.cast_pow] at hpos_res
        rw [hemp] at hpos_res
        simp at hpos_res
      obtain ⟨Mm, hAm⟩ :=
        (isRestrictedPeriod_iff_compMat_pow_eq_scalar_of_isRegular hw hreg
          (recurrenceRestrictedPeriodMod w (p ^ e))).mp (Nat.sInf_mem hne).2
      rw [hm_eq] at hAm
      have hA_em1 : ∃ M : (ZMod (p ^ e))ˣ,
          (compMat (a : ZMod (p ^ e)) (b : ZMod (p ^ e))) ^ (p ^ (e - 1)) =
            (M : ZMod (p ^ e)) • 1 := by
        have hpow_div : p ^ (e - 1) = p ^ m * p ^ (e - 1 - m) := by
          rw [← pow_add, Nat.add_sub_cancel' hm_lt]
        refine ⟨Mm ^ (p ^ (e - 1 - m)), ?_⟩
        rw [hpow_div, pow_mul, hAm, smul_pow, one_pow, Units.val_pow_eq_pow_val]
      obtain ⟨M1, hAM1⟩ := hA_em1
      by_cases he1 : e = 1
      · subst he1
        have h01 := congrFun (congrFun hAM1 0) 1
        simp only [Nat.sub_self, pow_zero, pow_one, compMat, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_zero] at h01
        have : Nontrivial (ZMod (p ^ 1)) :=
          ZMod.nontrivial_iff.mpr (by rw [pow_one]; exact hp.one_lt.ne')
        exact one_ne_zero h01
      · have he2 : 1 ≤ e - 1 := by omega
        obtain ⟨c1, d1, _, _, hd1_ndvd, hpow1⟩ :=
          two_smul_compMat_prime_pow hp3 ha hD hD9 (e - 1) he2
        have h01_Z : ((2 • compMat a b) ^ (p ^ (e - 1))) 0 1 = d1 * 2 := by
          rw [hpow1]
          simp only [Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.sub_apply, compMat,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
            mul_zero, zero_add, sub_zero]
          rfl
        have h01_mod : (((2 • compMat a b) ^ (p ^ (e - 1))) 0 1 : ZMod (p ^ e)) = 0 := by
          have h2eq : (2 : ℤ) • compMat a b = 2 • compMat a b := by ext i j; simp
          rw [← h2eq, smul_pow]
          simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
          have hpm := congrFun (congrFun (compMat_pow_map (Int.castRingHom (ZMod (p ^ e))) a b
            (p ^ (e - 1))) 0) 1
          simp only [Matrix.map_apply, Int.coe_castRingHom] at hpm
          rw [hpm, hAM1]
          simp
        rw [h01_Z] at h01_mod
        have hdvd_2d1 : (p : ℤ) ^ e ∣ d1 * 2 := by
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd (d1 * 2) (p ^ e)).mp h01_mod
          exact_mod_cast this
        have hcop2 : IsCoprime (2 : ℤ) ((p : ℤ) ^ e) := by
          have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
          have h2ndvd : ¬ (p : ℤ) ∣ 2 := by
            intro hd; have : p ∣ 2 := by exact_mod_cast hd
            have := Nat.le_of_dvd (by norm_num) this; omega
          exact (hpZ.coprime_iff_not_dvd.mpr h2ndvd).symm.pow_right (n := e)
        have hdvd_d1 : (p : ℤ) ^ e ∣ d1 := hcop2.symm.dvd_of_dvd_mul_right hdvd_2d1
        rw [show e - 1 + 1 = e by omega] at hd1_ndvd
        exact hd1_ndvd hdvd_d1
  -- Step 2: Subsequence `y_s(n) = w (s + n * E)` satisfies matrix lifting and bijection mod `p^e`.
  have hb_ne : b ≠ 0 := fun h0 => hb (h0 ▸ dvd_zero _)
  let params : LucasSequenceParams := ⟨a, -b, neg_ne_zero.mpr hb_ne⟩
  set A' : ℤ := lucasV params E
  set B' : ℤ := -((-b) ^ E)
  have hsub_rec : ∀ s n, w (s + (n + 2) * E) = A' * w (s + (n + 1) * E) + B' * w (s + n * E) := by
    intro s n
    have h := (subsequence_secondOrderRecurrence params w
      (fun m => by simp [params, hw m]) E s hE_pos).1 n
    have h1 : E * (n + 2) + s = s + (n + 2) * E := by ring
    have h2 : E * (n + 1) + s = s + (n + 1) * E := by ring
    have h3 : E * n + s = s + n * E := by ring
    rw [h1, h2, h3] at h
    dsimp [A', B', params] at h ⊢
    linarith
  have hD'_eq : A' ^ 2 + 4 * B' = (lucasU params E) ^ 2 * (a ^ 2 + 4 * b) := by
    have h := (subsequence_secondOrderRecurrence params w
      (fun m => by simp [params, hw m]) E 0 hE_pos).2
    dsimp [A', B', params] at h ⊢
    linarith
  have hc0_ne : α⁻¹ * (w 1 : ZMod p) - (w 0 : ZMod p) ≠ 0 := by
    intro hc0
    have hw1 : (w 1 : ZMod p) = α * (w 0 : ZMod p) := by
      have h1 : α⁻¹ * (w 1 : ZMod p) = (w 0 : ZMod p) := sub_eq_zero.mp hc0
      calc (w 1 : ZMod p) = α * (α⁻¹ * (w 1 : ZMod p)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]
        _ = α * (w 0 : ZMod p) := by rw [h1]
    have h2 := (not_isRegularMod_iff_of_dvd_discr hw hp2 hb
      (fun ⟨h0, h1⟩ => hreg (by
        have h0' := (ZMod.intCast_zmod_eq_zero_iff_dvd (w 0) p).mpr h0
        have h1' := (ZMod.intCast_zmod_eq_zero_iff_dvd (w 1) p).mpr h1
        exact absurd hreg (not_isRegularMod_iff_cast_det_eq_zero.mpr (by simp [h0', h1'])))) hD).2.1
    exact h2.mpr hw1 hreg
  have hE_ne_p : (E : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ E := (ZMod.natCast_eq_zero_iff E p).mp h0
    have h1 : p ∣ 1 := by
      have := Nat.dvd_gcd hd (dvd_refl p); rwa [hcop_Ep.gcd_eq_one] at this
    exact hp.not_dvd_one h1
  have hαE : α ^ E = 1 := by rw [hE_ord]; exact pow_orderOf_eq_one α
  have hdiff_s : ∀ s : ℕ, ¬ (p : ℤ) ∣ w (s + 1 * E) - w (s + 0 * E) := by
    intro s hd
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    push_cast at h0
    rw [hcf (s + 1 * E), hcf (s + 0 * E), one_mul, zero_mul, add_zero, pow_add, hαE, mul_one] at h0
    push_cast at h0
    have h1 : α ^ s * ((E : ZMod p) * (α⁻¹ * (w 1 : ZMod p) - (w 0 : ZMod p))) = 0 := by
      linear_combination h0
    exact mul_ne_zero (pow_ne_zero s hα_ne) (mul_ne_zero hE_ne_p hc0_ne) h1
  have hB'_mod : B' ≡ -1 [ZMOD (p : ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    dsimp [B']
    push_cast
    have hb_eq : (-(b : ZMod p)) = α ^ 2 := by
      have h2 : (2 : ZMod p) ≠ 0 := by
        intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff 2 p).mp h))
      have hD' : (a : ZMod p) ^ 2 + 4 * (b : ZMod p) = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + 4 * b) p).mpr hD
        simpa only [Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using h
      dsimp [α]; field_simp; linear_combination -hD'
    rw [hb_eq, ← pow_mul, mul_comm 2 E, pow_mul, hαE, one_pow]
  have hA'_mod : A' ≡ 2 [ZMOD (p : ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    have h0 := congrArg (fun z : ℤ => (z : ZMod p)) (hsub_rec 0 0)
    have h1 := congrArg (fun z : ℤ => (z : ZMod p)) (hsub_rec 0 1)
    simp only [Int.cast_add, Int.cast_mul, zero_add] at h0 h1
    have hB'z : (B' : ZMod p) = -1 := by
      simpa using (ZMod.intCast_eq_intCast_iff B' (-1) p).mpr hB'_mod
    rw [hB'z] at h0 h1
    rw [hcf (2 * E), hcf (1 * E), hcf (0 * E)] at h0
    rw [hcf (3 * E), hcf (2 * E), hcf (1 * E)] at h1
    have hpow2 : α ^ (2 * E) = 1 := by rw [mul_comm, pow_mul, hαE, one_pow]
    have hpow3 : α ^ (3 * E) = 1 := by rw [mul_comm, pow_mul, hαE, one_pow]
    rw [hpow2, one_mul, one_mul, hαE, zero_mul, pow_zero, one_mul] at h0
    rw [hpow3, hpow2, one_mul, one_mul, one_mul, hαE, one_mul] at h1
    push_cast at h0 h1
    have hprod : ((A' : ZMod p) - 2) * ((E : ZMod p) * (α⁻¹ * (w 1 : ZMod p) - (w 0 : ZMod p))) =
        0 := by linear_combination -(h1 - h0)
    simpa using sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (mul_ne_zero hE_ne_p hc0_ne))
  -- Matrix lifting base step `k = 1` for `B = compMat A' B'`.
  let Bmat : Matrix (Fin 2) (Fin 2) ℤ := compMat A' B'
  let Nmat : Matrix (Fin 2) (Fin 2) ℤ := Bmat - 1
  set α0 : ℤ := A' - 2
  set β0 : ℤ := A' + B' - 1
  have hα0_dvd : (p : ℤ) ∣ α0 := Int.modEq_iff_dvd.mp hA'_mod.symm
  have hβ0_dvd : (p : ℤ) ∣ β0 := by
    have h1 : A' + B' ≡ 2 + (-1) [ZMOD (p : ℕ)] := hA'_mod.add hB'_mod
    exact Int.modEq_iff_dvd.mp (by simpa using h1.symm)
  have hN2 : Nmat ^ 2 = α0 • Nmat + β0 • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    dsimp [Nmat, Bmat, α0, β0]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [sq, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, compMat, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Fin.reduceEq, ↓reduceIte]; ring)
  have hN2_dvd : MatDvd (p : ℤ) (Nmat ^ 2) := by
    rw [hN2]; exact matDvd_add (matDvd_smul_left hα0_dvd) (matDvd_smul_left hβ0_dvd)
  have hbase_lift : ∃ c : ℤ, ¬ (p : ℤ) ∣ c ∧ ∃ M₁ : Matrix (Fin 2) (Fin 2) ℤ,
      Bmat ^ p = 1 + (p : ℤ) • M₁ ∧ MatModEq p M₁ (c • Nmat) ∧ (p = 2 → MatDvd 2 (M₁ ^ 2)) := by
    by_cases hp5 : 5 ≤ p
    · refine ⟨1, fun hd => hp.not_dvd_one (by exact_mod_cast hd), ?_⟩
      have hB_eq : Bmat = Nmat + 1 := by ext i j; simp [Nmat]
      have hcomm : Commute Nmat (1 : Matrix (Fin 2) (Fin 2) ℤ) := Commute.one_right _
      have hexp : Bmat ^ p = 1 + (p : ℤ) • Nmat +
          ∑ m ∈ Finset.Ico 2 (p + 1),
            Nmat ^ m * 1 ^ (p - m) * (p.choose m : Matrix (Fin 2) (Fin 2) ℤ) := by
        rw [hB_eq, hcomm.add_pow, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p + 1),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p + 1)]
        have h0 : Nmat ^ 0 * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (p - 0) *
            (p.choose 0 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by simp
        have h1 : Nmat ^ 1 * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (p - 1) *
            (p.choose 1 : Matrix (Fin 2) (Fin 2) ℤ) = (p : ℤ) • Nmat := by
          simp only [pow_one, one_pow, mul_one, Nat.choose_one_right]
          ext i j; fin_cases i <;> fin_cases j <;>
            (simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.natCast_apply, smul_eq_mul,
              Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte];
              ring)
        rw [h0, h1, add_assoc]
      have hdvd_sum : MatDvd ((p : ℤ) ^ 2)
          (∑ m ∈ Finset.Ico 2 (p + 1),
            Nmat ^ m * 1 ^ (p - m) * (p.choose m : Matrix (Fin 2) (Fin 2) ℤ)) := by
        apply matDvd_sum
        intro m hm
        rw [Finset.mem_Ico] at hm
        have hterm : Nmat ^ m * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (p - m) *
            (p.choose m : Matrix (Fin 2) (Fin 2) ℤ) = (p.choose m : ℤ) • (Nmat ^ m) := by
          rw [one_pow, mul_one]
          ext i j; fin_cases i <;> fin_cases j <;>
            (simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.natCast_apply, smul_eq_mul,
              Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte];
              ring)
        rw [hterm]
        by_cases hm4 : 4 ≤ m
        · have hN4 : MatDvd ((p : ℤ) ^ 2) (Nmat ^ m) := by
            rw [show m = 2 + 2 + (m - 4) by omega, pow_add, pow_add]
            have h4 := matDvd_mul_mul hN2_dvd hN2_dvd
            rw [← sq] at h4
            exact matDvd_mul_left h4
          intro i j; simp only [Matrix.smul_apply, smul_eq_mul]
          exact dvd_mul_of_dvd_right (hN4 i j) _
        · have hm_lt : m < p := by omega
          have hch : (p : ℤ) ∣ (p.choose m : ℤ) := by
            exact_mod_cast hp.dvd_choose_self (by omega) hm_lt
          have hNm : MatDvd (p : ℤ) (Nmat ^ m) := by
            rw [show m = 2 + (m - 2) by omega, pow_add]
            exact matDvd_mul_left hN2_dvd
          intro i j; simp only [Matrix.smul_apply, smul_eq_mul]
          have := mul_dvd_mul hch (hNm i j)
          rwa [← sq] at this
      obtain ⟨Q, hQ⟩ := exists_smul_of_matDvd hdvd_sum
      refine ⟨Nmat + (p : ℤ) • Q, ?_, fun i j => ?_, fun h => by omega⟩
      · rw [hexp, hQ]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sq]; ring
      · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
        rw [Int.modEq_iff_dvd]; exact ⟨-Q i j, by ring⟩
    · have hp3_eq : p = 3 := by
        have hne4 : p ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
        omega
      subst hp3_eq
      have hD9' : ¬ a ^ 2 + 4 * b ≡ 6 [ZMOD (9 : ℕ)] := hD9.resolve_left (by omega)
      have hN3 : Nmat ^ 3 = (α0 ^ 2 + β0) • Nmat + (α0 * β0) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        rw [pow_succ, hN2, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, ← sq, hN2]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hB3 : Bmat ^ 3 = 1 + (3 + β0) • Nmat +
          ((3 * α0 + α0 ^ 2) • Nmat + (3 * β0 + α0 * β0) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
        have hB_eq : Bmat = 1 + Nmat := by ext i j; simp [Nmat]
        have hcube : (1 + Nmat) ^ 3 = 1 + (3 : ℤ) • Nmat + (3 : ℤ) • Nmat ^ 2 + Nmat ^ 3 := by
          calc
            (1 + Nmat) ^ 3 = (1 + Nmat) * (1 + Nmat) * (1 + Nmat) := by rw [pow_succ, sq]
            _ = (1 + Nmat + Nmat + Nmat ^ 2) * (1 + Nmat) := by
              congr 1
              simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, sq, add_assoc]
            _ = 1 + (3 : ℤ) • Nmat + (3 : ℤ) • Nmat ^ 2 + Nmat ^ 3 := by
              simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, ← sq, ← pow_succ,
                one_pow]
              ext i j
              simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              ring
        rw [hB_eq, hcube, hN2, hN3]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hdvd9_rem : MatDvd (9 : ℤ)
          ((3 * α0 + α0 ^ 2) • Nmat + (3 * β0 + α0 * β0) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
        refine matDvd_add (matDvd_smul_left ?_) (matDvd_smul_left ?_)
        · obtain ⟨q, hq⟩ := hα0_dvd; exact ⟨q + q ^ 2, by rw [hq]; ring⟩
        · obtain ⟨q1, hq1⟩ := hα0_dvd; obtain ⟨q2, hq2⟩ := hβ0_dvd
          exact ⟨q2 + q1 * q2, by rw [hq1, hq2]; ring⟩
      have h4β0 : 4 * β0 = (lucasU params E) ^ 2 * (a ^ 2 + 4 * b) - α0 ^ 2 := by
        dsimp [α0, β0]; linear_combination hD'_eq
      have hUE2 : (lucasU params E) ^ 2 ≡ 1 [ZMOD (3 : ℕ)] := by
        have hE12 : E = 1 ∨ E = 2 := by
          have hle : E ≤ 2 := Nat.le_of_dvd (by norm_num) hE_dvd
          omega
        rcases hE12 with hE1 | hE2
        · rw [hE1]; simp [lucasU, Int.ModEq.refl]
        · rw [hE2]
          have hU2 : lucasU params 2 = a := by simp [lucasU, params]
          rw [hU2]
          have ha' : (a : ZMod 3) ≠ 0 :=
            fun h0 => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h0)
          exact (ZMod.intCast_eq_intCast_iff (a ^ 2) 1 3).mp (by
            simpa using zmod3_sq_eq_one_of_ne_zero (a : ZMod 3) ha')
      have h3β0_ndvd9 : ¬ (9 : ℤ) ∣ 3 + β0 := by
        intro hd9
        obtain ⟨q1, hq1⟩ := Int.modEq_iff_dvd.mp hUE2.symm
        obtain ⟨q2, hq2⟩ := hD
        obtain ⟨q3, hq3⟩ := hα0_dvd
        obtain ⟨q4, hq4⟩ := hd9
        apply hD9'
        rw [Int.modEq_iff_dvd]
        have h1 : (lucasU params E) ^ 2 = 1 + 3 * q1 := by
          have hq1' : (lucasU params E) ^ 2 - 1 = 3 * q1 := by push_cast at hq1; exact hq1
          linarith
        have h2 : a ^ 2 + 4 * b = 3 * q2 := hq2
        rw [h1, hq3] at h4β0
        refine ⟨2 - 4 * q4 + q1 * q2 - q3 ^ 2, ?_⟩
        push_cast at h4β0 ⊢; nlinarith
      have h3β0_dvd3 : (3 : ℤ) ∣ 3 + β0 := dvd_add (dvd_refl 3) hβ0_dvd
      obtain ⟨c, hc_eq⟩ := h3β0_dvd3
      have hc_ndvd : ¬ (3 : ℤ) ∣ c := by
        intro hd3; obtain ⟨r, hr⟩ := hd3
        exact h3β0_ndvd9 ⟨r, by rw [hc_eq, hr]; ring⟩
      obtain ⟨Q, hQ⟩ := exists_smul_of_matDvd hdvd9_rem
      refine ⟨c, hc_ndvd, c • Nmat + (3 : ℤ) • Q, ?_, fun i j => ?_, fun h => by omega⟩
      · rw [hB3, hQ, hc_eq]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Int.modEq_iff_dvd]; exact ⟨-Q i j, by ring⟩
  obtain ⟨c, hc_ndvd, hM1⟩ := hbase_lift
  have hlift := matrix_lift_iter (p := p) (B := Bmat) (N := Nmat) (c := c) hM1
  have hvelez : ∀ s : ℕ,
      (∀ n : ℕ, w (s + (n + p ^ e) * E) ≡ w (s + n * E) [ZMOD (p ^ e : ℕ)]) ∧
      (∀ x : ℤ, residueCount (fun n => w (s + n * E)) (p ^ e) (p ^ e) x = 1) := by
    intro s
    exact bijection_of_matrix_lift (p := p) (y := fun n => w (s + n * E))
      (hsub_rec s) hA'_mod hB'_mod (hdiff_s s) hc_ndvd hlift e he
  -- Step 3: Period `λ(p^e) = p^e * E`.
  have hper_peE : ∀ m : ℕ, w (m + p ^ e * E) ≡ w m [ZMOD (p ^ e : ℕ)] := by
    intro m
    have h1 := (hvelez (m % E)).1 (m / E)
    have hdiv : m % E + m / E * E = m := by
      have := Nat.div_add_mod m E; linarith
    have hdiv2 : m % E + (m / E + p ^ e) * E = m + p ^ e * E := by linarith
    rwa [hdiv, hdiv2] at h1
  have hper_pos := recurrencePeriodMod_pos_of_not_dvd hw (p := p) (e := e) hb
  have hper_dvd : recurrencePeriodMod w (p ^ e) ∣ p ^ e * E :=
    recurrencePeriodMod_dvd hper_pos hper_peE
  have hpe_dvd_per : p ^ e ∣ recurrencePeriodMod w (p ^ e) := by
    have h1 : recurrenceRestrictedPeriodMod w (p ^ e) ∣ recurrencePeriodMod w (p ^ e) := by
      apply recurrenceRestrictedPeriodMod_dvd_of_isRegular hw hreg
      · refine ⟨1, ?_⟩
        have hper1 := (isPeriod_iff_compMat_pow_eq_one_of_isRegular hw hreg _).mp
          (recurrencePeriodMod_isPeriod hper_pos)
        rw [hper1]; simp
      · rw [hres_pe]; exact pow_pos hp.pos e
    rwa [hres_pe] at h1
  have hE_dvd_per : E ∣ recurrencePeriodMod w (p ^ e) := by
    have hper_p_all : ∀ n, w (n + recurrencePeriodMod w (p ^ e)) ≡ w n [ZMOD (p : ℕ)] :=
      fun n => (recurrencePeriodMod_isPeriod hper_pos n).of_dvd
        (by exact_mod_cast dvd_pow_self p (by omega : e ≠ 0))
    have hdvd_p : recurrencePeriodMod w p ∣ recurrencePeriodMod w (p ^ e) :=
      recurrencePeriodMod_dvd hud_p.1 hper_p_all
    have hE_dvd_Lp : E ∣ recurrencePeriodMod w p := by
      have hp_dvd_Lp : p ∣ recurrencePeriodMod w p :=
        ⟨residueCount w p (recurrencePeriodMod w p) 0, (hud_p.2 0).symm⟩
      exact ⟨p, by rw [mul_comm]; exact (Nat.mul_div_cancel' hp_dvd_Lp).symm⟩
    exact hE_dvd_Lp.trans hdvd_p
  have hcop_peE : Nat.Coprime (p ^ e) E := (hcop_Ep.pow_right e).symm
  have hper_eq : recurrencePeriodMod w (p ^ e) = p ^ e * E :=
    Nat.dvd_antisymm hper_dvd (hcop_peE.mul_dvd_of_dvd_of_dvd hpe_dvd_per hE_dvd_per)
  -- Step 4: Uniform distribution modulo `p^e`.
  have hud_pe : IsUniformlyDistributedMod w (p ^ e) := by
    refine ⟨by rw [hper_eq]; exact Nat.mul_pos (pow_pos hp.pos e) hE_pos, fun x => ?_⟩
    rw [hper_eq]
    have hrc : residueCount w (p ^ e) (p ^ e * E) x = E := by
      dsimp [residueCount]
      have hbij : (Finset.range (p ^ e * E)).filter (fun m => w m ≡ x [ZMOD (p ^ e : ℕ)]) =
          (Finset.range E).biUnion fun s =>
            ((Finset.range (p ^ e)).filter (fun n => w (s + n * E) ≡ x [ZMOD (p ^ e : ℕ)])).image
              (fun n => s + n * E) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨hm, hmod⟩
          refine ⟨m % E, Nat.mod_lt m hE_pos, m / E, ?_, ?_⟩
          · have hdiv := Nat.div_add_mod m E
            have hcomm := Nat.mul_comm (m / E) E
            have hlt : m / E * E < p ^ e * E := by omega
            exact ⟨Nat.lt_of_mul_lt_mul_right hlt, by rwa [show m % E + m / E * E = m by omega]⟩
          · have hdiv := Nat.div_add_mod m E
            have hcomm := Nat.mul_comm (m / E) E
            omega
        · rintro ⟨s, hs, n, ⟨hn, hmod⟩, rfl⟩
          exact ⟨by nlinarith, hmod⟩
      change ((Finset.range (p ^ e * E)).filter
          (fun m => w m ≡ x [ZMOD (p ^ e : ℕ)])).card = E
      rw [hbij, Finset.card_biUnion]
      · have hcard1 : ∀ s ∈ Finset.range E,
            (((Finset.range (p ^ e)).filter (fun n => w (s + n * E) ≡ x [ZMOD (p ^ e : ℕ)])).image
              (fun n => s + n * E)).card = 1 := by
          intro s _
          rw [Finset.card_image_of_injective _ (fun n₁ n₂ h => by
            have hmul : n₁ * E = n₂ * E := by omega
            exact Nat.eq_of_mul_eq_mul_right hE_pos hmul)]
          exact (hvelez s).2 x
        rw [Finset.sum_congr rfl hcard1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      · intro s₁ hs₁ s₂ hs₂ hne
        rw [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂
        rw [Function.onFun, Finset.disjoint_left]
        intro m hm₁ hm₂
        simp only [Finset.mem_image] at hm₁ hm₂
        rcases hm₁ with ⟨n₁, _, rfl⟩
        rcases hm₂ with ⟨n₂, _, heq⟩
        have hmod := congrArg (· % E) heq
        simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs₁, Nat.mod_eq_of_lt hs₂] at hmod
        exact hne hmod.symm
    rw [hrc]
  exact ⟨hud_pe, ha, hres_pe, hE_ord, hper_eq, hE_dvd, fun s x => (hvelez s).2 x⟩

/-- Prime-2 power lifting when `a ≡ 2 (mod 4)`, `b ≡ 3 (mod 4)`, `w 0 ≢ w 1 (mod 2)`:
for every `e ≥ 1`, `h(2^e) = 2^e`, `λ(2^e) = 2^e`, `IsUniformlyDistributedMod w (2^e)`, and
for every `s`, `residueCount (fun n => w (s + n)) (2^e) (2^e) x = 1`. -/
private lemma two_pow_ud_and_velez {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {e : ℕ} (he : 1 ≤ e)
    (ha4 : a ≡ 2 [ZMOD (4 : ℕ)]) (hb4 : b ≡ 3 [ZMOD (4 : ℕ)])
    (hw01 : ¬ w 0 ≡ w 1 [ZMOD (2 : ℕ)]) :
    IsUniformlyDistributedMod w (2 ^ e) ∧
      recurrenceRestrictedPeriodMod w (2 ^ e) = 2 ^ e ∧
      recurrencePeriodMod w 2 / 2 = 1 ∧
      recurrencePeriodMod w (2 ^ e) = 2 ^ e ∧
      ∀ s : ℕ, ∀ x : ℤ, residueCount (fun n => w (s + n)) (2 ^ e) (2 ^ e) x = 1 := by
  have ha2 : a ≡ 2 [ZMOD (2 : ℕ)] := ha4.of_dvd (by norm_num)
  have hb2 : b ≡ -1 [ZMOD (2 : ℕ)] :=
    (hb4.of_dvd (by norm_num : (2 : ℤ) ∣ 4)).trans (by decide : (3 : ℤ) ≡ -1 [ZMOD (2 : ℕ)])
  have hb : ¬ (2 : ℤ) ∣ b := by
    intro hd
    have h1 := (Int.modEq_zero_iff_dvd.mpr hd).symm.trans hb2
    rw [Int.modEq_iff_dvd] at h1
    omega
  have hD : (2 : ℤ) ∣ a ^ 2 + 4 * b := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ha4.symm
    have hk' : a - 2 = 4 * k := by push_cast at hk; exact hk
    have ha_k : a = 2 + 4 * k := by linarith
    exact ⟨2 * (2 * k + 1) ^ 2 + 2 * b, by rw [ha_k]; ring⟩
  have hreg : IsRegularMod w 2 :=
    (isRegularMod_two_iff_of_two_dvd_discr hw hb hD).2.mpr hw01
  let A : Matrix (Fin 2) (Fin 2) ℤ := compMat a b
  let N : Matrix (Fin 2) (Fin 2) ℤ := A - 1
  obtain ⟨ka, hka⟩ := Int.modEq_iff_dvd.mp ha4.symm
  obtain ⟨kb, hkb⟩ := Int.modEq_iff_dvd.mp hb4.symm
  have ha_eq : a = 2 + 4 * ka := by push_cast at hka; linarith
  have hb_eq : b = 3 + 4 * kb := by push_cast at hkb; linarith
  let M1 : Matrix (Fin 2) (Fin 2) ℤ := N + (2 : ℤ) • (ka • N + (ka + kb + 1) • 1)
  have hA2 : A ^ 2 = 1 + (2 : ℤ) • M1 := by
    dsimp [M1, N, A]
    rw [compMat_sq, ha_eq, hb_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, compMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]; ring)
  have hM1_mod : MatModEq 2 M1 ((1 : ℤ) • N) := fun i j => by
    dsimp [M1]
    simp only [one_mul]
    rw [Int.modEq_iff_dvd]
    exact ⟨-(ka * N i j + (ka + kb + 1) * (1 : Matrix (Fin 2) (Fin 2) ℤ) i j), by ring⟩
  have hM1_sq : MatDvd 2 (M1 ^ 2) := by
    have hN2 : N ^ 2 = (a - 2) • N + (a + b - 1) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      dsimp [N, A]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [sq, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, compMat, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Fin.reduceEq, ↓reduceIte]; ring)
    have hN2_dvd : MatDvd 2 (N ^ 2) := by
      rw [hN2, ha_eq, hb_eq]
      exact matDvd_add (matDvd_smul_left ⟨2 * ka, by ring⟩)
        (matDvd_smul_left ⟨2 * ka + 2 * kb + 2, by ring⟩)
    intro i j
    have hsq_eq : M1 ^ 2 = N ^ 2 + (2 : ℤ) •
        (N * (ka • N + (ka + kb + 1) • 1) + (ka • N + (ka + kb + 1) • 1) * N +
          (2 : ℤ) • (ka • N + (ka + kb + 1) • 1) ^ 2) := by
      dsimp [M1]
      ext i' j'; fin_cases i' <;> fin_cases j' <;>
        (simp only [sq, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceEq, ↓reduceIte]; ring)
    rw [hsq_eq]
    exact dvd_add (hN2_dvd i j) (dvd_mul_right 2 _)
  have hlift := matrix_lift_iter (p := 2) (B := A) (N := N) (c := 1)
    ⟨M1, by simpa using hA2, hM1_mod, fun _ => hM1_sq⟩
  have hdiff_s : ∀ s : ℕ, ¬ (2 : ℤ) ∣ w (s + 1) - w (s + 0) := by
    intro s hd
    have hper2 : ∀ n, (w (n + 2) : ZMod 2) = (w n : ZMod 2) := by
      intro n; rw [rec_zmod hw 2 n]
      have ha0 : (a : ZMod 2) = 0 := by
        rw [ha_eq]; push_cast; change (2 : ZMod 2) + (4 : ZMod 2) * (ka : ZMod 2) = 0
        have h20 : (2 : ZMod 2) = 0 := rfl
        have h40 : (4 : ZMod 2) = 0 := rfl
        rw [h20, h40]; ring
      have hb1 : (b : ZMod 2) = 1 := by
        rw [hb_eq]; push_cast; change (3 : ZMod 2) + (4 : ZMod 2) * (kb : ZMod 2) = 1
        have h31 : (3 : ZMod 2) = 1 := rfl
        have h40 : (4 : ZMod 2) = 0 := rfl
        rw [h31, h40]; ring
      rw [ha0, hb1]; ring
    have hne : ∀ m, (w (m + 1) : ZMod 2) ≠ (w m : ZMod 2) := by
      intro m; induction m with
      | zero => exact fun h => hw01 ((ZMod.intCast_eq_intCast_iff (w 0) (w 1) 2).mp h.symm)
      | succ m ih => rw [hper2 m]; exact ih.symm
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
    push_cast at h0
    exact hne s (sub_eq_zero.mp h0)
  have hvelez : ∀ s : ℕ,
      (∀ n : ℕ, w (s + (n + 2 ^ e)) ≡ w (s + n) [ZMOD (2 ^ e : ℕ)]) ∧
      (∀ x : ℤ, residueCount (fun n => w (s + n)) (2 ^ e) (2 ^ e) x = 1) := by
    intro s
    exact bijection_of_matrix_lift (p := 2) (y := fun n => w (s + n))
      (fun n => by rw [show s + (n + 2) = (s + n) + 2 by omega,
        show s + (n + 1) = (s + n) + 1 by omega]; exact hw (s + n))
      ha2 hb2 (hdiff_s s) (by norm_num) hlift e he
  have hper_2e : ∀ n, w (n + 2 ^ e) ≡ w n [ZMOD (2 ^ e : ℕ)] := by
    intro n; simpa using (hvelez 0).1 n
  have hper_pos := recurrencePeriodMod_pos_of_not_dvd hw (p := 2) (e := e) hb
  have hper_dvd : recurrencePeriodMod w (2 ^ e) ∣ 2 ^ e :=
    recurrencePeriodMod_dvd hper_pos hper_2e
  -- `h(2^e) = 2^e`: `A^(2^e) ≡ 1 [ZMOD 2^e]` and `A^(2^(e-1))` is not scalar mod `2^e`.
  have hres_2e : recurrenceRestrictedPeriodMod w (2 ^ e) = 2 ^ e := by
    have hA_2e : (compMat (a : ZMod (2 ^ e)) (b : ZMod (2 ^ e))) ^ (2 ^ e) = 1 :=
      (isPeriod_iff_compMat_pow_eq_one_of_isRegular hw hreg (2 ^ e)).mp hper_2e
    have hpos_res : 0 < recurrenceRestrictedPeriodMod w (2 ^ e) := by
      have hmem : 2 ^ e ∈ {f | 0 < f ∧ ∃ M : ℤ, IsCoprime M (2 ^ e : ℕ) ∧
          ∀ n : ℕ, w (n + f) ≡ M * w n [ZMOD (2 ^ e : ℕ)]} :=
        ⟨pow_pos (by norm_num) e,
          (isRestrictedPeriod_iff_compMat_pow_eq_scalar_of_isRegular hw hreg (2 ^ e)).mpr
            ⟨1, by simpa using hA_2e⟩⟩
      exact (Nat.sInf_mem ⟨2 ^ e, hmem⟩).1
    have hdiv_2e : recurrenceRestrictedPeriodMod w (2 ^ e) ∣ 2 ^ e :=
      recurrenceRestrictedPeriodMod_dvd_of_isRegular hw hreg ⟨1, by simpa using hA_2e⟩ hpos_res
    obtain ⟨m, hm_le, hm_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv_2e
    by_cases hme : m = e
    · rwa [hme] at hm_eq
    · exfalso
      have hm_lt : m ≤ e - 1 := by omega
      have hne : {f | 0 < f ∧ ∃ M : ℤ, IsCoprime M (2 ^ e : ℕ) ∧
          ∀ n : ℕ, w (n + f) ≡ M * w n [ZMOD (2 ^ e : ℕ)]}.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        dsimp [recurrenceRestrictedPeriodMod] at hpos_res
        have hemp' : {f | 0 < f ∧ ∃ M : ℤ, IsCoprime M ((2 : ℤ) ^ e) ∧
            ∀ n : ℕ, w (n + f) ≡ M * w n [ZMOD (2 : ℤ) ^ e]} = ∅ := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using hemp
        rw [hemp'] at hpos_res
        simp at hpos_res
      obtain ⟨Mm, hAm⟩ :=
        (isRestrictedPeriod_iff_compMat_pow_eq_scalar_of_isRegular hw hreg
          (recurrenceRestrictedPeriodMod w (2 ^ e))).mp (Nat.sInf_mem hne).2
      rw [hm_eq] at hAm
      have hA_em1 : ∃ M : (ZMod (2 ^ e))ˣ,
          (compMat (a : ZMod (2 ^ e)) (b : ZMod (2 ^ e))) ^ (2 ^ (e - 1)) =
            (M : ZMod (2 ^ e)) • 1 := by
        have hpow_div : 2 ^ (e - 1) = 2 ^ m * 2 ^ (e - 1 - m) := by
          rw [← pow_add, Nat.add_sub_cancel' hm_lt]
        refine ⟨Mm ^ (2 ^ (e - 1 - m)), ?_⟩
        rw [hpow_div, pow_mul, hAm, smul_pow, one_pow, Units.val_pow_eq_pow_val]
      obtain ⟨M1, hAM1⟩ := hA_em1
      by_cases he1 : e = 1
      · subst he1
        have h01 := congrFun (congrFun hAM1 0) 1
        simp only [Nat.sub_self, pow_zero, pow_one, compMat, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_zero] at h01
        exact absurd h01 (by decide)
      · have he2 : 1 ≤ e - 1 := by omega
        obtain ⟨Mk, hBk, hMk_mod⟩ := hlift (e - 1) he2
        have h01_Z : (A ^ (2 ^ (e - 1))) 0 1 = (2 : ℤ) ^ (e - 1) * Mk 0 1 := by
          rw [hBk]
          simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.smul_apply, smul_eq_mul, zero_add]
          rfl
        have h01_mod : ((A ^ (2 ^ (e - 1))) 0 1 : ZMod (2 ^ e)) = 0 := by
          have hpm := congrFun (congrFun (compMat_pow_map (Int.castRingHom (ZMod (2 ^ e))) a b
            (2 ^ (e - 1))) 0) 1
          simp only [Matrix.map_apply, Int.coe_castRingHom] at hpm
          rw [hpm, hAM1]; simp
        rw [h01_Z] at h01_mod
        have hdvd_2e : (2 : ℤ) ^ e ∣ (2 : ℤ) ^ (e - 1) * Mk 0 1 := by
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ e)).mp h01_mod
          exact_mod_cast this
        have hdvd_2 : (2 : ℤ) ∣ Mk 0 1 := by
          obtain ⟨q, hq⟩ := hdvd_2e
          refine ⟨q, mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (e - 1) ≠ 0) ?_⟩
          have hpow : (2 : ℤ) ^ e = (2 : ℤ) ^ (e - 1) * 2 := by
            rw [← pow_succ, Nat.sub_add_cancel he]
          rw [hpow] at hq; linear_combination hq
        have hMk01 : Mk 0 1 ≡ 1 [ZMOD (2 : ℕ)] := by
          simpa [N, A, compMat] using hMk_mod 0 1
        have h0 := (ZMod.intCast_eq_intCast_iff (Mk 0 1) 1 2).mpr hMk01
        rw [(ZMod.intCast_zmod_eq_zero_iff_dvd (Mk 0 1) 2).mpr hdvd_2] at h0
        exact absurd h0 (by decide)
  have h2e_dvd_per : 2 ^ e ∣ recurrencePeriodMod w (2 ^ e) := by
    have h1 : recurrenceRestrictedPeriodMod w (2 ^ e) ∣ recurrencePeriodMod w (2 ^ e) := by
      apply recurrenceRestrictedPeriodMod_dvd_of_isRegular hw hreg
      · refine ⟨1, ?_⟩
        have hper1 := (isPeriod_iff_compMat_pow_eq_one_of_isRegular hw (p := 2) (e := e) hreg _).mp
          (recurrencePeriodMod_isPeriod hper_pos)
        rw [hper1]; simp
      · rw [hres_2e]; exact pow_pos (by norm_num) e
    rwa [hres_2e] at h1
  have hper_eq : recurrencePeriodMod w (2 ^ e) = 2 ^ e :=
    Nat.dvd_antisymm hper_dvd h2e_dvd_per
  have hud_2e : IsUniformlyDistributedMod w (2 ^ e) := by
    refine ⟨by rw [hper_eq]; exact pow_pos (by norm_num) e, fun x => ?_⟩
    rw [hper_eq]
    have hrc : residueCount w (2 ^ e) (2 ^ e) x = 1 := by
      simpa using (hvelez 0).2 x
    rw [hrc, mul_one]
  have hE2 : recurrencePeriodMod w 2 / 2 = 1 := by
    obtain ⟨hiff2, hprop2⟩ := uniformlyDistributedMod_prime_iff hw (p := 2) hb
    exact (hprop2 (hiff2.mpr ⟨hD, hreg⟩)).2.2.1 rfl
  exact ⟨hud_2e, hres_2e, hE2, hper_eq, fun s x => (hvelez s).2 x⟩

end PrimePowerHelpers

/-- **Theorem 2.3 (ii).** For a prime `p ≥ 5`, `e ≥ 2`, `p ∤ b`: `w(a, b)` is uniformly distributed
modulo `pᵉ` iff `p ∣ D` and `w` is `p`-regular. In this case `a ≢ 0 (mod p)`, `h(pᵉ) = pᵉ`,
`E(p) = λ(p)/p = ord_p(a/2)`, `λ(pᵉ) = pᵉ E(p)`, and `E(p) ∣ p - 1`. Here
`w_{n+2} = a w_{n+1} + b w_n` and `D = a² + 4b`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Theorem 2.3 (ii) (`integers-2025-A1-thm-2-3`). -/
public theorem uniformlyDistributedMod_prime_pow_iff_of_five_le
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {p e : ℕ}
        [Fact p.Prime] (hp : 5 ≤ p) (he : 2 ≤ e)
    (hb : ¬ (p : ℤ) ∣ b) :
    let E := recurrencePeriodMod w p / p
    (IsUniformlyDistributedMod w (p ^ e) ↔ (p : ℤ) ∣ a ^ 2 + 4 * b ∧ IsRegularMod w p) ∧
      (IsUniformlyDistributedMod w (p ^ e) →
        ¬ (p : ℤ) ∣ a ∧ recurrenceRestrictedPeriodMod w (p ^ e) = p ^ e ∧
          E = orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹) ∧
          recurrencePeriodMod w (p ^ e) = p ^ e * E ∧ E ∣ p - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hiff : IsUniformlyDistributedMod w (p ^ e) ↔ (p : ℤ) ∣ a ^ 2 + 4 * b ∧ IsRegularMod w p := by
    constructor
    · intro hud
      have hud_p : IsUniformlyDistributedMod w p := by
        have hpe : p ^ e = p * p ^ (e - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hpe] at hud
        exact isUniformlyDistributedMod_of_dvd hp_prime.pos (pow_pos hp_prime.pos _) hud
      exact (uniformlyDistributedMod_prime_iff hw (p := p) hb).1.mp hud_p
    · rintro ⟨hD, hreg⟩
      exact (odd_prime_pow_ud_and_velez hw (by omega) (by omega) hb hD hreg (Or.inl hp)).1
  refine ⟨hiff, fun hud => ?_⟩
  obtain ⟨hD, hreg⟩ := hiff.mp hud
  have hp3 : 3 ≤ p := by omega
  have he1 : 1 ≤ e := by omega
  obtain ⟨_, ha, hres, hE, hper, hEdvd, _⟩ :=
    odd_prime_pow_ud_and_velez hw hp3 he1 hb hD hreg (Or.inl hp)
  exact ⟨ha, hres, hE, hper, hEdvd⟩

/-- **Theorem 2.3 (iii).** For `e ≥ 2` and `3 ∤ b`: `w(a, b)` is uniformly distributed modulo
`3ᵉ` iff `3 ∣ D`, `D ≢ 6 (mod 9)`, and `w` is `3`-regular. In this case `a ≢ 0 (mod 3)`,
`h(3ᵉ) = 3ᵉ`, `E(3) = λ(3)/3 = ord_3(a/2)`, `λ(3ᵉ) = 3ᵉ E(3)`, and `E(3) ∣ 2`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Theorem 2.3 (iii) (`integers-2025-A1-thm-2-3`). -/
public theorem uniformlyDistributedMod_three_pow_iff
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {e : ℕ} (he : 2 ≤ e)
        (hb : ¬ (3 : ℤ) ∣ b) :
    let E := recurrencePeriodMod w 3 / 3
    (IsUniformlyDistributedMod w (3 ^ e) ↔
        (3 : ℤ) ∣ a ^ 2 + 4 * b ∧ ¬ a ^ 2 + 4 * b ≡ 6 [ZMOD 9] ∧ IsRegularMod w 3) ∧
      (IsUniformlyDistributedMod w (3 ^ e) →
        ¬ (3 : ℤ) ∣ a ∧ recurrenceRestrictedPeriodMod w (3 ^ e) = 3 ^ e ∧
          E = orderOf ((a : ZMod 3) * (2 : ZMod 3)⁻¹) ∧
          recurrencePeriodMod w (3 ^ e) = 3 ^ e * E ∧ E ∣ 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hiff : IsUniformlyDistributedMod w (3 ^ e) ↔
      (3 : ℤ) ∣ a ^ 2 + 4 * b ∧ ¬ a ^ 2 + 4 * b ≡ 6 [ZMOD 9] ∧ IsRegularMod w 3 := by
    constructor
    · intro hud
      have hud9 : IsUniformlyDistributedMod w 9 := by
        have h3e : 3 ^ e = 9 * 3 ^ (e - 2) := by
          rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_add, Nat.add_sub_cancel' he]
        rw [h3e] at hud
        exact isUniformlyDistributedMod_of_dvd (by norm_num) (pow_pos (by norm_num) _) hud
      have hud3 : IsUniformlyDistributedMod w 3 := by
        rw [show (9 : ℕ) = 3 * 3 by norm_num] at hud9
        exact isUniformlyDistributedMod_of_dvd (by norm_num) (by norm_num) hud9
      obtain ⟨hD, hreg⟩ := (uniformlyDistributedMod_prime_iff hw (p := 3) hb).1.mp hud3
      refine ⟨hD, ?_, hreg⟩
      intro hD6
      -- When `D ≡ 6 (mod 9)` and `3 ∤ b`, `A ^ 6 = 1` in `ZMod 9`, contradicting `9 ∣ λ_w(9)`.
      have hA6 : (compMat (a : ZMod 9) (b : ZMod 9)) ^ 6 = 1 := by
        have hD9_eq : ((a ^ 2 + 4 * b : ℤ) : ZMod 9) = 6 :=
          (ZMod.intCast_eq_intCast_iff (a ^ 2 + 4 * b) 6 9).mpr hD6
        have hb9_ne : (b : ZMod 9) ≠ 0 ∧ (b : ZMod 9) ≠ 3 ∧ (b : ZMod 9) ≠ 6 := by
          refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> apply hb
          · exact (by norm_num : (3 : ℤ) ∣ 9).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd b 9).mp h0)
          · have h1 := (ZMod.intCast_eq_intCast_iff b 3 9).mp (by simpa using h0)
            obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h1.symm
            have hk' : b - 3 = 9 * k := by simpa using hk
            exact ⟨3 * k + 1, by linarith⟩
          · have h1 := (ZMod.intCast_eq_intCast_iff b 6 9).mp (by simpa using h0)
            obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h1.symm
            have hk' : b - 6 = 9 * k := by simpa using hk
            exact ⟨3 * k + 2, by linarith⟩
        have hfin : ∀ x y : ZMod 9, x ^ 2 + 4 * y = 6 → y ≠ 0 → y ≠ 3 → y ≠ 6 →
            (compMat x y) ^ 6 = 1 := by decide
        exact hfin (a : ZMod 9) (b : ZMod 9) (by simpa using hD9_eq) hb9_ne.1 hb9_ne.2.1 hb9_ne.2.2
      have hper6 : ∀ n, w (n + 6) ≡ w n [ZMOD (9 : ℕ)] := by
        intro n
        rw [← ZMod.intCast_eq_intCast_iff]
        have h := congrFun (compMat_pow_mulVec (u := fun k => (w k : ZMod 9))
          (rec_zmod hw 9) 6 n) 0
        rw [hA6, Matrix.one_mulVec] at h
        simpa using h.symm
      have hL9_dvd6 : recurrencePeriodMod w 9 ∣ 6 := recurrencePeriodMod_dvd hud9.1 hper6
      have h9_dvd_L9 : 9 ∣ recurrencePeriodMod w 9 :=
        ⟨residueCount w 9 (recurrencePeriodMod w 9) 0, (hud9.2 0).symm⟩
      have : 9 ∣ 6 := h9_dvd_L9.trans hL9_dvd6
      omega
    · rintro ⟨hD, hD6, hreg⟩
      have he1 : 1 ≤ e := by omega
      exact (odd_prime_pow_ud_and_velez hw (p := 3) (le_refl 3) he1 hb hD hreg (Or.inr hD6)).1
  refine ⟨hiff, fun hud => ?_⟩
  obtain ⟨hD, hD6, hreg⟩ := hiff.mp hud
  have he1 : 1 ≤ e := by omega
  obtain ⟨_, ha, hres, hE, hper, hEdvd, _⟩ :=
    odd_prime_pow_ud_and_velez hw (p := 3) (le_refl 3) he1 hb hD hreg (Or.inr hD6)
  exact ⟨ha, hres, hE, hper, hEdvd⟩

/-- **Theorem 1.1** (Vélez). Let `p` be prime and `w(a, b)` uniformly distributed modulo `pᵉ`
(`e ≥ 1`, `p ∤ b`) with `λ_w(pᵉ) = pᵉ E`. For every `s ≥ 0`, each residue modulo `pᵉ` appears
exactly once among `w_{s + n E}`, `0 ≤ n < pᵉ`. Moreover, if `p ≥ 3` then `a ≢ 0 (mod p)` and
`E = ord_p(a/2)`, while `E = 1` if `p = 2`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Theorem 1.1, quoting Vélez (`integers-2025-A1-thm-1-1`). -/
public theorem velez_uniformlyDistributed_subsequence
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {p e : ℕ}
        [Fact p.Prime] (he : 1 ≤ e)
    (hb : ¬ (p : ℤ) ∣ b) (hud : IsUniformlyDistributedMod w (p ^ e)) (s : ℕ) :
    let E := recurrencePeriodMod w (p ^ e) / p ^ e
    (∀ x : ℤ, residueCount (fun n => w (s + n * E)) (p ^ e) (p ^ e) x = 1) ∧
      (3 ≤ p → ¬ (p : ℤ) ∣ a ∧ E = orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹)) ∧
      (p = 2 → E = 1) := by
  have hp : p.Prime := Fact.out
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  by_cases hp2 : p = 2
  · subst hp2
    by_cases he1 : e = 1
    · subst he1
      rw [pow_one] at hud ⊢
      obtain ⟨hiff, hprop⟩ := uniformlyDistributedMod_prime_iff hw (p := 2) hb
      obtain ⟨hD, hreg⟩ := hiff.mp hud
      obtain ⟨_, _, hE1, _⟩ := hprop hud
      have hE : recurrencePeriodMod w 2 / 2 = 1 := hE1 rfl
      refine ⟨fun x => ?_, fun h => by omega, fun _ => hE⟩
      rw [hE]
      obtain ⟨ha, hreg2⟩ := isRegularMod_two_iff_of_two_dvd_discr hw hb hD
      have hne01 : ¬ w 0 ≡ w 1 [ZMOD (2 : ℕ)] := hreg2.mp hreg
      have ha0 : (a : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mpr ha
      have hb1 : (b : ZMod 2) = 1 :=
        zmod2_eq_one_of_ne_zero _ (fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp h))
      have hper2 : ∀ n, (w (n + 2) : ZMod 2) = (w n : ZMod 2) := by
        intro n; rw [rec_zmod hw 2 n, ha0, hb1]; ring
      have hne_s : (w (s + 0) : ZMod 2) ≠ (w (s + 1) : ZMod 2) := by
        have hrec_par : ∀ m, (w (m + 1) : ZMod 2) ≠ (w m : ZMod 2) := by
          intro m; induction m with
          | zero => exact fun h => hne01 ((ZMod.intCast_eq_intCast_iff (w 0) (w 1) 2).mp h.symm)
          | succ m ih => rw [hper2 m]; exact ih.symm
        simpa using (hrec_par s).symm
      dsimp [residueCount]
      have hrange2 : Finset.range 2 = {0, 1} := by decide
      have hfin : ∀ u v y : ZMod 2, u ≠ v →
          (if u = y then 1 else 0) + (if v = y then 1 else 0) = 1 := by decide
      rw [hrange2, Finset.filter_insert, Finset.filter_singleton]
      split_ifs with h0 h1 h1
      · exact absurd (((ZMod.intCast_eq_intCast_iff _ _ 2).mpr (by simpa using h0)).trans
          ((ZMod.intCast_eq_intCast_iff _ _ 2).mpr (by simpa using h1)).symm) hne_s
      · rfl
      · rfl
      · have h0' : (w (s + 0) : ZMod 2) ≠ (x : ZMod 2) :=
          fun h => h0 (by simpa using (ZMod.intCast_eq_intCast_iff _ _ 2).mp h)
        have h1' : (w (s + 1) : ZMod 2) ≠ (x : ZMod 2) :=
          fun h => h1 (by simpa using (ZMod.intCast_eq_intCast_iff _ _ 2).mp h)
        have := hfin (w (s + 0) : ZMod 2) (w (s + 1) : ZMod 2) (x : ZMod 2) hne_s
        rw [ite_eq_right_iff.mpr (fun h => absurd h h0'),
          ite_eq_right_iff.mpr (fun h => absurd h h1')] at this
        norm_num at this
    · have he2 : 2 ≤ e := by omega
      obtain ⟨hiff, _⟩ := uniformlyDistributedMod_two_pow_iff hw he2 hb
      obtain ⟨_, ha4, hb4, hw01, _⟩ := hiff.mp hud
      obtain ⟨_, _, _, hper, hvelez⟩ := two_pow_ud_and_velez hw he ha4 hb4 hw01
      have hE : recurrencePeriodMod w (2 ^ e) / 2 ^ e = 1 := by
        rw [hper, Nat.div_self (pow_pos (by norm_num) e)]
      refine ⟨fun x => ?_, fun h => by omega, fun _ => hE⟩
      rw [hE]
      have h1 := hvelez s x
      simpa only [mul_one] using h1
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    by_cases hp3_eq : p = 3
    · subst hp3_eq
      by_cases he1 : e = 1
      · subst he1
        rw [pow_one] at hud ⊢
        obtain ⟨hiff, hprop⟩ := uniformlyDistributedMod_prime_iff hw (p := 3) hb
        obtain ⟨hD, hreg⟩ := hiff.mp hud
        obtain ⟨_, hge3, _, _⟩ := hprop hud
        obtain ⟨ha, hE_ord⟩ := hge3 (le_refl 3)
        -- Use `bumby_uniformlyDistributed_arithmeticProgression` at `c = E`!
        set E := recurrencePeriodMod w 3 / 3
        have hE_dvd : E ∣ 2 := (hprop hud).2.2.2
        have hE_pos : 0 < E := by
          rw [hE_ord]
          have hα := (closed_form_zmod_prime_of_dvd_discr hw (by norm_num) hb hD).1
          exact (isOfFinOrder_iff_pow_eq_one.mpr
            ⟨2, by norm_num, ZMod.pow_card_sub_one_eq_one hα⟩).orderOf_pos
        have hcop_E3 : Nat.Coprime E 3 := by
          have hle : E ≤ 2 := Nat.le_of_dvd (by norm_num) hE_dvd
          exact (Nat.prime_three.coprime_iff_not_dvd.mpr
            (Nat.not_dvd_of_pos_of_lt hE_pos (by omega))).symm
        obtain ⟨A, B, hB, hAP⟩ :=
          bumby_uniformlyDistributed_arithmeticProgression hw (p := 3) hb hud (dvd_refl E)
            hcop_E3 s
        refine ⟨fun x => ?_, fun _ => ⟨ha, hE_ord⟩, fun h => by omega⟩
        have hBz : (B : ZMod 3) ≠ 0 :=
          fun h0 => hB ((ZMod.intCast_zmod_eq_zero_iff_dvd B 3).mp h0)
        let n0 : ZMod 3 := ((x : ZMod 3) - (A : ZMod 3)) * (B : ZMod 3)⁻¹
        have huniq : (Finset.range 3).filter (fun n => w (s + n * E) ≡ x [ZMOD (3 : ℕ)]) =
            {n0.val} := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hn, hmod⟩
            have h1 := (ZMod.intCast_eq_intCast_iff _ _ 3).mpr ((hAP n hn).symm.trans hmod)
            push_cast at h1
            have hn_eq : (n : ZMod 3) = n0 := by
              dsimp [n0]
              have h2 : (n : ZMod 3) * (B : ZMod 3) = (x : ZMod 3) - (A : ZMod 3) := by
                linear_combination h1
              calc (n : ZMod 3) = (n : ZMod 3) * (B : ZMod 3) * (B : ZMod 3)⁻¹ := by
                    rw [mul_assoc, mul_inv_cancel₀ hBz, mul_one]
                _ = _ := by rw [h2]
            have hval := congrArg ZMod.val hn_eq
            simpa [ZMod.val_natCast_of_lt hn] using hval
          · rintro rfl
            refine ⟨ZMod.val_lt n0, (hAP n0.val (ZMod.val_lt n0)).trans
              ((ZMod.intCast_eq_intCast_iff _ _ 3).mp ?_)⟩
            push_cast; rw [ZMod.natCast_zmod_val]; dsimp [n0]; field_simp; ring
        rw [residueCount, huniq, Finset.card_singleton]
      · have he2 : 2 ≤ e := by omega
        obtain ⟨hiff, _⟩ := uniformlyDistributedMod_three_pow_iff hw he2 hb
        obtain ⟨hD, hD6, hreg⟩ := hiff.mp hud
        obtain ⟨_, ha, _, hE_ord, hper, _, hvelez⟩ :=
          odd_prime_pow_ud_and_velez hw (p := 3) (le_refl 3) he hb hD hreg (Or.inr hD6)
        have hE_eq : recurrencePeriodMod w (3 ^ e) / 3 ^ e = recurrencePeriodMod w 3 / 3 := by
          rw [hper, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) e)]
        refine ⟨fun x => ?_, fun _ => ⟨ha, by rw [hE_eq, hE_ord]⟩, fun h => by omega⟩
        rw [hE_eq]; exact hvelez s x
    · have hp5 : 5 ≤ p := by
        have hne4 : p ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
        omega
      have hud_p : IsUniformlyDistributedMod w p := by
        have hpe : p ^ e = p * p ^ (e - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel he]
        rw [hpe] at hud
        exact isUniformlyDistributedMod_of_dvd hp.pos (pow_pos hp.pos _) hud
      obtain ⟨hD, hreg⟩ := (uniformlyDistributedMod_prime_iff hw (p := p) hb).1.mp hud_p
      obtain ⟨_, ha, _, hE_ord, hper, _, hvelez⟩ :=
        odd_prime_pow_ud_and_velez hw hp3 he hb hD hreg (Or.inl hp5)
      have hE_eq : recurrencePeriodMod w (p ^ e) / p ^ e = recurrencePeriodMod w p / p := by
        rw [hper, Nat.mul_div_cancel_left _ hpe_pos]
      refine ⟨fun x => ?_, fun _ => ⟨ha, by rw [hE_eq, hE_ord]⟩, fun h => by omega⟩
      rw [hE_eq]; exact hvelez s x

/-- **Theorem 1.3.** Let `p` be prime and `w(a, b)` uniformly distributed modulo `pᵉ` (`e ≥ 1`,
`p ∤ b`) with `λ_w(pᵉ) = pᵉ E`. For `g > 0` coprime to `p`, `d = gcd(g, E)`, `r = E/d`, and any
`s ≥ 0`, each residue modulo `pᵉ` appears exactly `r` times among `w_{s + n g}`, `0 ≤ n < pᵉ r`.
Further, if `p ≥ 3` then `a ≢ 0 (mod p)` and `E = ord_p(a/2)`, while `E = 1` if `p = 2`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Theorem 1.3 (`integers-2025-A1-thm-1-3`). -/
public theorem uniformlyDistributed_subsequence_residueCount
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {p e : ℕ}
        [Fact p.Prime] (he : 1 ≤ e)
    (hb : ¬ (p : ℤ) ∣ b) (hud : IsUniformlyDistributedMod w (p ^ e)) {g : ℕ} (hg : 0 < g)
    (hgp : Nat.Coprime g p) (s : ℕ) :
    let E := recurrencePeriodMod w (p ^ e) / p ^ e
    let r := E / Nat.gcd g E
    (∀ x : ℤ, residueCount (fun n => w (s + n * g)) (p ^ e) (p ^ e * r) x = r) ∧
      (3 ≤ p → ¬ (p : ℤ) ∣ a ∧ E = orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹)) ∧
      (p = 2 → E = 1) := by
  have hp : p.Prime := Fact.out
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  set E := recurrencePeriodMod w (p ^ e) / p ^ e
  set d := Nat.gcd g E
  set r := E / d
  set g' := g / d
  obtain ⟨hvelez0, hge3, hp2⟩ := velez_uniformlyDistributed_subsequence hw he hb hud 0
  refine ⟨fun x => ?_, hge3, hp2⟩
  have hE_pos : 0 < E := by
    have hpe_dvd : p ^ e ∣ recurrencePeriodMod w (p ^ e) :=
      ⟨residueCount w (p ^ e) (recurrencePeriodMod w (p ^ e)) 0, (hud.2 0).symm⟩
    have hmul : p ^ e * E = recurrencePeriodMod w (p ^ e) := Nat.mul_div_cancel' hpe_dvd
    by_contra h0
    have hE0 : E = 0 := Nat.eq_zero_of_not_pos h0
    rw [hE0, mul_zero] at hmul
    exact hud.1.ne hmul
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left E hg
  have hd_dvd_g : d ∣ g := Nat.gcd_dvd_left g E
  have hd_dvd_E : d ∣ E := Nat.gcd_dvd_right g E
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hE_pos hd_dvd_E) hd_pos
  have hg_eq : d * g' = g := Nat.mul_div_cancel' hd_dvd_g
  have hE_eq : d * r = E := Nat.mul_div_cancel' hd_dvd_E
  have hrg_eq : r * g = g' * E := by
    calc r * g = r * (d * g') := by rw [hg_eq]
      _ = g' * (d * r) := by ring
      _ = g' * E := by rw [hE_eq]
  have hcop_g'p : Nat.Coprime g' (p ^ e) := by
    have h1 : Nat.Coprime g' p := hgp.coprime_dvd_left ⟨d, by rw [mul_comm, hg_eq]⟩
    exact h1.pow_right e
  -- `w` has period `p^e * E` mod `p^e`, so `n ↦ w (s' + n * E)` has period `p^e` mod `p^e`.
  have hL_eq : recurrencePeriodMod w (p ^ e) = p ^ e * E := by
    have hpe_dvd : p ^ e ∣ recurrencePeriodMod w (p ^ e) :=
      ⟨residueCount w (p ^ e) (recurrencePeriodMod w (p ^ e)) 0, (hud.2 0).symm⟩
    exact (Nat.mul_div_cancel' hpe_dvd).symm
  have hper_E : ∀ s' n k, w (s' + (n + k * p ^ e) * E) ≡ w (s' + n * E) [ZMOD (p ^ e : ℕ)] := by
    intro s' n k
    induction k with
    | zero => simp [Int.ModEq.refl]
    | succ k ih =>
      rw [show s' + (n + (k + 1) * p ^ e) * E = (s' + (n + k * p ^ e) * E) + p ^ e * E by ring]
      have h1 := recurrencePeriodMod_isPeriod hud.1 (s' + (n + k * p ^ e) * E)
      rw [hL_eq] at h1
      exact h1.trans ih
  -- Split `Finset.range (p^e * r)` by `n = j + q * r` (`j < r`, `q < p^e`).
  dsimp [residueCount]
  have hbij : (Finset.range (p ^ e * r)).filter (fun n => w (s + n * g) ≡ x [ZMOD (p ^ e : ℕ)]) =
      (Finset.range r).biUnion fun j =>
        ((Finset.range (p ^ e)).filter
            (fun q => w (s + (j + q * r) * g) ≡ x [ZMOD (p ^ e : ℕ)])).image
          (fun q => j + q * r) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hn, hmod⟩
      refine ⟨n % r, Nat.mod_lt n hr_pos, n / r, ?_, ?_⟩
      · have hdiv := Nat.div_add_mod n r
        have hcomm := Nat.mul_comm (n / r) r
        have hlt : n / r * r < p ^ e * r := by omega
        exact ⟨Nat.lt_of_mul_lt_mul_right hlt, by rwa [show n % r + n / r * r = n by omega]⟩
      · have hdiv := Nat.div_add_mod n r
        have hcomm := Nat.mul_comm (n / r) r
        omega
    · rintro ⟨j, hj, q, ⟨hq, hmod⟩, rfl⟩
      exact ⟨by nlinarith, hmod⟩
  change ((Finset.range (p ^ e * r)).filter
      (fun n => w (s + n * g) ≡ x [ZMOD (p ^ e : ℕ)])).card = r
  rw [hbij, Finset.card_biUnion]
  · have hcard1 : ∀ j ∈ Finset.range r,
        (((Finset.range (p ^ e)).filter
            (fun q => w (s + (j + q * r) * g) ≡ x [ZMOD (p ^ e : ℕ)])).image
          (fun q => j + q * r)).card = 1 := by
      intro j _
      rw [Finset.card_image_of_injective _ (fun q₁ q₂ h => by
        have hmul : q₁ * r = q₂ * r := by omega
        exact Nat.eq_of_mul_eq_mul_right hr_pos hmul)]
      have hvel_j := (velez_uniformlyDistributed_subsequence hw he hb hud (s + j * g)).1 x
      -- Map `q ↦ (q * g') % p^e` is a bijection on `Finset.range (p^e)`.
      have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
      have hbij_q : ((Finset.range (p ^ e)).filter
          (fun q => w (s + (j + q * r) * g) ≡ x [ZMOD (p ^ e : ℕ)])).card =
          ((Finset.range (p ^ e)).filter
            (fun t => w (s + j * g + t * E) ≡ x [ZMOD (p ^ e : ℕ)])).card := by
        apply Finset.card_bij (fun q _ => (q * g') % p ^ e)
        · intro q hq
          rw [Finset.mem_filter, Finset.mem_range] at hq ⊢
          refine ⟨Nat.mod_lt _ hpe_pos, ?_⟩
          have hidx : s + (j + q * r) * g = (s + j * g) + (q * g') * E := by
            calc s + (j + q * r) * g = s + j * g + q * (r * g) := by ring
              _ = s + j * g + q * (g' * E) := by rw [hrg_eq]
              _ = s + j * g + (q * g') * E := by ring
          have hdiv : (q * g') % p ^ e + (q * g' / p ^ e) * p ^ e = q * g' := by
            have := Nat.div_add_mod (q * g') (p ^ e); linarith
          have hshift := hper_E (s + j * g) ((q * g') % p ^ e) (q * g' / p ^ e)
          rw [hdiv] at hshift
          rw [hidx] at hq
          exact hshift.symm.trans hq.2
        · intro q₁ hq₁ q₂ hq₂ heq
          rw [Finset.mem_filter, Finset.mem_range] at hq₁ hq₂
          have hmod : q₁ * g' ≡ q₂ * g' [MOD p ^ e] := heq
          have hmod_q : q₁ ≡ q₂ [MOD p ^ e] :=
            Nat.ModEq.cancel_right_of_coprime hcop_g'p.symm hmod
          rw [Nat.ModEq, Nat.mod_eq_of_lt hq₁.1, Nat.mod_eq_of_lt hq₂.1] at hmod_q
          exact hmod_q
        · intro t ht
          rw [Finset.mem_filter, Finset.mem_range] at ht
          have hunit : IsUnit (g' : ZMod (p ^ e)) :=
            (ZMod.isUnit_iff_coprime g' (p ^ e)).mpr hcop_g'p
          obtain ⟨ug, hug⟩ := hunit
          let q0 : ZMod (p ^ e) := (t : ZMod (p ^ e)) * (ug⁻¹ : (ZMod (p ^ e))ˣ)
          have hq0_mul : (q0.val * g') % p ^ e = t := by
            have hz : ((q0.val * g' : ℕ) : ZMod (p ^ e)) = (t : ZMod (p ^ e)) := by
              rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hug]
              dsimp [q0]
              rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
            have hval := congrArg ZMod.val hz
            rw [ZMod.val_natCast, ZMod.val_natCast_of_lt ht.1] at hval
            exact hval
          refine ⟨q0.val, ?_, hq0_mul⟩
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨ZMod.val_lt q0, ?_⟩
          have hidx : s + (j + q0.val * r) * g = (s + j * g) + (q0.val * g') * E := by
            calc s + (j + q0.val * r) * g = s + j * g + q0.val * (r * g) := by ring
              _ = s + j * g + q0.val * (g' * E) := by rw [hrg_eq]
              _ = s + j * g + (q0.val * g') * E := by ring
          have hdiv : t + (q0.val * g' / p ^ e) * p ^ e = q0.val * g' := by
            have := Nat.div_add_mod (q0.val * g') (p ^ e); linarith
          have hshift := hper_E (s + j * g) t (q0.val * g' / p ^ e)
          rw [hdiv] at hshift
          rw [hidx]
          exact hshift.trans ht.2
      rw [hbij_q]
      exact hvel_j
    rw [Finset.sum_congr rfl hcard1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  · intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [Finset.mem_image] at hn₁ hn₂
    rcases hn₁ with ⟨q₁, _, rfl⟩
    rcases hn₂ with ⟨q₂, _, heq⟩
    have hmod := congrArg (· % r) heq
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod
    exact hne hmod.symm

end

end MetaMathlibExt
