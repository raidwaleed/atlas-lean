/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Basic
public import MathlibExt.NumberTheory.Recurrences.CircuitArray
public import MathlibExt.NumberTheory.Recurrences.CircuitArrayM
public import MathlibExt.NumberTheory.Recurrences.CircuitArrayMRowZero
public import MathlibExt.NumberTheory.Recurrences.CircuitArrayRecursionsCircuitArrayMRowTwo
public import MathlibExt.NumberTheory.Recurrences.CircuitArrayXRowOne
public import MathlibExt.NumberTheory.Recurrences.CircuitArrayXColumnRecursion
public import MathlibExt.NumberTheory.Recurrences.CircuitArrayXSmallEntries
public import MathlibExt.NumberTheory.Recurrences.CircuitArrayRecursionsAnnihilatesSeqSumProdAndMul

import Mathlib.Tactic.Ring

/-!
Statements from Evans and Hendel on recursions of the rows of the circuit array: Section 3
(annihilators). A polynomial `p = ∑ aᵢ Xⁱ` acts on a sequence `G : ℕ → K` through the translation
operator `E(G_s) = G_{s+1}` as `(p(E) G)_s = ∑ aᵢ G_{s+i}`.

This module proves the remaining statement `MetaMathlibExt.annihilatesSeq_X_sub_C_pow`
(Lemma 3.7, part (i)) from `WantedExt.NumberTheory.Recurrences.CircuitArrayRecursionsWanted`.
-/

namespace MetaMathlibExt

@[expose] public section

open Polynomial

/-- The left-shift linear endomorphism `E(G)_s = G_{s+1}` on sequences `ℕ → K`. -/
private def shiftEnd (K : Type*) [Semiring K] : Module.End K (ℕ → K) where
  toFun G s := G (s + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma shiftEnd_pow_apply {K : Type*} [Semiring K] (i : ℕ) (G : ℕ → K) (s : ℕ) :
    ((shiftEnd K) ^ i) G s = G (s + i) := by
  induction i generalizing s with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ((shiftEnd K) ^ i) G (s + 1) = G (s + (i + 1))
    rw [ih]
    ring_nf

private lemma aeval_shiftEnd_apply {K : Type*} [CommSemiring K] (p : K[X]) (G : ℕ → K) (s : ℕ) :
    (Polynomial.aeval (shiftEnd K) p) G s = p.sum (fun i a => a * G (s + i)) := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, LinearMap.sum_apply, Finset.sum_apply,
    mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
    Pi.smul_apply, smul_eq_mul, shiftEnd_pow_apply, Polynomial.sum_def]

/-- **The operator $E - c$ annihilates the powers of $c$.** Let $K$ be a field, $c \in K$, and let
$E$ be the translation operator $E(G_s) = G_{s+1}$ on sequences $G \colon \mathbb{N} \to K$. Then
the operator $E - c$, that is, $p(E)$ for the polynomial $p = X - c \in K[X]$, annihilates the
sequence $s \mapsto c^s$.

Source: Emily J. Evans and Russell Jay Hendel, *Recursions and Characteristic Polynomials of the
Rows of the Circuit Array*, Fibonacci Quarterly 62 (2024), Article 62-4/hendel08232024rev2,
Lemma 3.7 (`fq-2024-hendel08232024rev2-lem-3.7`), part (i). -/
public theorem annihilatesSeq_X_sub_C_pow {K : Type*} [Field K] (c : K) :
    AnnihilatesSeq (X - C c) (fun s => c ^ s) := by
  intro s
  rw [← aeval_shiftEnd_apply]
  simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, shiftEnd, LinearMap.coe_mk,
    AddHom.coe_mk, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [pow_succ']
  ring

end

end MetaMathlibExt
