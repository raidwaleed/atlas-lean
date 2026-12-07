/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.PowerSeries.Inverse

public import MathlibExt.NumberTheory.SquareRepresentationCongruences
public import MathlibExt.NumberTheory.SquareRepresentationWindow
public import MathlibExt.NumberTheory.SquareTriangularRepresentationDivisibility
public import MathlibExt.NumberTheory.TriangularRepresentationWindow
public import MathlibExt.NumberTheory.SquaresTriangularRepresentationsSumOfSquaresRepCountIntegerRoot
public import MathlibExt.NumberTheory.SquaresTriangularRepresentationsRepCountNeZeroOfWindow

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Composition formula and recurrence for triangular representation numbers

This module proves the remaining two `theorem_wanted` statements from
`WantedExt.NumberTheory.SquaresTriangularRepresentationsWanted` (Alegri and Christopher,
*On Formulas, Recurrences, and Congruences for Representations of Integers as Sums of
Squares and Triangular Numbers*, INTEGERS 26 (2026), Article A93):

* `MetaMathlibExt.sumOfTriangularRepCount_eq_sum_compositions` (Theorem 2)
* `MetaMathlibExt.sumOfTriangularRepCount_succ` (Corollary 1, second recurrence)

The key algebraic input is Gauss's triangular theta product identity
$\psi(q) \prod_{m=1}^{D} (1 - q^{2m-1}) \equiv \prod_{m=1}^{D} (1 - q^{2m}) \pmod{q^{D+1}}$,
proved via the finite $q$-binomial specialization of the Jacobi triple product in
`(PowerSeries ℚ)[Z]`. Formal logarithmic differentiation yields the recurrence for
$t_k(n)$, and expanding $\exp(k \log \psi(q))$ over compositions of $n$ yields the
composition formula.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Triangular representation numbers with one summand.** For an integer $k$, let $t_k(n)$ be the
coefficient of $q^n$ in $\psi(q)^k$, where $\psi(q) = \sum_{m \ge 0} q^{m(m+1)/2}$. Then for every
natural number $n$, $t_1(n)$ equals the coefficient of $q^n$ in $\psi(q)$.

Source: Alegri and Christopher, *On Formulas, Recurrences, and Congruences for
Representations of Integers as Sums of Squares and Triangular Numbers*, INTEGERS
26 (2026), Article A93, Section 1. -/
public theorem sumOfTriangularRepCount_one (n : ℕ) :
    sumOfTriangularRepCount 1 n = PowerSeries.coeff n triangularThetaSeries := by
  simp [sumOfTriangularRepCount]

/-- **Logarithmic coefficients of the triangular theta series.** For a natural number $n$, let
$b_n$ be the rational number
$b_n = \sum_{d \mid n,\ n/d \text{ odd}} 1/d - \sum_{d \mid n,\ n/d \text{ even}} 1/d$, where $d$
runs over the positive divisors of $n$; for $n = 0$ the sums are taken to be empty, so $b_0 = 0$.

With $\psi(q) = \sum_{m \ge 0} q^{m(m+1)/2}$, the expansion
$\log \psi(q) = \sum_{m \ge 1} \log(1 - q^{2m}) - \sum_{m \ge 1} \log(1 - q^{2m-1})$ in the proof
of Theorem 2 shows that $b_n$ is the coefficient of $q^n$ in $\log \psi(q)$. The printed formula
of Theorem 2 has the parity condition on $d$ instead of $n/d$, which gives $b_2 = 1/2$ instead
of $-1/2$.

Source: Alegri and Christopher, *On Formulas, Recurrences, and Congruences for
Representations of Integers as Sums of Squares and Triangular Numbers*, INTEGERS
26 (2026), Article A93, Theorem 2 and its proof. -/
public def triangularLogCoeff (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors, if Odd (n / d) then (1 : ℚ) / d else -((1 : ℚ) / d)

/-- **First logarithmic coefficients of the triangular theta series.** The logarithmic
coefficients $b_n$ of the triangular theta series satisfy $b_1 = 1$, $b_2 = -1/2$ and
$b_3 = 4/3$; this matches the expansion
$\log(1 + q + q^3 + \cdots) = q - q^2/2 + 4q^3/3 + \cdots$.

Source: Alegri and Christopher, *On Formulas, Recurrences, and Congruences for
Representations of Integers as Sums of Squares and Triangular Numbers*, INTEGERS
26 (2026), Article A93, Theorem 2 and its proof. -/
public theorem triangularLogCoeff_small :
    triangularLogCoeff 1 = 1 ∧ triangularLogCoeff 2 = -1 / 2 ∧
      triangularLogCoeff 3 = 4 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [triangularLogCoeff]
    decide +kernel

namespace TriangularLogProof

open Finset

private abbrev QPS := PowerSeries ℚ
private noncomputable abbrev q : QPS := PowerSeries.X

private lemma isUnit_mul_inv {a : QPS} (h : IsUnit a) : a * (h.unit⁻¹ : QPS) = 1 := by
  rw [h.unit_spec]
  exact PowerSeries.mul_inv_cancel a (PowerSeries.isUnit_iff_constantCoeff.mp h).ne_zero

private lemma isUnit_inv_mul {a : QPS} (h : IsUnit a) : (h.unit⁻¹ : QPS) * a = 1 := by
  rw [h.unit_spec]
  exact PowerSeries.inv_mul_cancel a (PowerSeries.isUnit_iff_constantCoeff.mp h).ne_zero

private noncomputable def psiQ : QPS :=
  PowerSeries.map (Int.castRingHom ℚ) triangularThetaSeries

private lemma coeff_psiQ (n : ℕ) :
    PowerSeries.coeff n psiQ =
      (((Finset.range (n + 1)).filter fun m => m * (m + 1) / 2 = n).card : ℚ) := by
  simp only [psiQ, PowerSeries.coeff_map, triangularThetaSeries, PowerSeries.coeff_mk,
    Int.coe_castRingHom, Int.cast_natCast]

private lemma coeff_psiQ_zero : PowerSeries.coeff 0 psiQ = 1 := by
  rw [psiQ, PowerSeries.coeff_map, coeff_triangularThetaSeries_small.1, map_one]

private lemma isUnit_psiQ : IsUnit psiQ := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_psiQ_zero]
  exact isUnit_one

private lemma sumOfTriangularRepCount_cast (k : ℤ) (n : ℕ) :
    (sumOfTriangularRepCount k n : ℚ) =
      PowerSeries.coeff n ((isUnit_psiQ.unit ^ k : QPSˣ) : QPS) := by
  let f := PowerSeries.map (Int.castRingHom ℚ)
  have hu : Units.map f.toMonoidHom isUnit_triangularThetaSeries.unit = isUnit_psiQ.unit := by
    apply Units.ext
    simp [f, psiQ]
  rw [sumOfTriangularRepCount]
  change (Int.castRingHom ℚ) (PowerSeries.coeff n
    ((isUnit_triangularThetaSeries.unit ^ k : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) = _
  rw [← PowerSeries.coeff_map]
  change PowerSeries.coeff n (f ((isUnit_triangularThetaSeries.unit ^ k : (PowerSeries ℤ)ˣ) :
    PowerSeries ℤ)) = _
  rw [show f ((isUnit_triangularThetaSeries.unit ^ k : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      ((Units.map f.toMonoidHom (isUnit_triangularThetaSeries.unit ^ k) : QPSˣ) : QPS) from rfl,
    map_zpow, hu]

/-! #### Finite $q$-binomial Jacobi triple product specialization -/

private noncomputable def qProd (n : ℕ) : QPS :=
  ∏ j ∈ range n, (1 - q ^ (2 * (j + 1)))

private lemma qProd_zero : qProd 0 = 1 := by simp [qProd]

private lemma qProd_succ (n : ℕ) : qProd (n + 1) = qProd n * (1 - q ^ (2 * (n + 1))) := by
  rw [qProd, prod_range_succ]; rfl

private lemma isUnit_one_sub_q_pow {r : ℕ} (hr : 1 ≤ r) : IsUnit (1 - q ^ r) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow,
    PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  exact isUnit_one

private lemma isUnit_qProd (n : ℕ) : IsUnit (qProd n) := by
  induction n with
  | zero => rw [qProd_zero]; exact isUnit_one
  | succ n ih => rw [qProd_succ]; exact ih.mul (isUnit_one_sub_q_pow (by omega))

private noncomputable def qProdInv (n : ℕ) : QPS := ((isUnit_qProd n).unit⁻¹ : QPS)

private lemma qProd_mul_inv (n : ℕ) : qProd n * qProdInv n = 1 := isUnit_mul_inv (isUnit_qProd n)

private lemma qProd_inv_mul (n : ℕ) : qProdInv n * qProd n = 1 := isUnit_inv_mul (isUnit_qProd n)

private lemma qProd_ne_zero (n : ℕ) : qProd n ≠ 0 := (isUnit_qProd n).ne_zero

private noncomputable def jacobiPoly (N : ℕ) : Polynomial QPS :=
  (∏ j ∈ range N, (1 + Polynomial.C (q ^ (2 * j + 1)) * Polynomial.X)) *
    (∏ j ∈ range N, (Polynomial.X + Polynomial.C (q ^ (2 * j + 1))))

private lemma jacobiPoly_natDegree_le (N : ℕ) : (jacobiPoly N).natDegree ≤ 2 * N := by
  have h1 : ∀ n : ℕ,
      (∏ j ∈ range n, (1 + Polynomial.C (q ^ (2 * j + 1)) * Polynomial.X)).natDegree ≤ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      have hlin : (1 + Polynomial.C (q ^ (2 * n + 1)) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le (1 : Polynomial QPS)
          (Polynomial.C (q ^ (2 * n + 1)) * Polynomial.X)).trans ?_
        rw [Polynomial.natDegree_one, max_le_iff]
        refine ⟨Nat.zero_le 1, ?_⟩
        refine (Polynomial.natDegree_mul_le (p := Polynomial.C (q ^ (2 * n + 1)))
          (q := Polynomial.X)).trans ?_
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add]
      exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih hlin)
  have h2 : ∀ n : ℕ,
      (∏ j ∈ range n, (Polynomial.X + Polynomial.C (q ^ (2 * j + 1)))).natDegree ≤ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      have hlin : (Polynomial.X + Polynomial.C (q ^ (2 * n + 1))).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le Polynomial.X
          (Polynomial.C (q ^ (2 * n + 1)))).trans ?_
        rw [Polynomial.natDegree_X, Polynomial.natDegree_C, max_le_iff]
        exact ⟨le_rfl, Nat.zero_le 1⟩
      exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih hlin)
  have hmul := Polynomial.natDegree_mul_le
    (p := ∏ j ∈ range N, (1 + Polynomial.C (q ^ (2 * j + 1)) * Polynomial.X))
    (q := ∏ j ∈ range N, (Polynomial.X + Polynomial.C (q ^ (2 * j + 1))))
  have hsum : (jacobiPoly N).natDegree ≤ N + N := hmul.trans (Nat.add_le_add (h1 N) (h2 N))
  omega

private lemma jacobiPoly_coeff_zero (N : ℕ) : (jacobiPoly N).coeff 0 = q ^ (N ^ 2) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, jacobiPoly, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_prod]
  have h1 : ∏ j ∈ range N, (1 + Polynomial.C (q ^ (2 * j + 1)) * Polynomial.X).eval 0 = 1 := by
    apply Finset.prod_eq_one
    intro j _
    simp
  have hsum : ∑ j ∈ range N, (2 * j + 1) = N ^ 2 := by
    clear h1
    induction N with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  have h2 : ∏ j ∈ range N, (Polynomial.X + Polynomial.C (q ^ (2 * j + 1))).eval 0 =
      q ^ (N ^ 2) := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    rw [Finset.prod_pow_eq_pow_sum, hsum]
  rw [h1, h2, one_mul]

private lemma jacobiPoly_functional_eq (N : ℕ) (hN : 1 ≤ N) :
    (jacobiPoly N).comp (Polynomial.C (q ^ 2) * Polynomial.X) *
        (Polynomial.X + Polynomial.C (q ^ (2 * N - 1))) =
      Polynomial.C (q ^ (2 * N - 1)) * (1 + Polynomial.C (q ^ (2 * N + 1)) * Polynomial.X) *
        jacobiPoly N := by
  let A (N : ℕ) : Polynomial QPS :=
    ∏ j ∈ range N, (1 + Polynomial.C (q ^ (2 * j + 1)) * Polynomial.X)
  let B (N : ℕ) : Polynomial QPS :=
    ∏ j ∈ range N, (Polynomial.X + Polynomial.C (q ^ (2 * j + 1)))
  have hA : (A N).comp (Polynomial.C (q ^ 2) * Polynomial.X) *
        (1 + Polynomial.C q * Polynomial.X) =
      (1 + Polynomial.C (q ^ (2 * N + 1)) * Polynomial.X) * A N := by
    have hlhs : (A N).comp (Polynomial.C (q ^ 2) * Polynomial.X) =
        ∏ j ∈ range N, (1 + Polynomial.C (q ^ (2 * (j + 1) + 1)) * Polynomial.X) := by
      dsimp only [A]
      rw [Polynomial.prod_comp]
      apply Finset.prod_congr rfl
      intro j _
      rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.X_comp, ← mul_assoc, ← map_mul, ← pow_add,
        show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega]
    rw [hlhs]
    have h1 := Finset.prod_range_succ'
      (fun j => 1 + Polynomial.C (q ^ (2 * j + 1)) * Polynomial.X) N
    have h2 := Finset.prod_range_succ
      (fun j => 1 + Polynomial.C (q ^ (2 * j + 1)) * Polynomial.X) N
    dsimp only [A]
    calc (∏ j ∈ range N, (1 + Polynomial.C (q ^ (2 * (j + 1) + 1)) * Polynomial.X)) *
            (1 + Polynomial.C q * Polynomial.X)
        = ∏ j ∈ range (N + 1), (1 + Polynomial.C (q ^ (2 * j + 1)) * Polynomial.X) := by
          simpa using h1.symm
      _ = (∏ j ∈ range N, (1 + Polynomial.C (q ^ (2 * j + 1)) * Polynomial.X)) *
            (1 + Polynomial.C (q ^ (2 * N + 1)) * Polynomial.X) := h2
      _ = _ := mul_comm _ _
  have hB : (B N).comp (Polynomial.C (q ^ 2) * Polynomial.X) *
        (Polynomial.X + Polynomial.C (q ^ (2 * N - 1))) =
      Polynomial.C (q ^ (2 * N - 1)) * (1 + Polynomial.C q * Polynomial.X) * B N := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    dsimp only [B]
    rw [Polynomial.prod_comp, Finset.prod_range_succ', Finset.prod_range_succ]
    have h0 : (Polynomial.X + Polynomial.C (q ^ (2 * 0 + 1))).comp
        (Polynomial.C (q ^ 2) * Polynomial.X) =
        Polynomial.C q * (1 + Polynomial.C q * Polynomial.X) := by
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      simp only [mul_zero, zero_add, pow_one, sq, map_mul]
      ring
    have hrest : ∏ j ∈ range M, (Polynomial.X + Polynomial.C (q ^ (2 * (j + 1) + 1))).comp
          (Polynomial.C (q ^ 2) * Polynomial.X) =
        Polynomial.C (q ^ (2 * M)) *
          ∏ j ∈ range M, (Polynomial.X + Polynomial.C (q ^ (2 * j + 1))) := by
      have hterm : ∀ j ∈ range M,
          (Polynomial.X + Polynomial.C (q ^ (2 * (j + 1) + 1))).comp
            (Polynomial.C (q ^ 2) * Polynomial.X) =
          Polynomial.C (q ^ 2) * (Polynomial.X + Polynomial.C (q ^ (2 * j + 1))) := by
        intro j _
        rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
          mul_add (Polynomial.C (q ^ 2)), ← Polynomial.C_mul, ← pow_add]
        congr 3; omega
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← map_pow, ← pow_mul]
    rw [h0, hrest]
    have hpow : Polynomial.C (q ^ (2 * M)) * Polynomial.C q =
        Polynomial.C (q ^ (2 * (M + 1) - 1)) := by
      rw [← map_mul, ← pow_succ, show 2 * M + 1 = 2 * (M + 1) - 1 by omega]
    have hlast : 2 * M + 1 = 2 * (M + 1) - 1 := by omega
    rw [hlast]
    calc Polynomial.C (q ^ (2 * M)) *
            (∏ x ∈ range M, (Polynomial.X + Polynomial.C (q ^ (2 * x + 1)))) *
            (Polynomial.C q * (1 + Polynomial.C q * Polynomial.X)) *
            (Polynomial.X + Polynomial.C (q ^ (2 * (M + 1) - 1)))
        = (Polynomial.C (q ^ (2 * M)) * Polynomial.C q) *
            (1 + Polynomial.C q * Polynomial.X) *
            ((∏ x ∈ range M, (Polynomial.X + Polynomial.C (q ^ (2 * x + 1)))) *
              (Polynomial.X + Polynomial.C (q ^ (2 * (M + 1) - 1)))) := by ring
      _ = _ := by rw [hpow]
  have hfac_ne : (1 + Polynomial.C q * Polynomial.X : Polynomial QPS) ≠ 0 := by
    intro h
    have hc := congrArg (fun p => p.coeff 0) h
    simp at hc
  apply mul_right_cancel₀ hfac_ne
  change (A N * B N).comp (Polynomial.C (q ^ 2) * Polynomial.X) *
      (Polynomial.X + Polynomial.C (q ^ (2 * N - 1))) *
      (1 + Polynomial.C q * Polynomial.X) =
    Polynomial.C (q ^ (2 * N - 1)) * (1 + Polynomial.C (q ^ (2 * N + 1)) * Polynomial.X) *
      (A N * B N) * (1 + Polynomial.C q * Polynomial.X)
  rw [Polynomial.mul_comp]
  calc (A N).comp (Polynomial.C (q ^ 2) * Polynomial.X) *
          (B N).comp (Polynomial.C (q ^ 2) * Polynomial.X) *
          (Polynomial.X + Polynomial.C (q ^ (2 * N - 1))) *
          (1 + Polynomial.C q * Polynomial.X)
      = ((A N).comp (Polynomial.C (q ^ 2) * Polynomial.X) * (1 + Polynomial.C q * Polynomial.X)) *
          ((B N).comp (Polynomial.C (q ^ 2) * Polynomial.X) *
            (Polynomial.X + Polynomial.C (q ^ (2 * N - 1)))) := by ring
    _ = ((1 + Polynomial.C (q ^ (2 * N + 1)) * Polynomial.X) * A N) *
          (Polynomial.C (q ^ (2 * N - 1)) * (1 + Polynomial.C q * Polynomial.X) * B N) := by
        rw [hA, hB]
    _ = _ := by ring

private lemma coeff_comp_C_mul_X (p : Polynomial QPS) (c : QPS) (k : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff k = c ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ih₁, ih₂, Polynomial.coeff_add, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial]
    by_cases h : n = k
    · subst h; simp [mul_comm]
    · simp [Polynomial.coeff_monomial, h]

private lemma jacobiPoly_coeff_formula (N : ℕ) (hN : 1 ≤ N) :
    ∀ k ≤ 2 * N, qProd k * qProd (2 * N - k) * (jacobiPoly N).coeff k =
      qProd (2 * N) * q ^ ((k - N : ℤ).natAbs ^ 2) := by
  intro k hk
  induction k with
  | zero =>
    rw [qProd_zero, one_mul, Nat.sub_zero, jacobiPoly_coeff_zero]
    simp [Int.natAbs_neg]
  | succ k ih =>
    have hih := ih (by omega)
    have hfe := congrArg (fun p => p.coeff (k + 1)) (jacobiPoly_functional_eq N hN)
    have hlhs : ((jacobiPoly N).comp (Polynomial.C (q ^ 2) * Polynomial.X) *
          (Polynomial.X + Polynomial.C (q ^ (2 * N - 1)))).coeff (k + 1) =
        q ^ (2 * k) * (jacobiPoly N).coeff k +
          q ^ (2 * N - 1) * q ^ (2 * (k + 1)) * (jacobiPoly N).coeff (k + 1) := by
      rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
        coeff_comp_C_mul_X, coeff_comp_C_mul_X, ← pow_mul, ← pow_mul]
      ring
    have hrhs : (Polynomial.C (q ^ (2 * N - 1)) *
          (1 + Polynomial.C (q ^ (2 * N + 1)) * Polynomial.X) * jacobiPoly N).coeff (k + 1) =
        q ^ (2 * N - 1) * (jacobiPoly N).coeff (k + 1) +
          q ^ (2 * N - 1) * q ^ (2 * N + 1) * (jacobiPoly N).coeff k := by
      have hre : Polynomial.C (q ^ (2 * N - 1)) *
            (1 + Polynomial.C (q ^ (2 * N + 1)) * Polynomial.X) * jacobiPoly N =
          Polynomial.C (q ^ (2 * N - 1)) * jacobiPoly N +
            Polynomial.C (q ^ (2 * N - 1) * q ^ (2 * N + 1)) * (jacobiPoly N * Polynomial.X) := by
        rw [map_mul]; ring
      rw [hre, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_mul_X]
    rw [hlhs, hrhs] at hfe
    have hstep : q ^ (2 * N - 1) * (1 - q ^ (2 * (k + 1))) * (jacobiPoly N).coeff (k + 1) =
        q ^ (2 * k) * (1 - q ^ (2 * (2 * N - k))) * (jacobiPoly N).coeff k := by
      have h4N : q ^ (2 * N - 1) * q ^ (2 * N + 1) = q ^ (2 * k) * q ^ (2 * (2 * N - k)) := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      linear_combination -hfe - (jacobiPoly N).coeff k * h4N
    have hq_ne : q ^ (2 * N - 1) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    apply mul_left_cancel₀ hq_ne
    have hqp_sub : qProd (2 * N - (k + 1)) * (1 - q ^ (2 * (2 * N - k))) = qProd (2 * N - k) := by
      have hsub : 2 * N - k = (2 * N - (k + 1)) + 1 := by omega
      conv_rhs => rw [hsub, qProd_succ]
      rw [← hsub]
    have hexp : 2 * N - 1 + ((k + 1 : ℕ) - (N : ℤ)).natAbs ^ 2 =
        2 * k + ((k : ℤ) - (N : ℤ)).natAbs ^ 2 := by
      zify
      have hN1 : ((2 * N - 1 : ℕ) : ℤ) = 2 * (N : ℤ) - 1 := by omega
      rw [sq_abs, sq_abs, hN1]
      ring
    calc q ^ (2 * N - 1) * (qProd (k + 1) * qProd (2 * N - (k + 1)) * (jacobiPoly N).coeff (k + 1))
        = qProd k * qProd (2 * N - (k + 1)) *
            (q ^ (2 * N - 1) * (1 - q ^ (2 * (k + 1))) * (jacobiPoly N).coeff (k + 1)) := by
          rw [qProd_succ]; ring
      _ = qProd k * qProd (2 * N - (k + 1)) *
            (q ^ (2 * k) * (1 - q ^ (2 * (2 * N - k))) * (jacobiPoly N).coeff k) := by
          rw [hstep]
      _ = q ^ (2 * k) * (qProd k * (qProd (2 * N - (k + 1)) * (1 - q ^ (2 * (2 * N - k)))) *
            (jacobiPoly N).coeff k) := by ring
      _ = q ^ (2 * k) * (qProd k * qProd (2 * N - k) * (jacobiPoly N).coeff k) := by
          rw [hqp_sub]
      _ = q ^ (2 * k) * (qProd (2 * N) * q ^ ((k - N : ℤ).natAbs ^ 2)) := by rw [hih]
      _ = qProd (2 * N) * q ^ (2 * k + ((k : ℤ) - (N : ℤ)).natAbs ^ 2) := by
          rw [pow_add]; ring
      _ = qProd (2 * N) * q ^ (2 * N - 1 + ((k + 1 : ℕ) - (N : ℤ)).natAbs ^ 2) := by
          rw [hexp]
      _ = q ^ (2 * N - 1) * (qProd (2 * N) * q ^ (((k + 1 : ℕ) - (N : ℤ)).natAbs ^ 2)) := by
          rw [pow_add]; ring

private lemma jacobi_eval_q_identity (N : ℕ) (hN : 1 ≤ N) :
    2 * (1 + q ^ (2 * N)) * (∏ j ∈ range (N - 1), (1 + q ^ (2 * (j + 1))) ^ 2) =
      ∑ k ∈ range (2 * N + 1),
        (qProd (2 * N) * qProdInv k * qProdInv (2 * N - k)) *
          q ^ (((k - N : ℤ) * (k - N + 1)).toNat) := by
  have hqN_ne : q ^ N ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  apply mul_left_cancel₀ hqN_ne
  have heval_prod : (jacobiPoly N).eval q =
      q ^ N * (2 * (1 + q ^ (2 * N)) * (∏ j ∈ range (N - 1), (1 + q ^ (2 * (j + 1))) ^ 2)) := by
    rw [jacobiPoly, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h1 : ∏ j ∈ range (M + 1), (1 + Polynomial.C (q ^ (2 * j + 1)) * Polynomial.X).eval q =
        (∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))) * (1 + q ^ (2 * (M + 1))) := by
      rw [Finset.prod_range_succ]
      congr 1
      · apply Finset.prod_congr rfl
        intro j _
        simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, ← pow_succ]
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
      · simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, ← pow_succ]
        rw [show 2 * M + 1 + 1 = 2 * (M + 1) by omega]
    have h2 : ∏ j ∈ range (M + 1), (Polynomial.X + Polynomial.C (q ^ (2 * j + 1))).eval q =
        q ^ (M + 1) * (2 * ∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))) := by
      have hterm : ∀ j ∈ range (M + 1),
          (Polynomial.X + Polynomial.C (q ^ (2 * j + 1))).eval q = q * (1 + q ^ (2 * j)) := by
        intro j _
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        rw [mul_add, mul_one, ← pow_succ']
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, Finset.prod_range_succ']
      simp only [mul_zero, pow_zero]
      have h11 : (1 : QPS) + 1 = 2 := by ring
      rw [h11]
      ring
    rw [h1, h2]
    have hsq : (∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))) *
          (∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))) =
        ∏ j ∈ range M, (1 + q ^ (2 * (j + 1))) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _; ring
    simp only [Nat.add_sub_cancel]
    calc (∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))) * (1 + q ^ (2 * (M + 1))) *
            (q ^ (M + 1) * (2 * ∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))))
        = q ^ (M + 1) * (2 * (1 + q ^ (2 * (M + 1))) *
            ((∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))) *
              (∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))))) := by ring
      _ = _ := by rw [hsq]
  have heval_sum : (jacobiPoly N).eval q =
      ∑ k ∈ range (2 * N + 1), (jacobiPoly N).coeff k * q ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (jacobiPoly_natDegree_le N))]
  have hterm : ∀ k ∈ range (2 * N + 1),
      (jacobiPoly N).coeff k * q ^ k =
        q ^ N * ((qProd (2 * N) * qProdInv k * qProdInv (2 * N - k)) *
          q ^ (((k - N : ℤ) * (k - N + 1)).toNat)) := by
    intro k hk
    have hk' : k ≤ 2 * N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hf := jacobiPoly_coeff_formula N hN k hk'
    have hck : (jacobiPoly N).coeff k =
        qProd (2 * N) * qProdInv k * qProdInv (2 * N - k) * q ^ ((k - N : ℤ).natAbs ^ 2) := by
      have h1 : (qProd k * qProd (2 * N - k)) * qProdInv k * qProdInv (2 * N - k) = 1 := by
        calc _ = (qProd k * qProdInv k) * (qProd (2 * N - k) * qProdInv (2 * N - k)) := by ring
          _ = 1 := by rw [qProd_mul_inv, qProd_mul_inv, one_mul]
      calc (jacobiPoly N).coeff k
          = ((qProd k * qProd (2 * N - k)) * qProdInv k * qProdInv (2 * N - k)) *
              (jacobiPoly N).coeff k := by rw [h1, one_mul]
        _ = (qProd k * qProd (2 * N - k) * (jacobiPoly N).coeff k) *
              qProdInv k * qProdInv (2 * N - k) := by ring
        _ = (qProd (2 * N) * q ^ ((k - N : ℤ).natAbs ^ 2)) *
              qProdInv k * qProdInv (2 * N - k) := by rw [hf]
        _ = _ := by ring
    have hexp : (k - N : ℤ).natAbs ^ 2 + k = N + ((k - N : ℤ) * (k - N + 1)).toNat := by
      have hnn : 0 ≤ (k - N : ℤ) * (k - N + 1) := by
        rcases le_or_gt (N : ℤ) (k : ℤ) with h | h
        · exact mul_nonneg (by omega) (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      zify
      rw [Int.toNat_of_nonneg hnn, sq_abs]
      ring
    rw [hck]
    calc qProd (2 * N) * qProdInv k * qProdInv (2 * N - k) *
            q ^ ((k - N : ℤ).natAbs ^ 2) * q ^ k
        = qProd (2 * N) * qProdInv k * qProdInv (2 * N - k) *
            q ^ ((k - N : ℤ).natAbs ^ 2 + k) := by rw [pow_add]; ring
      _ = qProd (2 * N) * qProdInv k * qProdInv (2 * N - k) *
            q ^ (N + ((k - N : ℤ) * (k - N + 1)).toNat) := by rw [hexp]
      _ = _ := by rw [pow_add]; ring
  rw [← heval_prod, heval_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl hterm

/-! #### Passing to Gauss's triangular theta product modulo $q^{D+1}$ -/

private lemma q_pow_dvd_prod_sub {M n : ℕ} (hM : M ≤ n) :
    q ^ (2 * (M + 1)) ∣ qProd n - qProd M := by
  have hsplit : qProd n = qProd M * ∏ j ∈ Finset.Ico M n, (1 - q ^ (2 * (j + 1))) := by
    simp only [qProd]
    rw [← Finset.prod_range_mul_prod_Ico _ hM]
  rw [hsplit]
  have hsub : qProd M * (∏ j ∈ Finset.Ico M n, (1 - q ^ (2 * (j + 1)))) - qProd M =
      qProd M * ((∏ j ∈ Finset.Ico M n, (1 - q ^ (2 * (j + 1)))) - 1) := by ring
  rw [hsub]
  refine dvd_mul_of_dvd_right ?_ _
  have hdvd_one : ∀ s : Finset ℕ, (∀ j ∈ s, M ≤ j) →
      q ^ (2 * (M + 1)) ∣ (∏ j ∈ s, (1 - q ^ (2 * (j + 1)))) - 1 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have haM : M ≤ a := hs a (mem_insert_self a s)
      have h1 : q ^ (2 * (M + 1)) ∣ q ^ (2 * (a + 1)) := pow_dvd_pow q (by omega)
      have h2 := ih (fun j hj => hs j (mem_insert_of_mem hj))
      have hsp : (1 - q ^ (2 * (a + 1))) * (∏ j ∈ s, (1 - q ^ (2 * (j + 1)))) - 1 =
          ((∏ j ∈ s, (1 - q ^ (2 * (j + 1)))) - 1) -
            q ^ (2 * (a + 1)) * ∏ j ∈ s, (1 - q ^ (2 * (j + 1))) := by ring
      rw [hsp]
      exact dvd_sub h2 (dvd_mul_of_dvd_left h1 _)
  exact hdvd_one _ (fun j hj => (Finset.mem_Ico.mp hj).1)

private lemma q_pow_dvd_qProdInv_sub {D k : ℕ} (hk : D + 1 ≤ k) :
    q ^ (2 * (D + 1)) ∣ qProdInv k - qProdInv (D + 1) := by
  have hdiff : qProdInv k - qProdInv (D + 1) =
      -qProdInv k * qProdInv (D + 1) * (qProd k - qProd (D + 1)) := by
    have h1 := qProd_inv_mul k
    have h2 := qProd_inv_mul (D + 1)
    calc qProdInv k - qProdInv (D + 1)
        = qProdInv k * (qProdInv (D + 1) * qProd (D + 1)) -
            qProdInv (D + 1) * (qProdInv k * qProd k) := by rw [h1, h2, mul_one, mul_one]
      _ = _ := by ring
  rw [hdiff]
  have hdvd := q_pow_dvd_prod_sub (M := D + 1) hk
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow q (by omega)) hdvd) _

private lemma euler_odd_distinct_mod (D : ℕ) :
    q ^ (2 * (D + 1)) ∣
      (∏ j ∈ range (D + 1), (1 + q ^ (2 * (j + 1)))) *
        (∏ m ∈ range (D + 1), (1 - q ^ (2 * (2 * m + 1)))) - 1 := by
  let M := D + 1
  have hprod_2M : qProd (2 * M) =
      (∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 1)))) *
        (∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 2)))) := by
    have hind : ∀ n : ℕ, qProd (2 * n) =
        (∏ m ∈ range n, (1 - q ^ (2 * (2 * m + 1)))) *
          (∏ m ∈ range n, (1 - q ^ (2 * (2 * m + 2)))) := by
      intro n
      induction n with
      | zero => simp [qProd]
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, qProd_succ, qProd_succ, ih,
          Finset.prod_range_succ, Finset.prod_range_succ]
        have h1 : 2 * n + 1 + 1 = 2 * n + 2 := by omega
        rw [h1]; ring
    exact hind M
  have hmul_even : (∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))) * qProd M =
      ∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 2))) := by
    simp only [qProd, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    have h1 : 2 * (2 * j + 2) = 2 * (j + 1) + 2 * (j + 1) := by omega
    rw [h1, pow_add]; ring
  have hdiff_2M : q ^ (2 * (D + 1)) ∣ qProd (2 * M) - qProd M :=
    dvd_trans (pow_dvd_pow q (by omega)) (q_pow_dvd_prod_sub (M := M) (by omega))
  have hmul_eq : (∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 2)))) *
        ((∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))) *
          (∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 1)))) - 1) =
      (∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))) * (qProd (2 * M) - qProd M) := by
    rw [hprod_2M, mul_sub, mul_one, mul_sub, ← hmul_even]
    ring
  have heven_unit : IsUnit (∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 2)))) := by
    have : ∀ s : Finset ℕ, IsUnit (∏ m ∈ s, (1 - q ^ (2 * (2 * m + 2)))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact (isUnit_one_sub_q_pow (by omega)).mul ih
    exact this _
  have hdvd_mul : q ^ (2 * (D + 1)) ∣
      (∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 2)))) *
        ((∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))) *
          (∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 1)))) - 1) := by
    rw [hmul_eq]
    exact dvd_mul_of_dvd_right hdiff_2M _
  have hinv := isUnit_inv_mul heven_unit
  calc q ^ (2 * (D + 1))
      ∣ (heven_unit.unit⁻¹ : QPS) * ((∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 2)))) *
          ((∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))) *
            (∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 1)))) - 1)) :=
        dvd_mul_of_dvd_right hdvd_mul _
    _ = (∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))) *
          (∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 1)))) - 1 := by
        rw [← mul_assoc, hinv, one_mul]

private lemma jacobi_rhs_mod (D : ℕ) :
    let M := D + 1
    let N := 2 * D + 4
    q ^ (2 * (D + 1)) ∣
      (∑ k ∈ range (2 * N + 1),
        (qProd (2 * N) * qProdInv k * qProdInv (2 * N - k)) *
          q ^ (((k - N : ℤ) * (k - N + 1)).toNat)) * qProd M -
      2 * (∑ m ∈ range (D + 1), q ^ (m * (m + 1))) := by
  intro M N
  have hN1 : 1 ≤ N := by omega
  let f (k : ℕ) : QPS :=
    (qProd (2 * N) * qProdInv k * qProdInv (2 * N - k)) *
      q ^ (((k - N : ℤ) * (k - N + 1)).toNat) * qProd M
  let P (k : ℕ) : Prop := N - (D + 1) ≤ k ∧ k ≤ N + D
  have hsplit : (∑ k ∈ range (2 * N + 1),
        (qProd (2 * N) * qProdInv k * qProdInv (2 * N - k)) *
          q ^ (((k - N : ℤ) * (k - N + 1)).toNat)) * qProd M =
      (∑ k ∈ (range (2 * N + 1)).filter P, f k) +
      (∑ k ∈ (range (2 * N + 1)).filter (fun k => ¬ P k), f k) := by
    rw [Finset.sum_mul, Finset.sum_filter_add_sum_filter_not]
  have htail :
      q ^ (2 * (D + 1)) ∣ ∑ k ∈ (range (2 * N + 1)).filter (fun k => ¬ P k), f k := by
    refine Finset.dvd_sum fun k hk => ?_
    simp only [mem_filter, mem_range, P] at hk
    have hge : 2 * (D + 1) ≤ ((k - N : ℤ) * (k - N + 1)).toNat := by
      have h1 : (2 * (D + 1) : ℤ) ≤ (k - N : ℤ) * (k - N + 1) := by
        rcases lt_or_ge k (N - (D + 1)) with hlt | hge'
        · have : (k : ℤ) - (N : ℤ) ≤ -(D + 2 : ℤ) := by omega
          nlinarith
        · have : (D + 1 : ℤ) ≤ (k : ℤ) - (N : ℤ) := by omega
          nlinarith
      omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q hge) _) _
  have hhead : q ^ (2 * (D + 1)) ∣
      (∑ k ∈ (range (2 * N + 1)).filter P, f k) -
      (∑ k ∈ (range (2 * N + 1)).filter P, q ^ (((k - N : ℤ) * (k - N + 1)).toNat)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k hk => ?_
    simp only [mem_filter, mem_range, P] at hk
    have h1 : q ^ (2 * (D + 1)) ∣ qProd (2 * N) - qProd M :=
      dvd_trans (pow_dvd_pow q (by omega)) (q_pow_dvd_prod_sub (M := M) (by omega))
    have h2 : q ^ (2 * (D + 1)) ∣ qProdInv k - qProdInv M := q_pow_dvd_qProdInv_sub (by omega)
    have h3 : q ^ (2 * (D + 1)) ∣ qProdInv (2 * N - k) - qProdInv M :=
      q_pow_dvd_qProdInv_sub (by omega)
    have hu : qProd M * qProdInv M = 1 := qProd_mul_inv M
    have hcoeff_one : q ^ (2 * (D + 1)) ∣
        qProd (2 * N) * qProdInv k * qProdInv (2 * N - k) * qProd M - 1 := by
      have hsp : qProd (2 * N) * qProdInv k * qProdInv (2 * N - k) * qProd M - 1 =
          (qProd (2 * N) - qProd M) * (qProdInv k * qProdInv (2 * N - k) * qProd M) +
          (qProdInv k - qProdInv M) * (qProd M * qProdInv (2 * N - k) * qProd M) +
          (qProdInv (2 * N - k) - qProdInv M) * ((qProd M * qProdInv M) * qProd M) := by
        linear_combination (qProd M * qProdInv M + 1) * hu
      rw [hsp]
      exact dvd_add
        (dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _))
        (dvd_mul_of_dvd_left h3 _)
    have hre : f k - q ^ (((k - N : ℤ) * (k - N + 1)).toNat) =
        (qProd (2 * N) * qProdInv k * qProdInv (2 * N - k) * qProd M - 1) *
          q ^ (((k - N : ℤ) * (k - N + 1)).toNat) := by
      change (qProd (2 * N) * qProdInv k * qProdInv (2 * N - k)) *
          q ^ (((k - N : ℤ) * (k - N + 1)).toNat) * qProd M -
          q ^ (((k - N : ℤ) * (k - N + 1)).toNat) = _
      ring
    rw [hre]
    exact dvd_mul_of_dvd_left hcoeff_one _
  have hpair : ∑ k ∈ (range (2 * N + 1)).filter P, q ^ (((k - N : ℤ) * (k - N + 1)).toNat) =
      2 * ∑ m ∈ range (D + 1), q ^ (m * (m + 1)) := by
    have hfilt : (range (2 * N + 1)).filter P = Finset.Icc (N - (D + 1)) (N + D) := by
      ext k; simp only [mem_filter, mem_range, mem_Icc, P]; omega
    rw [hfilt]
    have hdisj : Disjoint (Finset.Icc (N - (D + 1)) (N - 1)) (Finset.Icc N (N + D)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [mem_Icc] at hk1 hk2; omega
    have hunion : Finset.Icc (N - (D + 1)) (N + D) =
        Finset.Icc (N - (D + 1)) (N - 1) ∪ Finset.Icc N (N + D) := by
      ext k; simp only [mem_union, mem_Icc]; omega
    rw [hunion, Finset.sum_union hdisj]
    have hpos : ∑ k ∈ Finset.Icc N (N + D), q ^ (((k - N : ℤ) * (k - N + 1)).toNat) =
        ∑ m ∈ range (D + 1), q ^ (m * (m + 1)) := by
      refine Finset.sum_nbij (fun k => k - N) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_Icc] at hk; simp only [mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [mem_coe, mem_Icc] at hk₁ hk₂
        dsimp only at heq
        omega
      · intro m hm; simp only [mem_coe, mem_range] at hm
        refine ⟨N + m, ?_, by dsimp only; omega⟩
        simp only [mem_coe, mem_Icc]; omega
      · intro k hk; simp only [mem_Icc] at hk
        congr 1
        have h1 : ((k : ℤ) - (N : ℤ)) * ((k : ℤ) - (N : ℤ) + 1) =
            (((k - N) * ((k - N) + 1) : ℕ) : ℤ) := by
          zify [hk.1]
        rw [h1, Int.toNat_natCast]
    have hneg :
        ∑ k ∈ Finset.Icc (N - (D + 1)) (N - 1), q ^ (((k - N : ℤ) * (k - N + 1)).toNat) =
        ∑ m ∈ range (D + 1), q ^ (m * (m + 1)) := by
      refine Finset.sum_nbij (fun k => N - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_Icc] at hk; simp only [mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [mem_coe, mem_Icc] at hk₁ hk₂
        dsimp only at heq
        omega
      · intro m hm; simp only [mem_coe, mem_range] at hm
        refine ⟨N - 1 - m, ?_, by dsimp only; omega⟩
        simp only [mem_coe, mem_Icc]; omega
      · intro k hk; simp only [mem_Icc] at hk
        congr 1
        have h1 : ((k : ℤ) - (N : ℤ)) * ((k : ℤ) - (N : ℤ) + 1) =
            (((N - 1 - k) * ((N - 1 - k) + 1) : ℕ) : ℤ) := by
          have hkN : k ≤ N - 1 := hk.2
          zify [hkN, hN1]; ring
        rw [h1, Int.toNat_natCast]
    rw [hpos, hneg]; ring
  rw [hsplit, ← hpair]
  have hre : (∑ k ∈ (range (2 * N + 1)).filter P, f k) +
        (∑ k ∈ (range (2 * N + 1)).filter (fun k => ¬ P k), f k) -
        (∑ k ∈ (range (2 * N + 1)).filter P, q ^ (((k - N : ℤ) * (k - N + 1)).toNat)) =
      ((∑ k ∈ (range (2 * N + 1)).filter P, f k) -
        (∑ k ∈ (range (2 * N + 1)).filter P, q ^ (((k - N : ℤ) * (k - N + 1)).toNat))) +
      (∑ k ∈ (range (2 * N + 1)).filter (fun k => ¬ P k), f k) := by ring
  rw [hre]
  exact dvd_add hhead htail

private lemma jacobi_lhs_mod (D : ℕ) :
    let M := D + 1
    let N := 2 * D + 4
    q ^ (2 * (D + 1)) ∣
      2 * (1 + q ^ (2 * N)) * (∏ j ∈ range (N - 1), (1 + q ^ (2 * (j + 1))) ^ 2) * qProd M -
      2 * (∏ j ∈ range M, (1 + q ^ (2 * (j + 1))) ^ 2) * qProd M := by
  intro M N
  have hMN1 : M ≤ N - 1 := by omega
  have hprod_split : ∏ j ∈ range (N - 1), (1 + q ^ (2 * (j + 1))) ^ 2 =
      (∏ j ∈ range M, (1 + q ^ (2 * (j + 1))) ^ 2) *
        (∏ j ∈ Finset.Ico M (N - 1), (1 + q ^ (2 * (j + 1))) ^ 2) := by
    rw [← Finset.prod_range_mul_prod_Ico _ hMN1]
  have htail_one : ∀ s : Finset ℕ, (∀ j ∈ s, M ≤ j) →
      q ^ (2 * (D + 1)) ∣ (∏ j ∈ s, (1 + q ^ (2 * (j + 1))) ^ 2) - 1 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have haM : M ≤ a := hs a (mem_insert_self a s)
      have h1 : q ^ (2 * (D + 1)) ∣ (1 + q ^ (2 * (a + 1))) ^ 2 - 1 := by
        have hsq : (1 + q ^ (2 * (a + 1))) ^ 2 - 1 =
            q ^ (2 * (a + 1)) * (2 + q ^ (2 * (a + 1))) := by ring
        rw [hsq]
        exact dvd_mul_of_dvd_left (pow_dvd_pow q (by omega)) _
      have h2 := ih (fun j hj => hs j (mem_insert_of_mem hj))
      have hsp : (1 + q ^ (2 * (a + 1))) ^ 2 * (∏ j ∈ s, (1 + q ^ (2 * (j + 1))) ^ 2) - 1 =
          ((1 + q ^ (2 * (a + 1))) ^ 2 - 1) * (∏ j ∈ s, (1 + q ^ (2 * (j + 1))) ^ 2) +
          ((∏ j ∈ s, (1 + q ^ (2 * (j + 1))) ^ 2) - 1) := by ring
      rw [hsp]
      exact dvd_add (dvd_mul_of_dvd_left h1 _) h2
  have h1 : q ^ (2 * (D + 1)) ∣ (1 + q ^ (2 * N)) - 1 := by
    rw [add_sub_cancel_left]; exact pow_dvd_pow q (by omega)
  have h2 : q ^ (2 * (D + 1)) ∣
      (∏ j ∈ Finset.Ico M (N - 1), (1 + q ^ (2 * (j + 1))) ^ 2) - 1 :=
    htail_one _ (fun j hj => (Finset.mem_Ico.mp hj).1)
  rw [hprod_split]
  let A : QPS := ∏ j ∈ range M, (1 + q ^ (2 * (j + 1))) ^ 2
  let B : QPS := ∏ j ∈ Finset.Ico M (N - 1), (1 + q ^ (2 * (j + 1))) ^ 2
  have hsp : 2 * (1 + q ^ (2 * N)) * (A * B) * qProd M - 2 * A * qProd M =
      ((1 + q ^ (2 * N)) - 1) * (2 * A * B * qProd M) +
      (B - 1) * (2 * A * qProd M) := by ring
  change q ^ (2 * (D + 1)) ∣ 2 * (1 + q ^ (2 * N)) * (A * B) * qProd M - 2 * A * qProd M
  rw [hsp]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)

private lemma gauss_triangular_product_double (D : ℕ) :
    q ^ (2 * (D + 1)) ∣
      (∑ m ∈ range (D + 1), q ^ (m * (m + 1))) *
        (∏ m ∈ range (D + 1), (1 - q ^ (2 * (2 * m + 1)))) -
        (∏ m ∈ range (D + 1), (1 - q ^ (2 * (2 * m + 2)))) := by
  let M := D + 1
  let N := 2 * D + 4
  have hcomb : q ^ (2 * (D + 1)) ∣
      (∏ j ∈ range M, (1 + q ^ (2 * (j + 1))) ^ 2) * qProd M -
      (∑ m ∈ range (D + 1), q ^ (m * (m + 1))) := by
    have hrhs := jacobi_rhs_mod D
    have hlhs := jacobi_lhs_mod D
    dsimp only at hrhs hlhs
    rw [← jacobi_eval_q_identity N (by omega)] at hrhs
    have h2 : q ^ (2 * (D + 1)) ∣
        2 * ((∏ j ∈ range M, (1 + q ^ (2 * (j + 1))) ^ 2) * qProd M -
          (∑ m ∈ range (D + 1), q ^ (m * (m + 1)))) := by
      have hre : 2 * ((∏ j ∈ range M, (1 + q ^ (2 * (j + 1))) ^ 2) * qProd M -
            (∑ m ∈ range (D + 1), q ^ (m * (m + 1)))) =
          (2 * (1 + q ^ (2 * N)) *
            (∏ j ∈ range (N - 1), (1 + q ^ (2 * (j + 1))) ^ 2) * qProd M -
            2 * (∑ m ∈ range (D + 1), q ^ (m * (m + 1)))) -
          (2 * (1 + q ^ (2 * N)) *
            (∏ j ∈ range (N - 1), (1 + q ^ (2 * (j + 1))) ^ 2) * qProd M -
            2 * (∏ j ∈ range M, (1 + q ^ (2 * (j + 1))) ^ 2) * qProd M) := by ring
      rw [hre]
      exact dvd_sub hrhs hlhs
    obtain ⟨w, hw⟩ := h2
    refine ⟨PowerSeries.C (1 / 2 : ℚ) * w, ?_⟩
    have hhalf : PowerSeries.C (1 / 2 : ℚ) * (2 : QPS) = 1 := by
      rw [show (2 : QPS) = PowerSeries.C (2 : ℚ) from (map_ofNat PowerSeries.C 2).symm,
        ← map_mul]
      norm_num
    calc (∏ j ∈ range M, (1 + q ^ (2 * (j + 1))) ^ 2) * qProd M -
            ∑ m ∈ range (D + 1), q ^ (m * (m + 1))
        = PowerSeries.C (1 / 2 : ℚ) *
            (2 * ((∏ j ∈ range M, (1 + q ^ (2 * (j + 1))) ^ 2) * qProd M -
              ∑ m ∈ range (D + 1), q ^ (m * (m + 1)))) := by
          rw [← mul_assoc, hhalf, one_mul]
      _ = PowerSeries.C (1 / 2 : ℚ) * (q ^ (2 * (D + 1)) * w) := by rw [hw]
      _ = _ := by ring
  have hmul_even : (∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))) * qProd M =
      ∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 2))) := by
    simp only [qProd, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    have h1 : 2 * (2 * j + 2) = 2 * (j + 1) + 2 * (j + 1) := by omega
    rw [h1, pow_add]; ring
  have hsq_split : (∏ j ∈ range M, (1 + q ^ (2 * (j + 1))) ^ 2) * qProd M =
      (∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))) *
        (∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 2)))) := by
    rw [← hmul_even, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro j _; ring
  have hfinal_eq : (∑ m ∈ range (D + 1), q ^ (m * (m + 1))) *
        (∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 1)))) -
        (∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 2)))) =
      ((∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 2)))) *
        ((∏ j ∈ range M, (1 + q ^ (2 * (j + 1)))) *
          (∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 1)))) - 1)) -
      (((∏ j ∈ range M, (1 + q ^ (2 * (j + 1))) ^ 2) * qProd M -
        (∑ m ∈ range (D + 1), q ^ (m * (m + 1)))) *
        (∏ m ∈ range M, (1 - q ^ (2 * (2 * m + 1))))) := by
    rw [hsq_split]; ring
  rw [hfinal_eq]
  exact dvd_sub (dvd_mul_of_dvd_right (euler_odd_distinct_mod D) _)
    (dvd_mul_of_dvd_left hcomb _)

private lemma coeff_comp_X_sq (P : Polynomial ℚ) (n : ℕ) :
    (P.comp (Polynomial.X ^ 2)).coeff (2 * n) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ih₁, ih₂, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial]
    by_cases h : k = n
    · subst h; simp
    · have h2 : 2 * k ≠ 2 * n := by omega
      simp [Polynomial.coeff_monomial, h, h2]

private lemma gauss_triangular_product (D : ℕ) :
    q ^ (D + 1) ∣
      psiQ * (∏ m ∈ range (D + 1), (1 - q ^ (2 * m + 1))) -
        (∏ m ∈ range (D + 1), (1 - q ^ (2 * m + 2))) := by
  have hpsi_trunc : q ^ (D + 1) ∣ psiQ - ∑ m ∈ range (D + 1), q ^ (m * (m + 1) / 2) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, coeff_psiQ, map_sum]
    have hsum_eq : ∑ m ∈ range (D + 1), PowerSeries.coeff n (q ^ (m * (m + 1) / 2)) =
        (((range (D + 1)).filter fun m => m * (m + 1) / 2 = n).card : ℚ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [PowerSeries.coeff_X_pow]
      by_cases h : m * (m + 1) / 2 = n
      · rw [ite_eq_left h.symm, ite_eq_left h, Nat.cast_one]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Nat.cast_zero]
    have hfilt_eq : (range (n + 1)).filter (fun m => m * (m + 1) / 2 = n) =
        (range (D + 1)).filter (fun m => m * (m + 1) / 2 = n) := by
      ext m
      simp only [mem_filter, mem_range]
      constructor
      · intro ⟨hm, heq⟩; exact ⟨by omega, heq⟩
      · intro ⟨_, heq⟩
        refine ⟨?_, heq⟩
        have hle : m ≤ m * (m + 1) / 2 := by
          cases m with
          | zero => simp
          | succ k =>
            have hge : 2 * (k + 1) ≤ (k + 1) * (k + 2) := by nlinarith
            exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
        omega
    rw [hsum_eq, hfilt_eq, sub_self]
  have hsubst : q ^ (D + 1) ∣
      (∑ m ∈ range (D + 1), q ^ (m * (m + 1) / 2)) *
        (∏ m ∈ range (D + 1), (1 - q ^ (2 * m + 1))) -
        (∏ m ∈ range (D + 1), (1 - q ^ (2 * m + 2))) := by
    let P : Polynomial ℚ :=
      (∑ m ∈ range (D + 1), Polynomial.X ^ (m * (m + 1) / 2)) *
        (∏ m ∈ range (D + 1), (1 - Polynomial.X ^ (2 * m + 1))) -
        (∏ m ∈ range (D + 1), (1 - Polynomial.X ^ (2 * m + 2)))
    have hP_q : (P : QPS) =
        (∑ m ∈ range (D + 1), q ^ (m * (m + 1) / 2)) *
          (∏ m ∈ range (D + 1), (1 - q ^ (2 * m + 1))) -
          (∏ m ∈ range (D + 1), (1 - q ^ (2 * m + 2))) := by
      change Polynomial.coeToPowerSeries.ringHom P = _
      simp only [P, q, map_sub, map_mul, map_sum, map_prod, map_pow, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    have hP_q2 : (P.comp (Polynomial.X ^ 2) : QPS) =
        (∑ m ∈ range (D + 1), q ^ (m * (m + 1))) *
          (∏ m ∈ range (D + 1), (1 - q ^ (2 * (2 * m + 1)))) -
          (∏ m ∈ range (D + 1), (1 - q ^ (2 * (2 * m + 2)))) := by
      have heven : ∀ m : ℕ, 2 * (m * (m + 1) / 2) = m * (m + 1) := fun m =>
        Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
      have h1 : (∑ m ∈ range (D + 1), (Polynomial.X : Polynomial ℚ) ^ (m * (m + 1) / 2)).comp
            (Polynomial.X ^ 2) =
          ∑ m ∈ range (D + 1), (Polynomial.X : Polynomial ℚ) ^ (m * (m + 1)) := by
        rw [Polynomial.sum_comp]
        apply Finset.sum_congr rfl
        intro m _
        rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, heven]
      have h2 : (∏ m ∈ range (D + 1), (1 - (Polynomial.X : Polynomial ℚ) ^ (2 * m + 1))).comp
            (Polynomial.X ^ 2) =
          ∏ m ∈ range (D + 1), (1 - (Polynomial.X : Polynomial ℚ) ^ (2 * (2 * m + 1))) := by
        rw [Polynomial.prod_comp]
        apply Finset.prod_congr rfl
        intro m _
        rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp,
          ← pow_mul]
      have h3 : (∏ m ∈ range (D + 1), (1 - (Polynomial.X : Polynomial ℚ) ^ (2 * m + 2))).comp
            (Polynomial.X ^ 2) =
          ∏ m ∈ range (D + 1), (1 - (Polynomial.X : Polynomial ℚ) ^ (2 * (2 * m + 2))) := by
        rw [Polynomial.prod_comp]
        apply Finset.prod_congr rfl
        intro m _
        rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp,
          ← pow_mul]
      change Polynomial.coeToPowerSeries.ringHom (P.comp (Polynomial.X ^ 2)) = _
      dsimp only [P]
      rw [Polynomial.sub_comp, Polynomial.mul_comp, h1, h2, h3]
      simp only [q, map_sub, map_mul, map_sum, map_prod, map_pow, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    have hdvd2 := gauss_triangular_product_double D
    rw [← hP_q2, PowerSeries.X_pow_dvd_iff] at hdvd2
    rw [← hP_q, PowerSeries.X_pow_dvd_iff]
    intro n hn
    have h2n := hdvd2 (2 * n) (by omega)
    rw [Polynomial.coeff_coe] at h2n ⊢
    rwa [coeff_comp_X_sq] at h2n
  have hsp : psiQ * (∏ m ∈ range (D + 1), (1 - q ^ (2 * m + 1))) -
        (∏ m ∈ range (D + 1), (1 - q ^ (2 * m + 2))) =
      (psiQ - ∑ m ∈ range (D + 1), q ^ (m * (m + 1) / 2)) *
        (∏ m ∈ range (D + 1), (1 - q ^ (2 * m + 1))) +
      ((∑ m ∈ range (D + 1), q ^ (m * (m + 1) / 2)) *
        (∏ m ∈ range (D + 1), (1 - q ^ (2 * m + 1))) -
        (∏ m ∈ range (D + 1), (1 - q ^ (2 * m + 2)))) := by ring
  rw [hsp]
  exact dvd_add (dvd_mul_of_dvd_left hpsi_trunc _) hsubst

/-! #### Formal logarithmic derivative of $\psi(q)$ -/

private noncomputable def logDerivQ : QPS :=
  PowerSeries.mk fun n => (n : ℚ) * triangularLogCoeff n

private lemma deriv_pow_q (r : ℕ) :
    PowerSeries.derivative (R := ℚ) (q ^ r) = PowerSeries.C (r : ℚ) * q ^ (r - 1) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X_pow]
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    by_cases h : n = r
    · subst h; simp [mul_comm]
    · simp [h]

private lemma x_mul_deriv_dvd_of_dvd {N : ℕ} {f : QPS} (h : q ^ N ∣ f) :
    q ^ N ∣ q * PowerSeries.derivative (R := ℚ) f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro n hn
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, h (n + 1) hn, zero_mul]

private lemma deriv_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → QPS) :
    PowerSeries.derivative (R := ℚ) (∏ i ∈ s, f i) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * PowerSeries.derivative (R := ℚ) (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
    ring

private lemma coeff_q_mul_inv_one_sub_q_pow (r n : ℕ) (hr : 1 ≤ r) :
    PowerSeries.coeff n (q ^ r * ((isUnit_one_sub_q_pow hr).unit⁻¹ : QPS)) =
      if 1 ≤ n ∧ r ∣ n then 1 else 0 := by
  let g : QPS := PowerSeries.mk fun m => if r ∣ m then 1 else 0
  have hdvd_sub : ∀ m : ℕ, r ≤ m → (r ∣ m - r ↔ r ∣ m) := by
    intro m hrm
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c + 1, by rw [mul_add_one]; omega⟩
    · rintro ⟨c, hc⟩
      exact ⟨c - 1, by
        have hc1 : 1 ≤ c := by nlinarith
        have : r * (c - 1) + r = r * c := by
          rw [← mul_add_one, Nat.sub_add_cancel hc1]
        omega⟩
  have hg : (1 - q ^ r) * g = 1 := by
    ext m
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul']
    simp only [g, PowerSeries.coeff_mk]
    by_cases hm0 : m = 0
    · subst hm0
      have : ¬ r ≤ 0 := by omega
      simp [this]
    · simp only [hm0, ↓reduceIte]
      by_cases hrm : r ≤ m
      · simp [hrm, hdvd_sub m hrm]
      · have hndvd : ¬ r ∣ m := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm0) (by omega)
        simp [hrm, hndvd]
  have hinv : ((isUnit_one_sub_q_pow hr).unit⁻¹ : QPS) = g := by
    have h1 := isUnit_inv_mul (isUnit_one_sub_q_pow hr)
    calc ((isUnit_one_sub_q_pow hr).unit⁻¹ : QPS)
        = ((isUnit_one_sub_q_pow hr).unit⁻¹ : QPS) * ((1 - q ^ r) * g) := by rw [hg, mul_one]
      _ = (((isUnit_one_sub_q_pow hr).unit⁻¹ : QPS) * (1 - q ^ r)) * g := by ring
      _ = g := by rw [h1, one_mul]
  rw [hinv, PowerSeries.coeff_X_pow_mul']
  simp only [g, PowerSeries.coeff_mk]
  by_cases h1 : r ≤ n
  · simp only [h1, ↓reduceIte]
    have hiff : r ∣ n - r ↔ (1 ≤ n ∧ r ∣ n) :=
      ⟨fun h => ⟨by omega, (hdvd_sub n h1).mp h⟩, fun h => (hdvd_sub n h1).mpr h.2⟩
    by_cases h2 : r ∣ n - r
    · rw [ite_eq_left h2, ite_eq_left (hiff.mp h2)]
    · rw [ite_eq_right h2, ite_eq_right (mt hiff.mpr h2)]
  · simp only [h1, ↓reduceIte]
    have hnot : ¬ (1 ≤ n ∧ r ∣ n) := by
      rintro ⟨hn1, hd⟩
      have := Nat.le_of_dvd (by omega) hd
      omega
    rw [ite_eq_right hnot]

private lemma psiQ_logDeriv_eq :
    q * PowerSeries.derivative (R := ℚ) psiQ = psiQ * logDerivQ := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      logDerivQ, PowerSeries.coeff_mk, Nat.cast_zero, zero_mul, mul_zero]
  | succ n =>
    let D := n + 1
    let Oprod : QPS := ∏ m ∈ range (D + 1), (1 - q ^ (2 * m + 1))
    let Eprod : QPS := ∏ m ∈ range (D + 1), (1 - q ^ (2 * m + 2))
    have hO_unit : IsUnit Oprod := by
      have : ∀ s : Finset ℕ, IsUnit (∏ m ∈ s, (1 - q ^ (2 * m + 1))) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]; exact (isUnit_one_sub_q_pow (by omega)).mul ih
      exact this _
    have hgauss : q ^ (D + 1) ∣ psiQ * Oprod - Eprod := gauss_triangular_product D
    have hderiv := x_mul_deriv_dvd_of_dvd hgauss
    rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hderiv
    have hlogO : q * PowerSeries.derivative (R := ℚ) Oprod =
        -Oprod * ∑ m ∈ range (D + 1),
          PowerSeries.C ((2 * m + 1 : ℕ) : ℚ) *
            (q ^ (2 * m + 1) *
              ((isUnit_one_sub_q_pow (r := 2 * m + 1) (by omega)).unit⁻¹ : QPS)) := by
      rw [show Oprod = ∏ m ∈ range (D + 1), (1 - q ^ (2 * m + 1)) from rfl, deriv_prod,
        Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [map_sub, Derivation.map_one_eq_zero, zero_sub, deriv_pow_q]
      have hsplit : Oprod = (∏ j ∈ (range (D + 1)).erase m, (1 - q ^ (2 * j + 1))) *
          (1 - q ^ (2 * m + 1)) := (Finset.prod_erase_mul _ _ hm).symm
      have hu := isUnit_mul_inv (isUnit_one_sub_q_pow (r := 2 * m + 1) (by omega))
      have hqpow : q * q ^ (2 * m + 1 - 1) = q ^ (2 * m + 1) := by
        rw [Nat.add_sub_cancel, pow_succ']
      calc q * ((∏ j ∈ (range (D + 1)).erase m, (1 - q ^ (2 * j + 1))) *
              -(PowerSeries.C ((2 * m + 1 : ℕ) : ℚ) * q ^ (2 * m + 1 - 1)))
          = -(∏ j ∈ (range (D + 1)).erase m, (1 - q ^ (2 * j + 1))) *
              PowerSeries.C ((2 * m + 1 : ℕ) : ℚ) * (q * q ^ (2 * m + 1 - 1)) := by ring
        _ = -(∏ j ∈ (range (D + 1)).erase m, (1 - q ^ (2 * j + 1))) *
              PowerSeries.C ((2 * m + 1 : ℕ) : ℚ) * q ^ (2 * m + 1) := by rw [hqpow]
        _ = -(∏ j ∈ (range (D + 1)).erase m, (1 - q ^ (2 * j + 1))) *
              ((1 - q ^ (2 * m + 1)) *
                ((isUnit_one_sub_q_pow (r := 2 * m + 1) (by omega)).unit⁻¹ : QPS)) *
              PowerSeries.C ((2 * m + 1 : ℕ) : ℚ) * q ^ (2 * m + 1) := by rw [hu, mul_one]
        _ = -Oprod * (PowerSeries.C ((2 * m + 1 : ℕ) : ℚ) *
              (q ^ (2 * m + 1) *
                ((isUnit_one_sub_q_pow (r := 2 * m + 1) (by omega)).unit⁻¹ : QPS))) := by
            rw [hsplit]; ring
    have hlogE : q * PowerSeries.derivative (R := ℚ) Eprod =
        -Eprod * ∑ m ∈ range (D + 1),
          PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) *
            (q ^ (2 * m + 2) *
              ((isUnit_one_sub_q_pow (r := 2 * m + 2) (by omega)).unit⁻¹ : QPS)) := by
      rw [show Eprod = ∏ m ∈ range (D + 1), (1 - q ^ (2 * m + 2)) from rfl, deriv_prod,
        Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [map_sub, Derivation.map_one_eq_zero, zero_sub, deriv_pow_q]
      have hsplit : Eprod = (∏ j ∈ (range (D + 1)).erase m, (1 - q ^ (2 * j + 2))) *
          (1 - q ^ (2 * m + 2)) := (Finset.prod_erase_mul _ _ hm).symm
      have hu := isUnit_mul_inv (isUnit_one_sub_q_pow (r := 2 * m + 2) (by omega))
      have hqpow : q * q ^ (2 * m + 2 - 1) = q ^ (2 * m + 2) := by
        rw [show 2 * m + 2 - 1 = 2 * m + 1 by omega, ← pow_succ']
      calc q * ((∏ j ∈ (range (D + 1)).erase m, (1 - q ^ (2 * j + 2))) *
              -(PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * q ^ (2 * m + 2 - 1)))
          = -(∏ j ∈ (range (D + 1)).erase m, (1 - q ^ (2 * j + 2))) *
              PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * (q * q ^ (2 * m + 2 - 1)) := by ring
        _ = -(∏ j ∈ (range (D + 1)).erase m, (1 - q ^ (2 * j + 2))) *
              PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * q ^ (2 * m + 2) := by rw [hqpow]
        _ = -(∏ j ∈ (range (D + 1)).erase m, (1 - q ^ (2 * j + 2))) *
              ((1 - q ^ (2 * m + 2)) *
                ((isUnit_one_sub_q_pow (r := 2 * m + 2) (by omega)).unit⁻¹ : QPS)) *
              PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * q ^ (2 * m + 2) := by rw [hu, mul_one]
        _ = -Eprod * (PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) *
              (q ^ (2 * m + 2) *
                ((isUnit_one_sub_q_pow (r := 2 * m + 2) (by omega)).unit⁻¹ : QPS))) := by
            rw [hsplit]; ring
    let L_D : QPS :=
      (∑ m ∈ range (D + 1), PowerSeries.C ((2 * m + 1 : ℕ) : ℚ) *
        (q ^ (2 * m + 1) * ((isUnit_one_sub_q_pow (r := 2 * m + 1) (by omega)).unit⁻¹ : QPS))) -
      (∑ m ∈ range (D + 1), PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) *
        (q ^ (2 * m + 2) * ((isUnit_one_sub_q_pow (r := 2 * m + 2) (by omega)).unit⁻¹ : QPS)))
    have hLD_eq : q ^ (D + 1) ∣ L_D - logDerivQ := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro k hk
      rw [map_sub, sub_eq_zero]
      dsimp only [L_D, logDerivQ]
      rw [map_sub, map_sum, map_sum, PowerSeries.coeff_mk]
      simp_rw [PowerSeries.coeff_C_mul]
      have hc1 : ∀ m, PowerSeries.coeff k (q ^ (2 * m + 1) *
            ((isUnit_one_sub_q_pow (r := 2 * m + 1) (by omega)).unit⁻¹ : QPS)) =
          if 1 ≤ k ∧ 2 * m + 1 ∣ k then 1 else 0 :=
        fun m => coeff_q_mul_inv_one_sub_q_pow (2 * m + 1) k (by omega)
      have hc2 : ∀ m, PowerSeries.coeff k (q ^ (2 * m + 2) *
            ((isUnit_one_sub_q_pow (r := 2 * m + 2) (by omega)).unit⁻¹ : QPS)) =
          if 1 ≤ k ∧ 2 * m + 2 ∣ k then 1 else 0 :=
        fun m => coeff_q_mul_inv_one_sub_q_pow (2 * m + 2) k (by omega)
      simp_rw [hc1, hc2]
      cases k with
      | zero =>
        have hz1 : ∀ m, (if 1 ≤ 0 ∧ 2 * m + 1 ∣ 0 then (1 : ℚ) else 0) = 0 :=
          fun _ => ite_eq_right (by omega)
        have hz2 : ∀ m, (if 1 ≤ 0 ∧ 2 * m + 2 ∣ 0 then (1 : ℚ) else 0) = 0 :=
          fun _ => ite_eq_right (by omega)
        simp only [hz1, hz2, mul_zero, Finset.sum_const_zero, sub_self, Nat.cast_zero, zero_mul]
      | succ k =>
        have htri : ((k + 1 : ℕ) : ℚ) * triangularLogCoeff (k + 1) =
            ∑ e ∈ (k + 1).divisors, if Odd e then (e : ℚ) else -(e : ℚ) := by
          rw [triangularLogCoeff, Finset.mul_sum]
          refine Finset.sum_nbij (fun d => (k + 1) / d) ?_ ?_ ?_ ?_
          · intro d hd
            simp only [Nat.mem_divisors] at hd ⊢
            exact ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩
          · intro d₁ hd₁ d₂ hd₂ heq
            simp only [mem_coe, Nat.mem_divisors] at hd₁ hd₂
            have h1 := Nat.mul_div_cancel' hd₁.1
            have h2 := Nat.mul_div_cancel' hd₂.1
            have hdiv_pos : 0 < (k + 1) / d₁ :=
              Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hd₁.1)
                (Nat.pos_of_dvd_of_pos hd₁.1 (Nat.succ_pos k))
            dsimp only at heq
            rw [← heq] at h2
            exact Nat.eq_of_mul_eq_mul_right hdiv_pos (h1.trans h2.symm)
          · intro e he
            simp only [mem_coe, Nat.mem_divisors] at he
            refine ⟨(k + 1) / e, ?_, ?_⟩
            · simp only [mem_coe, Nat.mem_divisors]
              exact ⟨Nat.div_dvd_of_dvd he.1, he.2⟩
            · exact Nat.div_div_self he.1 he.2
          · intro d hd
            simp only [Nat.mem_divisors] at hd
            have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.succ_pos k)
            have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
            have hmul : ((d : ℚ) * (((k + 1) / d : ℕ) : ℚ)) = ((k + 1 : ℕ) : ℚ) := by
              exact_mod_cast Nat.mul_div_cancel' hd.1
            split_ifs with h
            · rw [← hmul]; field_simp [hd_ne]
            · rw [← hmul]; field_simp [hd_ne]
        have hodd : (∑ m ∈ range (D + 1),
              ((2 * m + 1 : ℕ) : ℚ) * (if 1 ≤ k + 1 ∧ 2 * m + 1 ∣ k + 1 then 1 else 0)) =
            ∑ e ∈ (k + 1).divisors.filter Odd, (e : ℚ) := by
          have hre : (∑ m ∈ range (D + 1),
                ((2 * m + 1 : ℕ) : ℚ) *
                  (if 1 ≤ k + 1 ∧ 2 * m + 1 ∣ k + 1 then 1 else 0)) =
              ∑ m ∈ (range (D + 1)).filter (fun m => 2 * m + 1 ∣ k + 1),
                ((2 * m + 1 : ℕ) : ℚ) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro m _
            by_cases h2 : 2 * m + 1 ∣ k + 1
            · rw [ite_eq_left ⟨by omega, h2⟩, ite_eq_left h2, mul_one]
            · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2, mul_zero]
          rw [hre]
          refine Finset.sum_nbij (fun m => 2 * m + 1) ?_ ?_ ?_ ?_
          · intro m hm
            simp only [mem_filter, mem_range] at hm
            simp only [mem_filter, Nat.mem_divisors]
            exact ⟨⟨hm.2, Nat.succ_ne_zero k⟩, ⟨m, rfl⟩⟩
          · intro m₁ _ m₂ _ h; dsimp only at h; omega
          · intro e he
            simp only [mem_coe, mem_filter, Nat.mem_divisors] at he
            obtain ⟨m, rfl⟩ := he.2
            have hmle : 2 * m + 1 ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) he.1.1
            refine ⟨m, ?_, rfl⟩
            simp only [mem_coe, mem_filter, mem_range]
            exact ⟨by omega, he.1.1⟩
          · intro m _; rfl
        have heven : (∑ m ∈ range (D + 1),
              ((2 * m + 2 : ℕ) : ℚ) * (if 1 ≤ k + 1 ∧ 2 * m + 2 ∣ k + 1 then 1 else 0)) =
            ∑ e ∈ (k + 1).divisors.filter (fun e => ¬ Odd e), (e : ℚ) := by
          have hre : (∑ m ∈ range (D + 1),
                ((2 * m + 2 : ℕ) : ℚ) *
                  (if 1 ≤ k + 1 ∧ 2 * m + 2 ∣ k + 1 then 1 else 0)) =
              ∑ m ∈ (range (D + 1)).filter (fun m => 2 * m + 2 ∣ k + 1),
                ((2 * m + 2 : ℕ) : ℚ) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro m _
            by_cases h2 : 2 * m + 2 ∣ k + 1
            · rw [ite_eq_left ⟨by omega, h2⟩, ite_eq_left h2, mul_one]
            · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2, mul_zero]
          rw [hre]
          refine Finset.sum_nbij (fun m => 2 * m + 2) ?_ ?_ ?_ ?_
          · intro m hm
            simp only [mem_filter, mem_range] at hm
            simp only [mem_filter, Nat.mem_divisors]
            refine ⟨⟨hm.2, Nat.succ_ne_zero k⟩, ?_⟩
            rw [Nat.not_odd_iff_even]
            exact ⟨m + 1, by omega⟩
          · intro m₁ _ m₂ _ h; dsimp only at h; omega
          · intro e he
            simp only [mem_coe, mem_filter, Nat.mem_divisors] at he
            rw [Nat.not_odd_iff_even] at he
            obtain ⟨r, hr⟩ := he.2
            have hepos : 0 < e := Nat.pos_of_dvd_of_pos he.1.1 (Nat.succ_pos k)
            have hele : e ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) he.1.1
            refine ⟨r - 1, ?_, by dsimp only; omega⟩
            simp only [mem_coe, mem_filter, mem_range]
            exact ⟨by omega, by rw [show 2 * (r - 1) + 2 = e by omega]; exact he.1.1⟩
          · intro m _; rfl
        rw [hodd, heven, htri, ← Finset.sum_filter_add_sum_filter_not (k + 1).divisors Odd]
        have h1 : ∑ x ∈ (k + 1).divisors.filter Odd, (if Odd x then (x : ℚ) else -(x : ℚ)) =
            ∑ x ∈ (k + 1).divisors.filter Odd, (x : ℚ) :=
          Finset.sum_congr rfl fun x hx => ite_eq_left (mem_filter.mp hx).2
        have h2 : ∑ x ∈ (k + 1).divisors.filter (fun x => ¬ Odd x),
              (if Odd x then (x : ℚ) else -(x : ℚ)) =
            -(∑ x ∈ (k + 1).divisors.filter (fun x => ¬ Odd x), (x : ℚ)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun x hx => ite_eq_right (mem_filter.mp hx).2
        rw [h1, h2, sub_eq_add_neg]
    have hdvd_eq : q ^ (D + 1) ∣
        Oprod * (q * PowerSeries.derivative (R := ℚ) psiQ - psiQ * L_D) := by
      let S_O : QPS := ∑ m ∈ range (D + 1), PowerSeries.C ((2 * m + 1 : ℕ) : ℚ) *
        (q ^ (2 * m + 1) * ((isUnit_one_sub_q_pow (r := 2 * m + 1) (by omega)).unit⁻¹ : QPS))
      let S_E : QPS := ∑ m ∈ range (D + 1), PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) *
        (q ^ (2 * m + 2) * ((isUnit_one_sub_q_pow (r := 2 * m + 2) (by omega)).unit⁻¹ : QPS))
      have hre : Oprod * (q * PowerSeries.derivative (R := ℚ) psiQ - psiQ * (S_O - S_E)) =
          q * (psiQ * PowerSeries.derivative (R := ℚ) Oprod +
            Oprod * PowerSeries.derivative (R := ℚ) psiQ -
            PowerSeries.derivative (R := ℚ) Eprod) +
          (psiQ * Oprod - Eprod) * S_E := by
        have h1 : q * (psiQ * PowerSeries.derivative (R := ℚ) Oprod +
            Oprod * PowerSeries.derivative (R := ℚ) psiQ -
            PowerSeries.derivative (R := ℚ) Eprod) =
            psiQ * (q * PowerSeries.derivative (R := ℚ) Oprod) +
            Oprod * (q * PowerSeries.derivative (R := ℚ) psiQ) -
            (q * PowerSeries.derivative (R := ℚ) Eprod) := by ring
        rw [h1, hlogO, hlogE]
        change Oprod * (q * PowerSeries.derivative (R := ℚ) psiQ - psiQ * (S_O - S_E)) =
          psiQ * (-Oprod * S_O) + Oprod * (q * PowerSeries.derivative (R := ℚ) psiQ) -
            (-Eprod * S_E) + (psiQ * Oprod - Eprod) * S_E
        ring
      change q ^ (D + 1) ∣
        Oprod * (q * PowerSeries.derivative (R := ℚ) psiQ - psiQ * (S_O - S_E))
      rw [hre]
      exact dvd_add hderiv (dvd_mul_of_dvd_left hgauss _)
    have hdvd_psi : q ^ (D + 1) ∣ q * PowerSeries.derivative (R := ℚ) psiQ - psiQ * L_D := by
      have hu := isUnit_inv_mul hO_unit
      calc q ^ (D + 1)
          ∣ (hO_unit.unit⁻¹ : QPS) *
              (Oprod * (q * PowerSeries.derivative (R := ℚ) psiQ - psiQ * L_D)) :=
            dvd_mul_of_dvd_right hdvd_eq _
        _ = q * PowerSeries.derivative (R := ℚ) psiQ - psiQ * L_D := by
            rw [← mul_assoc, hu, one_mul]
    have htot : q ^ (D + 1) ∣ q * PowerSeries.derivative (R := ℚ) psiQ - psiQ * logDerivQ := by
      have hsp : q * PowerSeries.derivative (R := ℚ) psiQ - psiQ * logDerivQ =
          (q * PowerSeries.derivative (R := ℚ) psiQ - psiQ * L_D) +
          psiQ * (L_D - logDerivQ) := by ring
      rw [hsp]
      exact dvd_add hdvd_psi (dvd_mul_of_dvd_right hLD_eq _)
    have h0 := PowerSeries.X_pow_dvd_iff.mp htot (n + 1) (by omega)
    rw [map_sub, sub_eq_zero] at h0
    exact h0

private lemma deriv_zpow_psiQ (k : ℤ) :
    q * PowerSeries.derivative (R := ℚ) ((isUnit_psiQ.unit ^ k : QPSˣ) : QPS) =
      PowerSeries.C (k : ℚ) * logDerivQ * ((isUnit_psiQ.unit ^ k : QPSˣ) : QPS) := by
  have hnat : ∀ m : ℕ, q * PowerSeries.derivative (R := ℚ) (psiQ ^ m) =
      PowerSeries.C (m : ℚ) * logDerivQ * psiQ ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
      calc q * (psiQ ^ m * PowerSeries.derivative (R := ℚ) psiQ) +
              q * (psiQ * PowerSeries.derivative (R := ℚ) (psiQ ^ m))
          = psiQ ^ m * (q * PowerSeries.derivative (R := ℚ) psiQ) +
              psiQ * (q * PowerSeries.derivative (R := ℚ) (psiQ ^ m)) := by ring
        _ = psiQ ^ m * (psiQ * logDerivQ) +
              psiQ * (PowerSeries.C (m : ℚ) * logDerivQ * psiQ ^ m) := by
            rw [psiQ_logDeriv_eq, ih]
        _ = (PowerSeries.C (m : ℚ) + 1) * logDerivQ * (psiQ ^ m * psiQ) := by ring
        _ = PowerSeries.C ((m + 1 : ℕ) : ℚ) * logDerivQ * (psiQ ^ m * psiQ) := by
            rw [Nat.cast_add, Nat.cast_one, map_add, map_one]
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa [zpow_natCast] using hnat m
  · have hmul : ((isUnit_psiQ.unit ^ (-(m : ℤ)) : QPSˣ) : QPS) * (psiQ ^ m) = 1 := by
      have h1 : isUnit_psiQ.unit ^ (-(m : ℤ)) * isUnit_psiQ.unit ^ (m : ℤ) = 1 := by
        rw [← zpow_add, neg_add_cancel, zpow_zero]
      have hval := congrArg Units.val h1
      rw [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, isUnit_psiQ.unit_spec,
        Units.val_one] at hval
      exact hval
    have hd := congrArg (fun f => q * PowerSeries.derivative (R := ℚ) f) hmul
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero, mul_zero,
      mul_add] at hd
    have hre : ((isUnit_psiQ.unit ^ (-(m : ℤ)) : QPSˣ) : QPS) *
          (q * PowerSeries.derivative (R := ℚ) (psiQ ^ m)) +
        psiQ ^ m * (q * PowerSeries.derivative (R := ℚ)
          ((isUnit_psiQ.unit ^ (-(m : ℤ)) : QPSˣ) : QPS)) = 0 := by
      linear_combination hd
    rw [hnat m] at hre
    have hpsi_pow_ne : psiQ ^ m ≠ 0 := pow_ne_zero m isUnit_psiQ.ne_zero
    apply mul_left_cancel₀ hpsi_pow_ne
    have hCneg : PowerSeries.C ((-(m : ℤ) : ℤ) : ℚ) = -PowerSeries.C (m : ℚ) := by
      rw [Int.cast_neg, Int.cast_natCast, map_neg]
    rw [hCneg]
    linear_combination hre

/-! #### Composition expansion -/

private noncomputable def logSeriesQ : QPS :=
  PowerSeries.mk fun n => if n = 0 then 0 else triangularLogCoeff n

private lemma x_mul_deriv_logSeriesQ :
    q * PowerSeries.derivative (R := ℚ) logSeriesQ = logDerivQ := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, logDerivQ, PowerSeries.coeff_mk, Nat.cast_zero, zero_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, logSeriesQ, logDerivQ,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero n)]
    push_cast
    ring

private lemma coeff_logSeriesQ_pow (l n : ℕ) :
    PowerSeries.coeff n (logSeriesQ ^ l) =
      ∑ c ∈ (Finset.univ : Finset (Composition n)).filter (fun c => c.length = l),
        (c.blocks.map triangularLogCoeff).prod := by
  induction l generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    cases n with
    | zero =>
      simp only [↓reduceIte]
      have hcard : (Finset.univ : Finset (Composition 0)).filter (fun c => c.length = 0) =
          {Composition.ones 0} := by
        ext c
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro _
          ext1
          have h0 : c.blocks = [] := by
            have := c.blocks_sum
            rcases h : c.blocks with _ | ⟨a, tl⟩
            · rfl
            · exfalso
              have ha : 0 < a := c.blocks_pos (by rw [h]; simp)
              rw [h, List.sum_cons] at this
              omega
          simp [h0, Composition.ones]
        · rintro rfl; simp [Composition.ones]
      rw [hcard, Finset.sum_singleton]
      simp [Composition.ones]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro c hc
      exfalso
      have hlen : c.length = 0 := (mem_filter.mp hc).2
      have hnil : c.blocks = [] := List.eq_nil_of_length_eq_zero hlen
      have hsum := c.blocks_sum
      rw [hnil, List.sum_nil] at hsum
      omega
  | succ l ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    have hsplit : ∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 logSeriesQ * PowerSeries.coeff p.2 (logSeriesQ ^ l) =
        ∑ a ∈ Finset.Icc 1 n,
          triangularLogCoeff a *
            ∑ c' ∈ (Finset.univ : Finset (Composition (n - a))).filter
              (fun c' => c'.length = l),
              (c'.blocks.map triangularLogCoeff).prod := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a logSeriesQ * PowerSeries.coeff b (logSeriesQ ^ l))]
      rw [Finset.sum_range_succ']
      have h0 : PowerSeries.coeff 0 logSeriesQ = 0 := by simp [logSeriesQ]
      rw [h0, zero_mul, add_zero]
      refine Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_range] at hi; simp only [mem_Icc]; omega
      · intro i₁ _ i₂ _ h; dsimp only at h; omega
      · intro a ha; simp only [mem_coe, mem_Icc] at ha
        exact ⟨a - 1, by simp only [mem_coe, mem_range]; omega, by dsimp only; omega⟩
      · intro i _
        rw [ih, logSeriesQ, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero i)]
    rw [hsplit]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    let consComp (s : Σ a : ℕ, Composition (n - a)) : Composition n :=
      if h : 1 ≤ s.1 ∧ s.1 ≤ n then
        ⟨s.1 :: s.2.blocks,
          fun {x} hx =>
            (List.mem_cons.mp hx).elim (fun h' => by omega) (fun hx' => s.2.blocks_pos hx'),
          by rw [List.sum_cons, s.2.blocks_sum]; omega⟩
      else Composition.ones n
    let splitComp (c : Composition n) : Σ a : ℕ, Composition (n - a) :=
      match h : c.blocks with
      | [] => ⟨0, Composition.ones n⟩
      | a :: tl =>
        ⟨a, ⟨tl,
          fun {x} hx => c.blocks_pos (by rw [h]; exact List.mem_cons_of_mem a hx),
          by
            have hsum := c.blocks_sum
            rw [h, List.sum_cons] at hsum
            omega⟩⟩
    refine Finset.sum_nbij' consComp splitComp ?_ ?_ ?_ ?_ ?_
    · intro ⟨a, c'⟩ hs
      simp only [mem_sigma, mem_Icc, mem_filter, mem_univ, true_and] at hs
      dsimp only [consComp]
      rw [dite_eq_left hs.1]
      simp only [mem_filter, mem_univ, true_and, Composition.length, List.length_cons]
      have hlen : c'.blocks.length = l := hs.2
      omega
    · intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc
      have hne : c.blocks ≠ [] := by
        intro h0
        have : c.length = 0 := by simp [Composition.length, h0]
        omega
      obtain ⟨a, tl, h⟩ := List.exists_cons_of_ne_nil hne
      have hsp : splitComp c = ⟨a, ⟨tl,
          fun {x} hx => c.blocks_pos (by rw [h]; exact List.mem_cons_of_mem a hx),
          by have hsum := c.blocks_sum; rw [h, List.sum_cons] at hsum; omega⟩⟩ := by
        dsimp only [splitComp]
        split
        · exfalso; exact hne ‹_›
        · rename_i a' tl' h'
          rw [h] at h'
          obtain ⟨rfl, rfl⟩ := List.cons.inj h'
          rfl
      rw [hsp]
      simp only [mem_sigma, mem_Icc, mem_filter, mem_univ, true_and]
      have ha : 0 < a := c.blocks_pos (by rw [h]; simp)
      have hsum := c.blocks_sum
      rw [h, List.sum_cons] at hsum
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hlen : c.blocks.length = l + 1 := hc
      rw [h, List.length_cons] at hlen
      simpa [Composition.length] using Nat.succ.inj hlen
    · intro ⟨a, c'⟩ hs
      simp only [mem_sigma, mem_Icc, mem_filter, mem_univ, true_and] at hs
      dsimp only [consComp, splitComp]
      rw [dite_eq_left hs.1]
    · intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc
      have hne : c.blocks ≠ [] := by
        intro h0
        have : c.length = 0 := by simp [Composition.length, h0]
        omega
      obtain ⟨a, tl, h⟩ := List.exists_cons_of_ne_nil hne
      have ha : 0 < a := c.blocks_pos (by rw [h]; simp)
      have hsum := c.blocks_sum
      rw [h, List.sum_cons] at hsum
      have hcond : 1 ≤ a ∧ a ≤ n := ⟨by omega, by omega⟩
      have hsp : splitComp c = ⟨a, ⟨tl,
          fun {x} hx => c.blocks_pos (by rw [h]; exact List.mem_cons_of_mem a hx),
          by omega⟩⟩ := by
        dsimp only [splitComp]
        split
        · exfalso; exact hne ‹_›
        · rename_i a' tl' h'
          rw [h] at h'
          obtain ⟨rfl, rfl⟩ := List.cons.inj h'
          rfl
      rw [hsp]
      dsimp only [consComp]
      rw [dite_eq_left hcond]
      ext1
      exact h.symm
    · intro ⟨a, c'⟩ hs
      simp only [mem_sigma, mem_Icc, mem_filter, mem_univ, true_and] at hs
      dsimp only [consComp]
      rw [dite_eq_left hs.1]
      rfl

end TriangularLogProof

/-- **Recurrence for triangular representation numbers.** For an integer $k$, let $t_k(n)$ be the
coefficient of $q^n$ in $\psi(q)^k$, where $\psi(q) = \sum_{m \ge 0} q^{m(m+1)/2}$. For $m \ge 1$
let $b_m = \sum_{d \mid m,\ m/d \text{ odd}} 1/d - \sum_{d \mid m,\ m/d \text{ even}} 1/d$, the
coefficient of $q^m$ in $\log \psi(q)$. Then for every integer $k$ and natural number $n$,

$$t_k(n + 1) = \sum_{j=0}^{n} \frac{k (j + 1)\, b_{j+1}}{n + 1}\, t_k(n - j).$$

Source: Alegri and Christopher, *On Formulas, Recurrences, and Congruences for
Representations of Integers as Sums of Squares and Triangular Numbers*, INTEGERS
26 (2026), Article A93, Corollary 1, second recurrence (`integers-2026-A93-cor-1`). -/
public theorem sumOfTriangularRepCount_succ (k : ℤ) (n : ℕ) :
    (sumOfTriangularRepCount k (n + 1) : ℚ) =
      ∑ j ∈ Finset.range (n + 1),
        (k : ℚ) * (j + 1) * triangularLogCoeff (j + 1) / (n + 1) *
          sumOfTriangularRepCount k (n - j) := by
  have h := congrArg (PowerSeries.coeff (n + 1)) (TriangularLogProof.deriv_zpow_psiQ k)
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a TriangularLogProof.logDerivQ *
        PowerSeries.coeff b ((TriangularLogProof.isUnit_psiQ.unit ^ k :
          TriangularLogProof.QPSˣ) : TriangularLogProof.QPS)),
    Finset.sum_range_succ'] at h
  have h0 : PowerSeries.coeff 0 TriangularLogProof.logDerivQ = 0 := by
    simp [TriangularLogProof.logDerivQ]
  rw [h0, zero_mul, add_zero] at h
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [TriangularLogProof.sumOfTriangularRepCount_cast]
  apply mul_left_cancel₀ hn1
  have hlhs : ((n + 1 : ℕ) : ℚ) *
        PowerSeries.coeff (n + 1) ((TriangularLogProof.isUnit_psiQ.unit ^ k :
          TriangularLogProof.QPSˣ) : TriangularLogProof.QPS) =
      (k : ℚ) * ∑ j ∈ Finset.range (n + 1),
        ((j + 1 : ℕ) : ℚ) * triangularLogCoeff (j + 1) *
          (sumOfTriangularRepCount k (n - j) : ℚ) := by
    rw [show ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) _ =
        PowerSeries.coeff (n + 1) _ * ((n : ℚ) + 1) by push_cast; ring, h]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [TriangularLogProof.logDerivQ, PowerSeries.coeff_mk,
      TriangularLogProof.sumOfTriangularRepCount_cast]
    simp only [Nat.add_sub_add_right]
  rw [hlhs, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  field_simp [hn1]

/-- **Composition formula for triangular representation numbers.** For an integer $k$, let $t_k(n)$
be the coefficient of $q^n$ in $\psi(q)^k$, where $\psi(q) = \sum_{m \ge 0} q^{m(m+1)/2}$. For
$m \ge 1$ let
$b_m = \sum_{d \mid m,\ m/d \text{ odd}} 1/d - \sum_{d \mid m,\ m/d \text{ even}} 1/d$, the
coefficient of $q^m$ in $\log \psi(q)$. Then for every integer $k$ and natural number $n$,

$$t_k(n) = \sum_{(w_1, \dots, w_l)} \frac{k^l}{l!}\, b_{w_1} \cdots b_{w_l},$$

where the sum runs over all compositions $(w_1, \dots, w_l)$ of $n$, that is, all tuples of positive
integers with sum $n$, of every length $l$ (for $n = 0$, only the empty composition).

The source prints $b_m$ with the parity condition on $d$ instead of $m/d$; with that coefficient the
formula fails, giving $t_1(2) = 1$ although $t_1(2) = 0$.

Source: Alegri and Christopher, *On Formulas, Recurrences, and Congruences for
Representations of Integers as Sums of Squares and Triangular Numbers*, INTEGERS
26 (2026), Article A93, Theorem 2 (`integers-2026-A93-thm-2`). -/
public theorem sumOfTriangularRepCount_eq_sum_compositions (k : ℤ) (n : ℕ) :
    (sumOfTriangularRepCount k n : ℚ) =
      ∑ c : Composition n, (k : ℚ) ^ c.length / (c.length.factorial : ℚ) *
        (c.blocks.map triangularLogCoeff).prod := by
  let g (m : ℕ) : ℚ :=
    ∑ c : Composition m, (k : ℚ) ^ c.length / (c.length.factorial : ℚ) *
      (c.blocks.map triangularLogCoeff).prod
  have hg_eq : ∀ N m : ℕ, m ≤ N →
      g m = PowerSeries.coeff m
        (∑ l ∈ Finset.range (N + 1),
          PowerSeries.C ((k : ℚ) ^ l / (l.factorial : ℚ)) *
            TriangularLogProof.logSeriesQ ^ l) := by
    intro N m hm
    rw [map_sum]
    simp_rw [PowerSeries.coeff_C_mul, TriangularLogProof.coeff_logSeriesQ_pow, Finset.mul_sum]
    dsimp only [g]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Composition.length)
      (t := Finset.range (N + 1)) (fun c _ => Finset.mem_range.mpr (by
        have := c.length_le; omega))]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro c hc
    rw [(Finset.mem_filter.mp hc).2]
  have hg0 : g 0 = 1 := by
    rw [hg_eq 0 0 le_rfl]
    simp
  have hg_succ : ∀ m : ℕ, g (m + 1) =
      ∑ j ∈ Finset.range (m + 1),
        (k : ℚ) * (j + 1) * triangularLogCoeff (j + 1) / (m + 1) * g (m - j) := by
    intro m
    let G : TriangularLogProof.QPS :=
      ∑ l ∈ Finset.range (m + 2),
        PowerSeries.C ((k : ℚ) ^ l / (l.factorial : ℚ)) * TriangularLogProof.logSeriesQ ^ l
    let Gprev : TriangularLogProof.QPS :=
      ∑ l ∈ Finset.range (m + 1),
        PowerSeries.C ((k : ℚ) ^ l / (l.factorial : ℚ)) * TriangularLogProof.logSeriesQ ^ l
    have hderivG : TriangularLogProof.q * PowerSeries.derivative (R := ℚ) G =
        PowerSeries.C (k : ℚ) * TriangularLogProof.logDerivQ * Gprev := by
      dsimp only [G, Gprev]
      rw [map_sum, Finset.sum_range_succ']
      have hzero : PowerSeries.derivative (R := ℚ)
          (PowerSeries.C ((k : ℚ) ^ 0 / ((Nat.factorial 0 : ℕ) : ℚ)) *
            TriangularLogProof.logSeriesQ ^ 0) = 0 := by
        simp
      rw [hzero, add_zero, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, mul_zero,
        add_zero, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      have hfac : ((k : ℚ) ^ (l + 1) / ((l + 1).factorial : ℚ)) * ((l + 1 : ℕ) : ℚ) =
          (k : ℚ) * ((k : ℚ) ^ l / (l.factorial : ℚ)) := by
        rw [Nat.factorial_succ, pow_succ']
        have hl : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
        have hl1 : ((l + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        push_cast
        field_simp [hl, hl1]
      calc TriangularLogProof.q * (PowerSeries.C ((k : ℚ) ^ (l + 1) / ((l + 1).factorial : ℚ)) *
              (((l + 1 : ℕ) : TriangularLogProof.QPS) * (TriangularLogProof.logSeriesQ ^ l *
                PowerSeries.derivative (R := ℚ) TriangularLogProof.logSeriesQ)))
          = PowerSeries.C (((k : ℚ) ^ (l + 1) / ((l + 1).factorial : ℚ)) *
              ((l + 1 : ℕ) : ℚ)) *
              (TriangularLogProof.q *
                PowerSeries.derivative (R := ℚ) TriangularLogProof.logSeriesQ) *
              TriangularLogProof.logSeriesQ ^ l := by
            rw [map_mul, map_natCast]; ring
        _ = PowerSeries.C ((k : ℚ) * ((k : ℚ) ^ l / (l.factorial : ℚ))) *
              TriangularLogProof.logDerivQ * TriangularLogProof.logSeriesQ ^ l := by
            rw [hfac, TriangularLogProof.x_mul_deriv_logSeriesQ]
        _ = _ := by rw [map_mul]; ring
    have hc := congrArg (PowerSeries.coeff (m + 1)) hderivG
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a TriangularLogProof.logDerivQ * PowerSeries.coeff b Gprev),
      Finset.sum_range_succ'] at hc
    have h0 : PowerSeries.coeff 0 TriangularLogProof.logDerivQ = 0 := by
      simp [TriangularLogProof.logDerivQ]
    rw [h0, zero_mul, add_zero] at hc
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hm1
    have hlhs : ((m + 1 : ℕ) : ℚ) * g (m + 1) =
        (k : ℚ) * ∑ j ∈ Finset.range (m + 1),
          ((j + 1 : ℕ) : ℚ) * triangularLogCoeff (j + 1) * g (m - j) := by
      rw [hg_eq (m + 1) (m + 1) le_rfl,
        show ((m + 1 : ℕ) : ℚ) * PowerSeries.coeff (m + 1) G =
          PowerSeries.coeff (m + 1) G * ((m : ℚ) + 1) by push_cast; ring, hc]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [TriangularLogProof.logDerivQ, PowerSeries.coeff_mk]
      simp only [Nat.add_sub_add_right]
      rw [hg_eq m (m - j) (Nat.sub_le m j)]
    rw [hlhs, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    field_simp [hm1]
  change (sumOfTriangularRepCount k n : ℚ) = g n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [hg0, TriangularLogProof.sumOfTriangularRepCount_cast,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have h1 : PowerSeries.constantCoeff ((TriangularLogProof.isUnit_psiQ.unit ^ k :
            TriangularLogProof.QPSˣ) : TriangularLogProof.QPS) = 1 := by
        have hpsi : PowerSeries.constantCoeff TriangularLogProof.psiQ = 1 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
          exact TriangularLogProof.coeff_psiQ_zero
        rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
        · rw [zpow_natCast, Units.val_pow_eq_pow_val, TriangularLogProof.isUnit_psiQ.unit_spec,
            map_pow, hpsi, one_pow]
        · have hmul : ((TriangularLogProof.isUnit_psiQ.unit ^ (-(m : ℤ)) :
                TriangularLogProof.QPSˣ) : TriangularLogProof.QPS) *
              TriangularLogProof.psiQ ^ m = 1 := by
            have h := congrArg Units.val (show TriangularLogProof.isUnit_psiQ.unit ^ (-(m : ℤ)) *
                TriangularLogProof.isUnit_psiQ.unit ^ (m : ℤ) = 1 by
              rw [← zpow_add, neg_add_cancel, zpow_zero])
            rw [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val,
              TriangularLogProof.isUnit_psiQ.unit_spec, Units.val_one] at h
            exact h
          have hc := congrArg (PowerSeries.constantCoeff (R := ℚ)) hmul
          rw [map_mul, map_pow, hpsi, one_pow, mul_one, map_one] at hc
          exact hc
      exact h1
    | succ m =>
      rw [sumOfTriangularRepCount_succ, hg_succ]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < m + 1 := Finset.mem_range.mp hj
      rw [ih (m - j) (by omega)]

end

end MetaMathlibExt
