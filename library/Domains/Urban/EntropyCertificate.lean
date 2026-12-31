/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import MathlibExt.LinearAlgebra.Matrix.SinkhornMargins
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Entropy optimality certificate

For finite tables with positive `K`, row scales `a`, and column
scales `b`, put `T i j = a i * K i j * b j`. Every nonnegative
table `S` with the same row and column margins as `T` satisfies
`F(S) - F(T) = ∑ i j, T i j * klFun (S i j / T i j) ≥ 0`, where
`F(S) = ∑ i j, S i j * log (S i j / K i j)`: the scaled table `T`
minimizes the entropy functional over its margin class, and the
Kullback-Leibler-style sum is the optimality certificate.

## Main results

- `SinkhornMargins.entropy_optimality_certificate`: the identity
  and its nonnegativity, for general finite index types.
- `SinkhornMargins.entropy_optimality_certificate_scaledTable`:
  the certificate stated for the canonical scaled table
  `SinkhornMargins.scaledTable`.

The entropy functional is the finite I-divergence-style
objective `F(S) = ∑ i j, S i j * log (S i j / K i j)` with
reference kernel `K`, minimized over the linear row/column
margin constraints. The formal statement below is the exact
finite algebraic certificate for that objective and those
constraints: it assumes the scaled table and its margins and
proves optimality directly, without asserting existence of
scaling factors for prescribed margins.

## References

- R. Sinkhorn and P. Knopp, concerning nonnegative matrices
  and doubly stochastic matrices, *Pacific J. Math.* 21,
  1967 (matrix scaling to prescribed margins).
- I. Csiszár, I-divergence geometry of probability
  distributions and minimization problems, *Ann. Probab.* 3,
  1975 (entropy/I-projection minimization under linear
  constraints).
-/

@[expose] public section

open InformationTheory

namespace SinkhornMargins

private theorem klFun_entrywise_identity (s k aval bval : ℝ) (hk : 0 < k) (ha : 0 < aval)
    (hb : 0 < bval) (hs : 0 ≤ s) :
    (aval * k * bval) * klFun (s / (aval * k * bval))
      = s * Real.log (s / k) - (aval * k * bval) * Real.log ((aval * k * bval) / k)
        - (s - aval * k * bval) * Real.log aval
        - (s - aval * k * bval) * Real.log bval
        + (aval * k * bval - s) := by
  have hak := mul_pos ha hk
  have hT := mul_pos hak hb
  have hlog : Real.log (aval * k * bval) = Real.log aval + Real.log k + Real.log bval := by
    rw [Real.log_mul hak.ne' hb.ne', Real.log_mul ha.ne' hk.ne']
  rw [Real.log_div hT.ne' hk.ne', hlog]
  rcases hs.eq_or_lt with h | h
  · rw [← h, zero_div, klFun_zero]
    ring
  · rw [klFun_apply, mul_sub, mul_add, ← mul_assoc, mul_div_cancel₀ s hT.ne',
      Real.log_div h.ne' hT.ne', Real.log_div h.ne' hk.ne', hlog]
    ring

/-- Entropy optimality certificate. For finite index sets and
positive `K`, `a`, `b`, let `T i j = a i * K i j * b j`. Every
nonnegative table `S` with exactly the same row and column margins
as `T` satisfies
`F(S) - F(T) = ∑ i j, T i j * klFun (S i j / T i j) ≥ 0`, where
`F(S) = ∑ i j, S i j * log (S i j / K i j)` and zero entries use
the convention `log 0 = 0` (so a zero entry contributes `0` to
`F(S)` and `T i j` to the certificate sum). Hence `T` minimizes
`F` over its margin class. -/
theorem entropy_optimality_certificate {ι κ : Type*}
    [Fintype ι] [Fintype κ] (K S : ι → κ → ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (hK : ∀ i j, 0 < K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hS : ∀ i j, 0 ≤ S i j)
    (hrow : ∀ i, ∑ j, S i j = ∑ j, a i * K i j * b j)
    (hcol : ∀ j, ∑ i, S i j = ∑ i, a i * K i j * b j) :
    (∑ i, ∑ j, S i j * Real.log (S i j / K i j))
        - (∑ i, ∑ j, (a i * K i j * b j)
            * Real.log ((a i * K i j * b j) / K i j))
      = ∑ i, ∑ j, (a i * K i j * b j)
          * klFun (S i j / (a i * K i j * b j))
    ∧ 0 ≤ ∑ i, ∑ j, (a i * K i j * b j)
          * klFun (S i j / (a i * K i j * b j)) := by
  have hT : ∀ i j, 0 < a i * K i j * b j :=
    fun i j => mul_pos (mul_pos (ha i) (hK i j)) (hb j)
  constructor
  · have hcorrA : ∑ i, ∑ j, (S i j - a i * K i j * b j) * Real.log (a i) = 0 := by
      simp [← Finset.sum_mul, Finset.sum_sub_distrib, hrow]
    have hcorrB : ∑ i, ∑ j, (S i j - a i * K i j * b j) * Real.log (b j) = 0 := by
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, Finset.sum_sub_distrib, hcol]
    simp_rw [fun i j => klFun_entrywise_identity (S i j) (K i j) (a i) (b j)
      (hK i j) (ha i) (hb j) (hS i j)]
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hcorrA, hcorrB, hrow]
  · refine Finset.sum_nonneg fun i _ => ?_
    refine Finset.sum_nonneg fun j _ => ?_
    refine mul_nonneg (le_of_lt (hT i j)) (klFun_nonneg (div_nonneg (hS i j) ?_))
    exact le_of_lt (hT i j)

/-- The certificate for the canonical scaled table
`SinkhornMargins.scaledTable`: for positive `K`, `a`, `b`, every
nonnegative matrix `S` with the same row and column margins as
`scaledTable a K b` satisfies the entropy identity and the
nonnegativity of the certificate sum. -/
theorem entropy_optimality_certificate_scaledTable {m n : ℕ}
    (a : Fin m → ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (b : Fin n → ℝ)
    (S : Matrix (Fin m) (Fin n) ℝ)
    (hK : ∀ i j, 0 < K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hS : ∀ i j, 0 ≤ S i j)
    (hrow : ∀ i, ∑ j, S i j = ∑ j, scaledTable a K b i j)
    (hcol : ∀ j, ∑ i, S i j = ∑ i, scaledTable a K b i j) :
    (∑ i, ∑ j, S i j * Real.log (S i j / K i j))
        - (∑ i, ∑ j, scaledTable a K b i j
            * Real.log (scaledTable a K b i j / K i j))
      = ∑ i, ∑ j, scaledTable a K b i j
          * klFun (S i j / scaledTable a K b i j)
    ∧ 0 ≤ ∑ i, ∑ j, scaledTable a K b i j
          * klFun (S i j / scaledTable a K b i j) := by
  have h := entropy_optimality_certificate (fun i j => K i j)
    (fun i j => S i j) a b hK ha hb hS
    (fun i => by simpa only [scaledTable] using hrow i)
    (fun j => by simpa only [scaledTable] using hcol j)
  simpa only [scaledTable] using h

end SinkhornMargins
