/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_LanglandsTunnell_CubicInduction_compactPicture_bottom_mem_
of_transitionStable_degree_le_two.lean`
and
`P2M/Sol/S_LanglandsTunnell_CubicInduction_compactPicture_bottom_mem_of_
transitionStable_degree_le_two.lean`
in https://github.com/anthropics/fermats-last-theorem
at commit 6e837e75355538c7f80bab5b956861e86c4eacc2:
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The source is machine-generated proof code built around a proof-extraction
framework; the statement and proof are reused here with that machinery
removed and the name restated in Mathlib style.

The upstream NOTICE also credits Mathlib as a whole:
https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Stability of the bottom harmonic components in three variables

For polynomials in three complex variables, the operator `cubicXi ν` packages
a diagonal weight term and the three rotation-type terms
`X_i ∂_j - X_j ∂_i`. The lowering operators `cubicLowerTwo`, `cubicLowerOne`
and the same-degree operator `cubicSameTwo` are second-order contractions of
that matrix. On the two-dimensional space of diagonal quadratics
`X_0^2 - X_2^2`, `X_1^2 - X_2^2` and on the mixed quadratics `X_0 X_1`,
`X_0 X_2`, these operators act by explicit scalar matrices (the
characterization lemmas below). For the two weight parameters `cubicNu12` and
`cubicNu13` the relevant scalar factors have nonzero real part, so any
transition-stable pair of subspaces either is trivial or already contains
the expected bottom vector (`1`, `X_2`, or `X_1`).
-/

@[expose] public section

open MvPolynomial

/-- Polynomials in three complex variables. -/
public abbrev CubicPoly := MvPolynomial (Fin 3) ℂ

/-- The rotation-and-weight operator on a polynomial: diagonal weight part
plus the three terms `-(X_{max} ∂_{min} - X_{min} ∂_{max})`. -/
public noncomputable def cubicXi (ν : Fin 3 → ℂ) (p : CubicPoly) :
    Matrix (Fin 3) (Fin 3) CubicPoly :=
  Matrix.of fun c d =>
    if c = d then MvPolynomial.C (2 * (ν c + (![1, 0, -1] : Fin 3 → ℂ) c)) * p
    else -(MvPolynomial.X (max c d) * MvPolynomial.pderiv (min c d) p -
      MvPolynomial.X (min c d) * MvPolynomial.pderiv (max c d) p)

/-- The full second-derivative contraction of a matrix of polynomials. -/
public noncomputable def cubicLowerTwo (M : Matrix (Fin 3) (Fin 3) CubicPoly) : CubicPoly :=
  ∑ c : Fin 3, ∑ d : Fin 3, MvPolynomial.pderiv c (MvPolynomial.pderiv d (M c d))

/-- The cubic-weighted second-derivative contraction. -/
public noncomputable def cubicLowerOne (M : Matrix (Fin 3) (Fin 3) CubicPoly) : CubicPoly :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
    MvPolynomial.C ((((a : ℕ) : ℂ) - ((c : ℕ) : ℂ)) * (((c : ℕ) : ℂ) - ((d : ℕ) : ℂ)) *
      (((d : ℕ) : ℂ) - ((a : ℕ) : ℂ)) / 2) *
      (MvPolynomial.X c * MvPolynomial.pderiv b (MvPolynomial.pderiv d (M a b)))

/-- The Euler-type contraction `∑ X_c ∂_d (M c d)`. -/
public noncomputable def cubicQSum (M : Matrix (Fin 3) (Fin 3) CubicPoly) : CubicPoly :=
  ∑ c : Fin 3, ∑ d : Fin 3, MvPolynomial.X c * MvPolynomial.pderiv d (M c d)

/-- The same-degree operator `6 • qsum - (X_0^2+X_1^2+X_2^2) • Δ(qsum)`. -/
public noncomputable def cubicSameTwo (M : Matrix (Fin 3) (Fin 3) CubicPoly) : CubicPoly :=
  MvPolynomial.C (6 : ℂ) * (∑ c : Fin 3, ∑ d : Fin 3,
      MvPolynomial.X c * MvPolynomial.pderiv d (M c d)) -
    (∑ i : Fin 3, MvPolynomial.X i ^ 2) *
      (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i
        (∑ c : Fin 3, ∑ d : Fin 3, MvPolynomial.X c * MvPolynomial.pderiv d (M c d))))

/-- The first weight parameter, with weights `(-1/2 + τi, 1/2 + τi, τ₃i)`. -/
public noncomputable def cubicNu12 (τ τ₃ : ℝ) : Fin 3 → ℂ :=
  ![-1 / 2 + τ * Complex.I, 1 / 2 + τ * Complex.I, τ₃ * Complex.I]

/-- The second weight parameter, with the last two weights swapped. -/
public noncomputable def cubicNu13 (τ τ₃ : ℝ) : Fin 3 → ℂ :=
  ![-1 / 2 + τ * Complex.I, τ₃ * Complex.I, 1 / 2 + τ * Complex.I]

/-- Characterization of `cubicSameTwo` through `cubicQSum`. -/
public theorem cubicSameTwo_eq (M : Matrix (Fin 3) (Fin 3) CubicPoly) :
    cubicSameTwo M = C 6 * cubicQSum M - (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) *
      (pderiv 0 (pderiv 0 (cubicQSum M)) + pderiv 1 (pderiv 1 (cubicQSum M)) +
        pderiv 2 (pderiv 2 (cubicQSum M))) := by
  simp only [cubicSameTwo, cubicQSum, Fin.sum_univ_three]

/-- Expands `cubicXi`, puts iterated partial derivatives in increasing index order, and
closes the resulting polynomial identity by `ring`. -/
local macro "expand_cubicXi" : tactic => `(tactic| (
  simp only [cubicXi, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    max_def, min_def, Fin.reduceLE, Matrix.cons_val, map_add, map_sub, map_neg, pderiv_mul,
    pderiv_C, pderiv_X, Pi.single_apply, zero_mul, add_zero, zero_add, one_mul,
    pderiv_comm (1 : Fin 3) 0, pderiv_comm (2 : Fin 3) 0, pderiv_comm (2 : Fin 3) 1]
  simp only [map_add, map_mul, map_neg, map_one, map_ofNat]
  ring))

/-- Evaluates the partial derivatives of an explicit quadratic with constant coefficients
and closes the resulting polynomial identity by `ring`. -/
local macro "pderiv_quadratic" : tactic => `(tactic| (
  simp only [sq, Fin.isValue, map_add, map_sub, mul_add, mul_sub, pderiv_mul, pderiv_C,
    pderiv_X, pderiv_one, Pi.single_apply, map_zero, Fin.reduceEq, ite_true, ite_false,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one]
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat]
  ring))

/-- Explicit formula for `cubicLowerTwo (cubicXi ν p)`. -/
public theorem cubicLowerTwo_cubicXi (ν : Fin 3 → ℂ) (p : CubicPoly) :
    cubicLowerTwo (cubicXi ν p) = C 2 * ((C (ν 0) - 1) * pderiv 0 (pderiv 0 p) +
      C (ν 1) * pderiv 1 (pderiv 1 p) + (C (ν 2) + 1) * pderiv 2 (pderiv 2 p)
      + X 0 * pderiv 0 (pderiv 1 (pderiv 1 p)) + X 0 * pderiv 0 (pderiv 2 (pderiv 2 p))
      - X 1 * pderiv 1 (pderiv 0 (pderiv 0 p)) + X 1 * pderiv 1 (pderiv 2 (pderiv 2 p))
      - X 2 * pderiv 2 (pderiv 0 (pderiv 0 p)) -
        X 2 * pderiv 2 (pderiv 1 (pderiv 1 p))) := by
  simp only [cubicLowerTwo, Fin.sum_univ_three]
  expand_cubicXi

/-- Explicit expansion of `cubicLowerOne`. -/
public theorem cubicLowerOne_eq (M : Matrix (Fin 3) (Fin 3) CubicPoly) :
    cubicLowerOne M =
      (X 1 * pderiv 0 (pderiv 2 (M 0 0)) + X 1 * pderiv 1 (pderiv 2 (M 0 1)) +
        X 1 * pderiv 2 (pderiv 2 (M 0 2)))
      - (X 2 * pderiv 0 (pderiv 1 (M 0 0)) + X 2 * pderiv 1 (pderiv 1 (M 0 1)) +
        X 2 * pderiv 1 (pderiv 2 (M 0 2)))
      + (X 2 * pderiv 0 (pderiv 0 (M 1 0)) + X 2 * pderiv 0 (pderiv 1 (M 1 1)) +
        X 2 * pderiv 0 (pderiv 2 (M 1 2)))
      - (X 0 * pderiv 0 (pderiv 2 (M 1 0)) + X 0 * pderiv 1 (pderiv 2 (M 1 1)) +
        X 0 * pderiv 2 (pderiv 2 (M 1 2)))
      + (X 0 * pderiv 0 (pderiv 1 (M 2 0)) + X 0 * pderiv 1 (pderiv 1 (M 2 1)) +
        X 0 * pderiv 1 (pderiv 2 (M 2 2)))
      - (X 1 * pderiv 0 (pderiv 0 (M 2 0)) + X 1 * pderiv 0 (pderiv 1 (M 2 1)) +
        X 1 * pderiv 0 (pderiv 2 (M 2 2))) := by
  simp only [cubicLowerOne, Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    pderiv_comm (1 : Fin 3) 0, pderiv_comm (2 : Fin 3) 0, pderiv_comm (2 : Fin 3) 1]
  norm_num
  ring

/-- Explicit formula for `cubicLowerOne (cubicXi ν p)`. -/
public theorem cubicLowerOne_cubicXi (ν : Fin 3 → ℂ) (p : CubicPoly) :
    cubicLowerOne (cubicXi ν p) = C 2 * (C (ν 1 - ν 0 + 1) * (X 2 * pderiv 0 (pderiv 1 p))
      + C (ν 0 - ν 2 - 1) * (X 1 * pderiv 0 (pderiv 2 p))
      + C (ν 2 - ν 1 + 1) * (X 0 * pderiv 1 (pderiv 2 p))
      + X 2 * (X 1 * pderiv 1 (pderiv 0 (pderiv 1 p)))
      - X 1 * (X 1 * pderiv 1 (pderiv 0 (pderiv 2 p)))
      - X 0 * (X 2 * pderiv 1 (pderiv 1 (pderiv 1 p)))
      + X 0 * (X 1 * pderiv 1 (pderiv 1 (pderiv 2 p)))) := by
  rw [cubicLowerOne_eq]
  expand_cubicXi

/-- Explicit formula for `cubicQSum (cubicXi ν p)`. -/
public theorem cubicQSum_cubicXi (ν : Fin 3 → ℂ) (p : CubicPoly) :
    cubicQSum (cubicXi ν p) = C 2 * (C (ν 0) * (X 0 * pderiv 0 p) +
      C (ν 1) * (X 1 * pderiv 1 p) + C (ν 2) * (X 2 * pderiv 2 p))
      + X 0 ^ 2 * (pderiv 1 (pderiv 1 p) + pderiv 2 (pderiv 2 p))
      + X 1 ^ 2 * (pderiv 2 (pderiv 2 p) - pderiv 0 (pderiv 0 p))
      - X 2 ^ 2 * (pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p)) := by
  simp only [cubicQSum, Fin.sum_univ_three]
  expand_cubicXi

/-- `cubicLowerTwo ∘ cubicXi ν` on diagonal quadratics is a constant. -/
public theorem cubicLowerTwo_cubicXi_diagQuad (ν : Fin 3 → ℂ) (α β : ℂ) :
    cubicLowerTwo (cubicXi ν (C α * (X 0 ^ 2 - X 2 ^ 2) + C β * (X 1 ^ 2 - X 2 ^ 2))) =
      C (4 * (α * (ν 0 - ν 2 - 2) + β * (ν 1 - ν 2 - 1))) := by
  rw [cubicLowerTwo_cubicXi]
  pderiv_quadratic

/-- `cubicSameTwo ∘ cubicXi ν` preserves the diagonal-quadratic plane, with the
explicit scalar action below. -/
public theorem cubicSameTwo_cubicXi_diagQuad (ν : Fin 3 → ℂ) (α β : ℂ) :
    cubicSameTwo (cubicXi ν (C α * (X 0 ^ 2 - X 2 ^ 2) + C β * (X 1 ^ 2 - X 2 ^ 2))) =
      C (16 * α * ν 0 + 8 * α * ν 2 + 4 * α - 8 * β * ν 1 + 8 * β * ν 2 + 8 * β) *
        (X 0 ^ 2 - X 2 ^ 2)
      + C (-8 * α * ν 0 + 8 * α * ν 2 - 8 * α + 16 * β * ν 1 + 8 * β * ν 2 - 4 * β) *
        (X 1 ^ 2 - X 2 ^ 2) := by
  rw [cubicSameTwo_eq, cubicQSum_cubicXi]
  pderiv_quadratic

/-- `cubicLowerOne ∘ cubicXi ν` sends `X_0 X_1` to a multiple of `X_2`. -/
public theorem cubicLowerOne_cubicXi_X01 (ν : Fin 3 → ℂ) (z : ℂ) :
    cubicLowerOne (cubicXi ν (C z * (X 0 * X 1))) = C (-2 * z * (ν 0 - ν 1 - 1)) * X 2 := by
  rw [cubicLowerOne_cubicXi]
  pderiv_quadratic

/-- `cubicLowerOne ∘ cubicXi ν` sends `X_0 X_2` to a multiple of `X_1`. -/
public theorem cubicLowerOne_cubicXi_X02 (ν : Fin 3 → ℂ) (z : ℂ) :
    cubicLowerOne (cubicXi ν (C z * (X 0 * X 2))) = C (2 * z * (ν 0 - ν 2 - 1)) * X 1 := by
  rw [cubicLowerOne_cubicXi]
  pderiv_quadratic

/-- A nonzero submodule contained in the line `span ℂ {v}` contains `v`. -/
private lemma mem_of_le_span_singleton_of_ne_bot (S : Submodule ℂ CubicPoly) (v : CubicPoly)
    (hS : S ≤ Submodule.span ℂ {v}) (h : S ≠ ⊥) : v ∈ S := by
  by_contra hv
  have hd : Disjoint S (Submodule.span ℂ {v}) :=
    Submodule.disjoint_span_singleton_of_notMem hv
  exact h (hd.eq_bot_of_le hS)

private theorem one_mem_of_stable (ν : Fin 3 → ℂ)
    (h01 : ν 0 - ν 1 - 1 ≠ 0) (h02 : ν 0 - ν 2 - 1 ≠ 0) (h12 : ν 1 - ν 2 - 1 ≠ 0)
    (S₀ S₂ : Submodule ℂ CubicPoly)
    (hS₀ : S₀ ≤ Submodule.span ℂ {(1 : CubicPoly)})
    (hS₂ : S₂ ≤ Submodule.span ℂ {(X 0 ^ 2 - X 2 ^ 2 : CubicPoly), X 1 ^ 2 - X 2 ^ 2})
    (hst : ∀ p ∈ S₂, cubicLowerTwo (cubicXi ν p) ∈ S₀ ∧ cubicSameTwo (cubicXi ν p) ∈ S₂)
    (hne : S₀ ≠ ⊥ ∨ S₂ ≠ ⊥) : (1 : CubicPoly) ∈ S₀ := by
  have key (L : ℂ) (h : C L ∈ S₀) : L = 0 ∨ (1 : CubicPoly) ∈ S₀ :=
    or_iff_not_imp_left.2 fun hL =>
      (S₀.smul_mem_iff hL).1 (by rwa [smul_eq_C_mul, mul_one])
  rcases hne with h0 | h2
  · exact mem_of_le_span_singleton_of_ne_bot S₀ 1 hS₀ h0
  · obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).1 h2
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 (hS₂ hp)
    rw [smul_eq_C_mul, smul_eq_C_mul] at hp hp0
    obtain ⟨hL1, hS⟩ := hst _ hp
    obtain ⟨hL2, -⟩ := hst _ hS
    rw [cubicLowerTwo_cubicXi_diagQuad] at hL1
    rw [cubicSameTwo_cubicXi_diagQuad, cubicLowerTwo_cubicXi_diagQuad] at hL2
    refine (key _ hL1).elim (fun hz1 => ?_) id
    refine (key _ hL2).elim (fun hz2 => absurd ?_ hp0) id
    have hdet : (ν 0 - ν 1 - 1) * (ν 0 - ν 2 - 1) * (ν 1 - ν 2 - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h01 h02) h12
    have hα : α = 0 := by
      have e : α * ((ν 0 - ν 1 - 1) * (ν 0 - ν 2 - 1) * (ν 1 - ν 2 - 1)) = 0 := by
        linear_combination
          (-(-2 * ν 0 * ν 1 + 2 * ν 0 * ν 2 + 2 * ν 0 + 4 * ν 1 ^ 2 - ν 1 -
            4 * ν 2 ^ 2 - 7 * ν 2 - 3) / 24) * hz1
          + ((ν 1 - ν 2 - 1) / 96) * hz2
      exact (mul_eq_zero.1 e).resolve_right hdet
    have hβ : β = 0 := by
      have e : β * ((ν 0 - ν 1 - 1) * (ν 0 - ν 2 - 1) * (ν 1 - ν 2 - 1)) = 0 := by
        linear_combination
          ((4 * ν 0 ^ 2 - 2 * ν 0 * ν 1 - 5 * ν 0 + 2 * ν 1 * ν 2 - 2 * ν 1 -
            4 * ν 2 ^ 2 - 5 * ν 2) / 24) * hz1
          + (-(ν 0 - ν 2 - 2) / 96) * hz2
      exact (mul_eq_zero.1 e).resolve_right hdet
    simp [hα, hβ]

/-- Let `S₁` and `S₂` lie in the lines spanned by `v` and `w`, and let `cubicLowerOne (cubicXi ν ·)`
map `S₂` into `S₁` and `C 1 * w` to `C L * v` with `L ≠ 0`. If `S₁` or `S₂` is nonzero,
then `S₁` contains `v`. -/
private theorem mem_of_lowerOne_stable (ν : Fin 3 → ℂ) {v w : CubicPoly} {L : ℂ} (hL : L ≠ 0)
    (hw : cubicLowerOne (cubicXi ν (C 1 * w)) = C L * v) (S₁ S₂ : Submodule ℂ CubicPoly)
    (hS₁ : S₁ ≤ Submodule.span ℂ {v}) (hS₂ : S₂ ≤ Submodule.span ℂ {w})
    (hst : ∀ p ∈ S₂, cubicLowerOne (cubicXi ν p) ∈ S₁) (hne : S₁ ≠ ⊥ ∨ S₂ ≠ ⊥) : v ∈ S₁ := by
  rcases hne with h1 | h2
  · exact mem_of_le_span_singleton_of_ne_bot S₁ v hS₁ h1
  · have h := hst _ (mem_of_le_span_singleton_of_ne_bot S₂ w hS₂ h2)
    rw [← one_mul w, ← C_1, hw, ← smul_eq_C_mul] at h
    exact (S₁.smul_mem_iff hL).1 h

/-- Transition stability at the two weight parameters forces the bottom
vectors into the stable subspaces: a stable pair on constants and diagonal
quadratics contains `1`; a stable pair on `X_2` and `X_0 X_1` contains `X_2`;
and the swapped parameter gives `1` and `X_1` in the same way. -/
public theorem cubicBottom_mem_of_transitionStable_degree_le_two (τ τ₃ : ℝ) :
    (∀ S₀ S₂ : Submodule ℂ (MvPolynomial (Fin 3) ℂ),
      S₀ ≤ Submodule.span ℂ {(1 : MvPolynomial (Fin 3) ℂ)} →
      S₂ ≤ Submodule.span ℂ {MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2 ^ 2,
        MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2} →
      (∀ p ∈ S₂, cubicLowerTwo (cubicXi (cubicNu12 τ τ₃) p) ∈ S₀ ∧
        cubicSameTwo (cubicXi (cubicNu12 τ τ₃) p) ∈ S₂) →
      (S₀ ≠ ⊥ ∨ S₂ ≠ ⊥) → (1 : MvPolynomial (Fin 3) ℂ) ∈ S₀) ∧
    (∀ S₁ S₂ : Submodule ℂ (MvPolynomial (Fin 3) ℂ),
      S₁ ≤ Submodule.span ℂ {(MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ)} →
      S₂ ≤ Submodule.span ℂ {(MvPolynomial.X 0 * MvPolynomial.X 1 :
        MvPolynomial (Fin 3) ℂ)} →
      (∀ p ∈ S₂, cubicLowerOne (cubicXi (cubicNu12 τ τ₃) p) ∈ S₁) →
      (S₁ ≠ ⊥ ∨ S₂ ≠ ⊥) → (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∈ S₁) ∧
    (∀ S₀ S₂ : Submodule ℂ (MvPolynomial (Fin 3) ℂ),
      S₀ ≤ Submodule.span ℂ {(1 : MvPolynomial (Fin 3) ℂ)} →
      S₂ ≤ Submodule.span ℂ {MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2 ^ 2,
        MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2} →
      (∀ p ∈ S₂, cubicLowerTwo (cubicXi (cubicNu13 τ τ₃) p) ∈ S₀ ∧
        cubicSameTwo (cubicXi (cubicNu13 τ τ₃) p) ∈ S₂) →
      (S₀ ≠ ⊥ ∨ S₂ ≠ ⊥) → (1 : MvPolynomial (Fin 3) ℂ) ∈ S₀) ∧
    (∀ S₁ S₂ : Submodule ℂ (MvPolynomial (Fin 3) ℂ),
      S₁ ≤ Submodule.span ℂ {(MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ)} →
      S₂ ≤ Submodule.span ℂ {(MvPolynomial.X 0 * MvPolynomial.X 2 :
        MvPolynomial (Fin 3) ℂ)} →
      (∀ p ∈ S₂, cubicLowerOne (cubicXi (cubicNu13 τ τ₃) p) ∈ S₁) →
      (S₁ ≠ ⊥ ∨ S₂ ≠ ⊥) → (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) ∈ S₁) := by
  refine ⟨one_mem_of_stable _ ?_ ?_ ?_,
    mem_of_lowerOne_stable _ (mul_ne_zero (by norm_num) ?_) (cubicLowerOne_cubicXi_X01 _ 1),
    one_mem_of_stable _ ?_ ?_ ?_,
    mem_of_lowerOne_stable _ (mul_ne_zero (by norm_num) ?_) (cubicLowerOne_cubicXi_X02 _ 1)⟩
  all_goals
    refine ne_of_apply_ne Complex.re ?_
    simp [cubicNu12, cubicNu13]
    norm_num
