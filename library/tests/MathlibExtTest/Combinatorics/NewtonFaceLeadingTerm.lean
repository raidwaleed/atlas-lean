/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.NewtonFaceLeadingTerm

namespace WantedExt.Combinatorics.NewtonFaceLeadingTermWanted.Test

open Filter Set
open scoped Topology

/-- Positive test for `leading_term_from_newton_face`: for `Q(x, Y) = x - Y^2` and
`Y(x) = √x = x^{1/2}` (`s = 1/2`, `b = 1`), the least support weight is `w = 1`, attained at the
two support exponents `(1, 0)` and `(0, 2)`. -/
example : ∃ w : ℝ, w = 1 ∧
    IsLeast ((fun e : Fin 2 →₀ ℕ => (e 0 : ℝ) + (1 / 2 : ℝ) * (e 1 : ℝ)) ''
      ((MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).support :
        Set (Fin 2 →₀ ℕ))) w := by
  let Q : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2
  have hQ : Q ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval ![(1 : ℂ), 0]) h0
    simp [Q] at this
  let Y : ℝ → ℂ := fun x => Complex.ofReal (Real.sqrt x)
  have hroot : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), Q.eval ![Complex.ofReal x, Y x] = 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    simp only [Q, Y, map_sub, map_pow, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx0, sub_self]
  have hlead : Tendsto (fun x : ℝ => Y x / (Real.rpow x (1 / 2 : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hsq : Real.sqrt x = Real.rpow x (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
    have hpos : (Real.rpow x (1 / 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos hx (1 / 2 : ℝ)).ne'
    simp only [Y, hsq, div_self hpos]
  obtain ⟨w, hleast, hpoly, htwo, _⟩ :=
    leading_term_from_newton_face Q hQ Y 1 one_ne_zero (1 / 2) (by norm_num) hroot hlead
  refine ⟨w, ?_, hleast⟩
  have h10 : (Finsupp.single 0 1) ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff]
    simp [Q, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow]
    split_ifs with heq
    · have := DFunLike.congr_fun heq 0
      simp at this
    · norm_num
  have h1mem : (1 : ℝ) ∈ (fun e : Fin 2 →₀ ℕ => (e 0 : ℝ) + (1 / 2 : ℝ) * (e 1 : ℝ)) ''
      (Q.support : Set (Fin 2 →₀ ℕ)) :=
    ⟨Finsupp.single 0 1, h10, by simp⟩
  have hw1 : w ≤ 1 := hleast.2 h1mem
  obtain ⟨e₁, he₁, _, _, -, hw₁, -⟩ := htwo
  have h1w : 1 ≤ w := by
    have hcoeff : Q.coeff e₁ ≠ 0 := MvPolynomial.mem_support_iff.1 he₁
    simp [Q, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow] at hcoeff
    split_ifs at hcoeff with h1 h2 h2
    · subst h1; simp at hw₁; linarith
    · subst h1; simp at hw₁; linarith
    · subst h2; simp at hw₁; linarith
    · simp at hcoeff
  linarith

/-- Negative boundary test for `leading_term_from_newton_face`: for the single monomial `Q(x, Y) = x`
(which violates `hroot` on `(0, ∞)`), there cannot be two distinct support exponents. -/
example : ¬ ∃ e₁ ∈ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ).support,
    ∃ e₂ ∈ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ).support, e₁ ≠ e₂ := by
  rintro ⟨e₁, he₁, e₂, he₂, hne⟩
  rw [MvPolynomial.support_X] at he₁ he₂
  simp only [Finset.mem_singleton] at he₁ he₂
  exact hne (he₁.trans he₂.symm)

end WantedExt.Combinatorics.NewtonFaceLeadingTermWanted.Test
