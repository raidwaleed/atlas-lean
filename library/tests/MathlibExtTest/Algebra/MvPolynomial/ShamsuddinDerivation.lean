/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.MvPolynomial.ShamsuddinDerivation
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Tests for Shamsuddin derivations

The derivation of `K[X, Y]` with `d X = 1` and `d Y = X * Y + 1` is simple, so the hypothesis of the
theorems can be met. With a constant coefficient the derivation is never simple.
-/

open MvPolynomial
open scoped Polynomial

/-- The values on the variables. -/
example (K σ : Type*) [CommSemiring K] (a b : σ → K[X]) (i : σ) :
    shamsuddinDerivation a b (X none) = 1 ∧ shamsuddinDerivation a b (X (some i)) =
      Polynomial.aeval (X none) (a i) * X (some i) + Polynomial.aeval (X none) (b i) := by
  simp [shamsuddinDerivation]

/-- A Shamsuddin derivation with a constant coefficient `a i` is not simple. -/
example (K : Type*) [Field K] [CharZero K] (k : K) (b : K[X]) :
    ¬ (shamsuddinDerivation (fun _ : Unit => Polynomial.C k) fun _ => b).IsSimple := fun h => by
  simpa using (derivative_ne_and_natDegree_pos_of_isSimple_shamsuddinDerivation h ()).2

section simple
variable {K : Type*} [Field K]

/-- The derivation with `d X = 1` and `d Y = X * Y + 1`. -/
private noncomputable abbrev der (K : Type*) [Field K] :
    Derivation K (MvPolynomial (Option Unit) K) (MvPolynomial (Option Unit) K) :=
  shamsuddinDerivation (fun _ => Polynomial.X) fun _ => 1

/-- Polynomials in `X` and `Y` as polynomials in `Y` over `K[X]`. -/
private noncomputable def toPoly (K : Type*) [Field K] :
    MvPolynomial (Option Unit) K ≃ₐ[K] K[X][X] :=
  (optionEquivRight K Unit).trans ((uniqueAlgEquiv K[X] Unit).restrictScalars K)

private theorem toPoly_none : toPoly K (X none) = Polynomial.C Polynomial.X := by
  simp [toPoly]

private theorem toPoly_some : toPoly K (X (some ())) = Polynomial.X := by
  simp [toPoly]

private theorem toPoly_aeval (f : K[X]) :
    toPoly K (Polynomial.aeval (X none) f) = Polynomial.C f := by
  rw [← Polynomial.aeval_algHom_apply, toPoly_none]
  have h := Polynomial.aeval_algHom_apply (Polynomial.CAlgHom : K[X] →ₐ[K] K[X][X]) Polynomial.X f
  simpa using h

/-- The coefficients of `d F` as a polynomial in `Y`. -/
private theorem coeff_der (F : K[X][X]) (n : ℕ) :
    (toPoly K (der K ((toPoly K).symm F))).coeff n =
      Polynomial.derivative (F.coeff n) + (n : K[X]) * Polynomial.X * F.coeff n +
        ((n : K[X]) + 1) * F.coeff (n + 1) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]; ring
  | monomial m g =>
    have h1 : (toPoly K).symm (Polynomial.monomial m g) =
        Polynomial.aeval (X none) g * X (some ()) ^ m := by
      rw [AlgEquiv.symm_apply_eq, map_mul, map_pow, toPoly_aeval, toPoly_some,
        Polynomial.C_mul_X_pow_eq_monomial]
    have h2 : der K (Polynomial.aeval (X none) g * X (some ()) ^ m) =
        Polynomial.aeval (X none) (Polynomial.derivative g) * X (some ()) ^ m +
          Polynomial.aeval (X none) g * ((m : MvPolynomial (Option Unit) K) *
            X (some ()) ^ (m - 1) * (X none * X (some ()) + 1)) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
      simp [shamsuddinDerivation]
      ring
    have h3 : toPoly K (der K (Polynomial.aeval (X none) g * X (some ()) ^ m)) =
        Polynomial.monomial m (Polynomial.derivative g + (m : K[X]) * Polynomial.X * g) +
          Polynomial.monomial (m - 1) ((m : K[X]) * g) := by
      rw [h2]
      simp only [map_add, map_mul, map_pow, map_one, map_natCast, toPoly_aeval, toPoly_none,
        toPoly_some, ← Polynomial.C_mul_X_pow_eq_monomial]
      rcases m with _ | k
      · simp
      · rw [Nat.add_sub_cancel]; ring
    rw [h1, h3]
    simp only [Polynomial.coeff_add, Polynomial.coeff_monomial]
    rcases m with _ | k
    · rcases n with _ | j <;> simp
    · rw [Nat.add_sub_cancel]
      by_cases h : k = n
      · subst h; simp
      · by_cases h' : k + 1 = n
        · subst h'; simp
        · simp [h, h']

/-- The equation that excludes a positive degree in `Y`. -/
private theorem derivative_add_C_ne (f : K[X]) {e : K} (he : e ≠ 0) :
    Polynomial.derivative f + Polynomial.C e ≠ Polynomial.X * f := by
  intro h
  have hf : f ≠ 0 := by
    rintro rfl
    simp [he] at h
  have h1 := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_add_C, Polynomial.natDegree_X_mul hf] at h1
  have h2 := Polynomial.natDegree_derivative_le f
  omega

/-- The derivation with `d X = 1` and `d Y = X * Y + 1` is simple. -/
private theorem isSimple_der [CharZero K] : (der K).IsSimple := by
  intro I hI
  refine or_iff_not_imp_left.2 fun h0 => ?_
  -- by induction on the degree in `Y` and the degree of the leading coefficient
  have key : ∀ (n m : ℕ) (F : K[X][X]), (toPoly K).symm F ∈ I → F ≠ 0 → F.natDegree = n →
      F.leadingCoeff.natDegree = m → (1 : MvPolynomial (Option Unit) K) ∈ I := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro F hF hF0 hn hm
        set G : K[X][X] := toPoly K (der K ((toPoly K).symm F)) -
          Polynomial.C ((n : K[X]) * Polynomial.X) * F with hG
        have hGI : (toPoly K).symm G ∈ I := by
          rw [hG, map_sub, AlgEquiv.symm_apply_apply, map_mul]
          exact I.sub_mem (hI _ hF) (I.mul_mem_left _ hF)
        have hcoef (j : ℕ) : G.coeff j = Polynomial.derivative (F.coeff j) +
            (j : K[X]) * Polynomial.X * F.coeff j + ((j : K[X]) + 1) * F.coeff (j + 1) -
              (n : K[X]) * Polynomial.X * F.coeff j := by
          rw [hG, Polynomial.coeff_sub, coeff_der, Polynomial.coeff_C_mul]
        have hGn : G.coeff n = Polynomial.derivative F.leadingCoeff := by
          rw [hcoef, Polynomial.coeff_eq_zero_of_natDegree_lt (n := n + 1) (by omega),
            Polynomial.leadingCoeff, hn]
          ring
        have hGdeg : G.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
          rw [hcoef, Polynomial.coeff_eq_zero_of_natDegree_lt (n := j) (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (n := j + 1) (by omega)]
          simp
        by_cases hG0 : G = 0
        · -- the leading coefficient is a constant `c`
          have hd : Polynomial.derivative F.leadingCoeff = 0 := by
            rw [← hGn, hG0, Polynomial.coeff_zero]
          have hc := Polynomial.eq_C_of_derivative_eq_zero hd
          set c := F.leadingCoeff.coeff 0
          have hc0 : c ≠ 0 := fun h =>
            hF0 (Polynomial.leadingCoeff_eq_zero.1 (by rw [hc, h, map_zero]))
          rcases n with _ | n
          · have h1 : (toPoly K).symm F = C c := by
              rw [AlgEquiv.symm_apply_eq, Polynomial.eq_C_of_natDegree_eq_zero hn, ← algebraMap_eq,
                AlgEquiv.commutes]
              have h2 : F.coeff 0 = Polynomial.C c := by rw [← hc, Polynomial.leadingCoeff, hn]
              rw [h2]
              rfl
            have h3 := I.mul_mem_left (C c⁻¹) hF
            rwa [h1, ← map_mul, inv_mul_cancel₀ hc0, map_one] at h3
          · have h1 := hcoef n
            have h2 : F.coeff (n + 1) = Polynomial.C c := by
              rw [← hc, Polynomial.leadingCoeff, hn]
            rw [hG0, Polynomial.coeff_zero, h2] at h1
            refine absurd ?_ (derivative_add_C_ne (F.coeff n)
              (mul_ne_zero (Nat.cast_add_one_ne_zero n) hc0))
            rw [map_mul, map_add, map_one, map_natCast]
            push_cast at h1
            linear_combination -h1
        · rcases hGdeg.lt_or_eq with h | h
          · exact ihn _ h _ G hGI hG0 rfl rfl
          · have h1 : G.leadingCoeff = Polynomial.derivative F.leadingCoeff := by
              rw [Polynomial.leadingCoeff, h, hGn]
            have h2 : Polynomial.derivative F.leadingCoeff ≠ 0 := by
              rw [← h1]; exact Polynomial.leadingCoeff_ne_zero.2 hG0
            refine ihm _ ?_ G hGI hG0 h rfl
            rw [h1, ← hm]
            exact Polynomial.natDegree_derivative_lt fun h3 => h2 (by
              rw [Polynomial.eq_C_of_natDegree_eq_zero h3, Polynomial.derivative_C])
  obtain ⟨F, hF, hF0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  exact (Ideal.eq_top_iff_one I).2 (key _ _ (toPoly K F) (by simpa using hF) (by simpa using hF0)
    rfl rfl)

/-- The identity is the only automorphism commuting with this derivation. -/
example [CharZero K] {ρ : MvPolynomial (Option Unit) K ≃ₐ[K] MvPolynomial (Option Unit) K}
    (hρ : ∀ f, ρ (der K f) = der K (ρ f)) : ρ = AlgEquiv.refl :=
  eq_refl_of_isSimple_shamsuddinDerivation isSimple_der hρ

end simple
