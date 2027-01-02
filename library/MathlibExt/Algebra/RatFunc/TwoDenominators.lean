/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Partial fractions with two prescribed denominators

Multiplying a denominator and its numerator by the same unit preserves the fraction and
the degree bound. This transfers both existence and uniqueness from the monic case.
-/

open Polynomial

namespace MathlibExt

/-- **Partial fractions for two coprime factors.** Over a field, for any polynomial `N` and
nonzero coprime polynomials `D` and `E`, there is a unique triple `(P, U, V)` with
$N/(DE)=P+U/D+V/E$ in the rational function field. Each nonzero remainder has degree strictly
below its own denominator's degree. Neither denominator need be monic or irreducible. -/
public theorem partial_fractions_coprime_pair {K : Type*} [Field K] (N D E : K[X])
    (hD : D ≠ 0) (hE : E ≠ 0) (hcop : IsCoprime D E) :
    let e := algebraMap K[X] (RatFunc K)
    ∃! t : K[X] × K[X] × K[X], e N / e (D * E) = e t.1 + e t.2.1 / e D + e t.2.2 / e E ∧
      (t.2.1 = 0 ∨ t.2.1.degree < D.degree) ∧ (t.2.2 = 0 ∨ t.2.2.degree < E.degree) := by
  classical
  intro e
  have cancel (A B : K[X]) (u : K[X]ˣ) : e (A * u) / e (B * u) = e A / e B := by
    rw [map_mul, map_mul, (u.isUnit.map e).mul_div_mul_right]
  have hc : IsCoprime (normalize D) (normalize E) :=
    (hcop.of_isCoprime_of_dvd_left (normalize_dvd_iff.mpr dvd_rfl)).of_isCoprime_of_dvd_right
      (normalize_dvd_iff.mpr dvd_rfl)
  -- Scale the original numerator by the product of the two normalizing units.
  have hm : ∃! t : K[X] × K[X] × K[X],
      e N / e (D * E) = e t.1 + e t.2.1 / e (normalize D) + e t.2.2 / e (normalize E) ∧
      t.2.1.degree < (normalize D).degree ∧ t.2.2.degree < (normalize E).degree := by
    let u := normUnit D * normUnit E
    have hN : e (N * u) / (e (normalize D) * e (normalize E)) = e N / e (D * E) := by
      rw [← map_mul, normalize_apply D, normalize_apply E, mul_mul_mul_comm]
      exact cancel N (D * E) u
    obtain ⟨P, U, V, hU, hV, h⟩ := div_eq_quo_add_rem_div_add_rem_div (RatFunc K) (N * (u : K[X]))
      (monic_normalize hD) (monic_normalize hE) hc
    have hP := hN.symm.trans h
    refine ⟨(P, U, V), ⟨hP, hU, hV⟩, ?_⟩
    rintro ⟨Q, A, B⟩ ⟨heq, hA, hB⟩
    have hu := quo_add_rem_div_add_rem_div_unique (RatFunc K) (q₁ := Q) (q₂ := P)
      (monic_normalize hD) (monic_normalize hE) hc hA hU hB hV (heq.symm.trans hP)
    exact Prod.ext hu.1 (Prod.ext hu.2.1 hu.2.2)
  -- Scaling the two remainders independently is a bijection of triples.
  let scale := (Equiv.refl K[X]).prodCongr
    ((normUnit D).mulRight.prodCongr (normUnit E).mulRight)
  refine (scale.existsUnique_congr ?_).mpr hm
  rintro ⟨P, U, V⟩
  have bound (A B : K[X]) (hB : B ≠ 0) :
      (A = 0 ∨ A.degree < B.degree) ↔ (A * normUnit B).degree < (normalize B).degree := by
    rw [degree_normalize, degree_mul, degree_coe_units, add_zero]
    exact or_iff_right_of_imp fun hA ↦ by
      rw [hA, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hB)
  rw [show scale (P, U, V) = (P, U * ↑(normUnit D), V * ↑(normUnit E)) from rfl]
  dsimp only
  rw [← bound U D hD, ← bound V E hE, normalize_apply D, normalize_apply E, cancel, cancel]

end MathlibExt
