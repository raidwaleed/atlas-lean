/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.PlaneTaylorCoefficients
public import MathlibExt.AlgebraicGeometry.SeshadriConstant
import MathlibExt.AlgebraicGeometry.SeshadriConstantEckl2008
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic.FinCases

/-!
# Multiplicity and products of plane curves

For each nonzero polynomial choose a monomial of lowest total degree after
translation, breaking ties by the first exponent. In the product, the sum of the
chosen exponents has just one nonzero contribution. This proves additivity of
multiplicity and permits reduction of a strict degree inequality to one factor.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.SeshadriConstant

variable {f g : PlanePolynomial}

private theorem min_term (hf : f ≠ 0) (p : AffinePoint) :
    ∃ e ∈ (shifted f p).support, monomialDegree e = multiplicity f p := by
  have h := MvPolynomial.support_nonempty.mpr
    (show shifted f p ≠ 0 from shifted_eq_zero_iff.not.mpr hf)
  rw [multiplicity, dite_eq_left h]
  exact Finset.mem_image.mp (Finset.min'_mem _ _)

/-- For a nonzero complex plane polynomial, vanishing of the Taylor coefficients
of degree below `m` is equivalent to multiplicity at least `m`. The reverse
direction uses `multiplicity_le_of_mem_support`. -/
theorem vanishesTo_iff (hf : f ≠ 0) (p : AffinePoint) (m : ℕ) :
    VanishesTo p m f ↔ m ≤ multiplicity f p := by
  constructor
  · intro h
    obtain ⟨e, he, he'⟩ := min_term hf p
    by_contra! hm
    rw [← he', monomialDegree, Fin.sum_univ_two] at hm
    have hz : (shifted f p).coeff (planeExp (e 0) (e 1)) = 0 := h _ _ hm
    rw [planeExp_eta] at hz
    exact MvPolynomial.mem_support_iff.mp he hz
  · intro h i j hij
    change (shifted f p).coeff (planeExp i j) = 0
    by_contra hn
    have hd := h.trans (multiplicity_le_of_mem_support (MvPolynomial.mem_support_iff.mpr hn))
    exact hij.not_ge (by simpa [monomialDegree, Fin.sum_univ_two, planeExp] using hd)

private theorem first_term (hf : f ≠ 0) (p : AffinePoint) :
    ∃ e ∈ (shifted f p).support, monomialDegree e = multiplicity f p ∧
      ∀ u ∈ (shifted f p).support, monomialDegree u = multiplicity f p → e 0 ≤ u 0 := by
  let s := (shifted f p).support.filter fun u => monomialDegree u = multiplicity f p
  obtain ⟨a, ha, ha'⟩ := min_term hf p
  obtain ⟨e, he, he'⟩ := s.exists_min_image (fun u => u 0)
    ⟨a, Finset.mem_filter.mpr ⟨ha, ha'⟩⟩
  obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp he
  exact ⟨e, h₁, h₂, fun u hu hd => he' _ (Finset.mem_filter.mpr ⟨hu, hd⟩)⟩

private theorem degree_add (a b : Fin 2 →₀ ℕ) :
    monomialDegree (a + b) = monomialDegree a + monomialDegree b := by
  simp [monomialDegree, Finset.sum_add_distrib]

/-- Multiplicity at any point is additive on products of nonzero plane polynomials. -/
theorem multiplicity_mul (hf : f ≠ 0) (hg : g ≠ 0) (p : AffinePoint) :
    multiplicity (f * g) p = multiplicity f p + multiplicity g p := by
  have hm : shifted (f * g) p = shifted f p * shifted g p := map_mul (planeShift p) _ _
  apply le_antisymm
  · obtain ⟨a, ha, ha', hamin⟩ := first_term hf p
    obtain ⟨b, hb, hb', hbmin⟩ := first_term hg p
    rw [← ha', ← hb', ← degree_add]
    apply multiplicity_le_of_mem_support
    rw [hm, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul,
      Finset.sum_eq_single_of_mem (a, b) (Finset.mem_antidiagonal.mpr rfl)]
    · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp ha) (MvPolynomial.mem_support_iff.mp hb)
    rintro ⟨u, v⟩ huv hne
    change (shifted f p).coeff u * (shifted g p).coeff v = 0
    by_contra h
    have hu := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h)
    have hv := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h)
    have he : u + v = a + b := Finset.mem_antidiagonal.mp huv
    have he' := congrArg monomialDegree he
    rw [degree_add, degree_add] at he'
    have h₁ := multiplicity_le_of_mem_support hu
    have h₂ := multiplicity_le_of_mem_support hv
    have hu' := hamin u hu (by omega)
    have hv' := hbmin v hv (by omega)
    have hx := DFunLike.congr_fun he 0
    have hy := DFunLike.congr_fun he 1
    simp only [Finsupp.add_apply, monomialDegree, Fin.sum_univ_two] at hx hy h₁ h₂ ha' hb' he'
    apply hne
    apply Prod.ext <;> dsimp only <;> ext t <;> fin_cases t <;> simp <;> omega
  · obtain ⟨e, he, he'⟩ := min_term (mul_ne_zero hf hg) p
    rw [hm] at he
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ he)
    rw [← he', degree_add]
    exact Nat.add_le_add (multiplicity_le_of_mem_support ha) (multiplicity_le_of_mem_support hb)

/-- By `SeshadriConstantWanted.multBound`, a nonzero constant polynomial has
multiplicity zero at every point. -/
private theorem order_constant (hf : f ≠ 0) (hd : f.totalDegree = 0) (p : AffinePoint) :
    multiplicity f p = 0 :=
  Nat.eq_zero_of_le_zero ((SeshadriConstantWanted.multBound f p hf).trans_eq hd)

/-- If nonzero plane polynomials satisfy `f ∣ g` and the total degree of `g` is at most
that of `f`, they have the same multiplicity at each point. -/
theorem multiplicity_of_dvd (hf : f ≠ 0) (hg : g ≠ 0) (h : f ∣ g)
    (hd : g.totalDegree ≤ f.totalDegree) (p : AffinePoint) :
    multiplicity g p = multiplicity f p := by
  obtain ⟨q, rfl⟩ := h
  have hq := right_ne_zero_of_mul hg
  rw [MvPolynomial.totalDegree_mul_of_isDomain hf hq] at hd
  rw [multiplicity_mul hf hq, order_constant hq (by omega), Nat.add_zero]

/-- For natural `a` and `b`, suppose a nonzero plane polynomial satisfies
`a * degree < b * sum of multiplicities` at ten points. Some irreducible polynomial
of positive degree satisfies the same strict inequality there. -/
theorem exists_irreducible_violation (x : Fin 10 → AffinePoint) (a b : ℕ) (hf : f ≠ 0)
    (h : a * f.totalDegree < b * ∑ i, multiplicity f (x i)) :
    ∃ g : PlanePolynomial, Irreducible g ∧ 0 < g.totalDegree ∧
      a * g.totalDegree < b * ∑ i, multiplicity g (x i) := by
  have pos {q : PlanePolynomial} (hq : q ≠ 0) (hu : ¬IsUnit q) : 0 < q.totalDegree := by
    by_contra! hn
    have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
    apply hu
    rw [he]
    exact (isUnit_iff_ne_zero.mpr (fun h => hq (he.trans (by rw [h, map_zero])))).map _
  induction hn : f.totalDegree using Nat.strong_induction_on generalizing f with
  | ind d ih =>
    by_cases hir : Irreducible f
    · exact ⟨f, hir, pos hf hir.not_isUnit, h⟩
    have hnu : ¬IsUnit f := by
      intro hu
      have hd := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
      simp [order_constant hf hd] at h
    obtain ⟨u, v, rfl, hu, hv⟩ : ∃ u v, f = u * v ∧ ¬IsUnit u ∧ ¬IsUnit v := by
      by_contra! hc
      exact hir ⟨hnu, fun {u v} h => or_iff_not_imp_left.mpr (hc _ _ h)⟩
    have h₁ := left_ne_zero_of_mul hf
    have h₂ := right_ne_zero_of_mul hf
    have du := pos h₁ hu
    have dv := pos h₂ hv
    rw [MvPolynomial.totalDegree_mul_of_isDomain h₁ h₂] at hn h
    simp only [multiplicity_mul h₁ h₂, Finset.sum_add_distrib, Nat.mul_add] at h
    by_cases h' : a * u.totalDegree < b * ∑ i, multiplicity u (x i)
    · exact ih _ (by omega) h₁ h' rfl
    · exact ih _ (by omega) h₂ (by omega) rfl

end MathlibExt.AlgebraicGeometry.SeshadriConstant
