/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Linear measurements of plane polynomials

Index Taylor coefficients by two natural numbers. Bounds on the support at the origin
and vanishing of low coefficients at a point are both expressed by linear equations.
A strict degree bound of zero allows only the zero polynomial.
-/

@[expose] public section

namespace MathlibExt

/-- Exponents of a plane monomial with powers `i` and `j`, respectively. -/
noncomputable def planeExp (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

/-- The pair of coordinate values recovers every two-variable exponent by `Finsupp.ext`. -/
theorem planeExp_eta (u : Fin 2 →₀ ℕ) : planeExp (u 0) (u 1) = u := by
  ext t
  fin_cases t <;> simp [planeExp]

/-- The total degree of the indicated plane monomial is the sum of its exponents,
by `Finsupp.sum_fintype` and `Fin.sum_univ_two`. -/
theorem planeExp_degree (i j : ℕ) : (planeExp i j).sum (fun _ e => e) = i + j := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  simp [planeExp]

variable {R : Type*} [CommSemiring R]

/-- Translation of both variables by a point of the affine plane. -/
noncomputable def planeShift (p : Fin 2 → R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (p i)

/-- Linear functional taking the `(i, j)` coefficient after translation by `p`. -/
noncomputable def planeJet (p : Fin 2 → R) (i j : ℕ) :
    MvPolynomial (Fin 2) R →ₗ[R] R :=
  (MvPolynomial.lcoeff R (planeExp i j)).comp (planeShift p).toLinearMap

/-- All terms of total degree below `m` vanish after translation by `p`. -/
def VanishesTo (p : Fin 2 → R) (m : ℕ) (f : MvPolynomial (Fin 2) R) : Prop :=
  ∀ i j : ℕ, i + j < m → planeJet p i j f = 0

/-- Every monomial with nonzero coefficient has total degree strictly below `d`. -/
def DegreeBelow (d : ℕ) (f : MvPolynomial (Fin 2) R) : Prop :=
  ∀ i j : ℕ, d ≤ i + j → f.coeff (planeExp i j) = 0

/-- The jet at the origin is an ordinary coefficient. -/
theorem planeJet_origin (f : MvPolynomial (Fin 2) R) (i j : ℕ) :
    planeJet 0 i j f = f.coeff (planeExp i j) := by
  have h : planeShift (0 : Fin 2 → R) = AlgHom.id R (MvPolynomial (Fin 2) R) := by
    ext t
    simp [planeShift]
  change (planeShift 0 f).coeff _ = _
  rw [h]
  rfl

/-- A non-strict bound `d` on total degree is equivalent to the strict support bound
`d + 1`, by `MvPolynomial.le_totalDegree` and the definition of total degree. -/
theorem degreeBelow_succ {d : ℕ} {f : MvPolynomial (Fin 2) R} :
    DegreeBelow (d + 1) f ↔ f.totalDegree ≤ d := by
  constructor
  · intro h
    refine Finset.sup_le fun u hu => ?_
    by_contra! hd
    have he := h (u 0) (u 1) (by
      rw [← planeExp_degree (u 0) (u 1), planeExp_eta]
      exact hd)
    rw [planeExp_eta] at he
    exact MvPolynomial.mem_support_iff.mp hu he
  · intro h i j hij
    by_contra hn
    have hd := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)).trans h
    rw [planeExp_degree] at hd
    omega

/-- A strict support bound of zero forces the polynomial to be zero by
`MvPolynomial.ext` and `planeExp_eta`. -/
theorem DegreeBelow.zero {f : MvPolynomial (Fin 2) R} (h : DegreeBelow 0 f) : f = 0 := by
  ext u
  simpa [planeExp_eta] using h (u 0) (u 1) (Nat.zero_le _)

end MathlibExt
