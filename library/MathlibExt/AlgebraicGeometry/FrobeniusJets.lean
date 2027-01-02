/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.PlaneTaylorCoefficients
public import MathlibExt.LinearAlgebra.FourBitField
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Parity splitting of plane polynomials

Over the field of sixteen elements, write a polynomial as a sum of four squares
multiplied by `1`, `Y`, `X`, and `XY`. At each point the four translated components of
a given pair of exponents are related to the corresponding four parity classes by a
triangular matrix. This gives a recursive condition on the orders of vanishing.
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.PackedElimination.Jets

/-- Bivariate polynomials over the field used for packed elimination. -/
abbrev Poly := MvPolynomial (Fin 2) Scalar

/-- The semilinear map sending `f` to `X^a Y^b f²`. -/
noncomputable def lift (a b : ℕ) : Poly →ₛₗ[frobenius Scalar 2] Poly where
  toFun f := MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * f ^ 2
  map_add' f g := by rw [add_pow_char, mul_add]
  map_smul' r f := by rw [smul_pow, mul_smul_comm]; rfl

private theorem lift_monomial (a b : ℕ) (e : Fin 2 →₀ ℕ) (x : Scalar) :
    lift a b (MvPolynomial.monomial e x) =
      MvPolynomial.monomial (planeExp a b + 2 • e) (x ^ 2) := by
  change MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * (MvPolynomial.monomial e x) ^ 2 = _
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
  rfl

private theorem parity_exp {a b e f : ℕ} (ha : a < 2) (hb : b < 2) (he : e < 2) (hf : f < 2)
    (i j : ℕ) (u : Fin 2 →₀ ℕ) :
    planeExp a b + 2 • u = planeExp (2 * i + e) (2 * j + f) ↔
      a = e ∧ b = f ∧ u = planeExp i j := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp [planeExp, two_nsmul] at h0 h1
    exact ⟨by omega, by omega, by
      rw [show i = u 0 by omega, show j = u 1 by omega, planeExp_eta]⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext t
    fin_cases t <;> simp [planeExp] <;> omega

private theorem coeff_lift {a b e f : ℕ} (ha : a < 2) (hb : b < 2) (he : e < 2) (hf : f < 2)
    (i j : ℕ) (g : Poly) :
    (lift a b g).coeff (planeExp (2 * i + e) (2 * j + f)) =
      if a = e ∧ b = f then (g.coeff (planeExp i j)) ^ 2 else 0 := by
  induction g using MvPolynomial.induction_on' with
  | monomial u x =>
    rw [lift_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    simp only [eq_comm (a := planeExp (2 * i + e) (2 * j + f)), parity_exp ha hb he hf]
    by_cases h : u = planeExp i j <;> simp [h, eq_comm (b := u)]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_pow_char]
    split <;> simp

private theorem decompose (g : Poly) :
    ∃ u v w z : Poly, g = lift 0 0 u + lift 0 1 v + lift 1 0 w + lift 1 1 z := by
  induction g using MvPolynomial.induction_on' with
  | monomial u x =>
    let g : Poly := MvPolynomial.monomial (planeExp (u 0 / 2) (u 1 / 2)) (x ^ 8)
    have h : MvPolynomial.monomial u x = lift (u 0 % 2) (u 1 % 2) g := by
      unfold g
      rw [lift_monomial, Scalar.sqrt_sq]
      apply congrArg (fun t => MvPolynomial.monomial t x)
      ext t
      fin_cases t <;> simp [planeExp] <;> omega
    rw [h]
    rcases Nat.mod_two_eq_zero_or_one (u 0) with h0 | h0 <;>
      rcases Nat.mod_two_eq_zero_or_one (u 1) with h1 | h1 <;> rw [h0, h1]
    · exact ⟨g, 0, 0, 0, by simp⟩
    · exact ⟨0, g, 0, 0, by simp⟩
    · exact ⟨0, 0, g, 0, by simp⟩
    · exact ⟨0, 0, 0, g, by simp⟩
  | add x y hx hy =>
    obtain ⟨u, v, w, z, rfl⟩ := hx
    obtain ⟨u', v', w', z', rfl⟩ := hy
    refine ⟨u + u', v + v', w + w', z + z', ?_⟩
    simp only [map_add]
    abel

private theorem lift_apply (a b : ℕ) (g : Poly) :
    lift a b g = MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * g ^ 2 := rfl

private theorem translated {a b : ℕ} (ha : a < 2) (hb : b < 2) (p : Fin 2 → Scalar) (g : Poly) :
    planeShift p (lift a b g) =
      MvPolynomial.C (p 1 ^ b * p 0 ^ a) * lift 0 0 (planeShift p g) +
      MvPolynomial.C ((b : Scalar) * p 0 ^ a) * lift 0 1 (planeShift p g) +
      MvPolynomial.C ((a : Scalar) * p 1 ^ b) * lift 1 0 (planeShift p g) +
      MvPolynomial.C ((a : Scalar) * b) * lift 1 1 (planeShift p g) := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
    simp [planeShift, lift_apply] <;> ring

/-- At a point `p`, lifting with exponents `a, b < 2` sends a Taylor coefficient to its
square times the unused coordinate factors. A parity `e, f < 2` larger than the
corresponding exponent gives zero. -/
theorem jet_lift {a b e f : ℕ} (ha : a < 2) (hb : b < 2) (he : e < 2) (hf : f < 2)
    (p : Fin 2 → Scalar) (i j : ℕ) (g : Poly) :
    planeJet p (2 * i + e) (2 * j + f) (lift a b g) =
      if a < e ∨ b < f then 0 else
        let v := planeJet p i j g ^ 2
        let u := if e < a then p 0 * v else v
        if f < b then p 1 * u else u := by
  change (planeShift p (lift a b g)).coeff _ = _
  rw [translated ha hb]
  have h0 : 0 < 2 := by decide
  have h1 : 1 < 2 := by decide
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
    coeff_lift h0 h0 he hf, coeff_lift h0 h1 he hf, coeff_lift h1 h0 he hf, coeff_lift h1 h1 he hf]
  have hj : planeJet p i j g = (planeShift p g).coeff (planeExp i j) := rfl
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;>
    rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl <;>
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
    simp [hj, mul_assoc]

private theorem degree_parts {d : ℕ} {u v w z : Poly}
    (h : DegreeBelow d (lift 0 0 u + lift 0 1 v + lift 1 0 w + lift 1 1 z)) :
    DegreeBelow ((d + 1) / 2) u ∧ DegreeBelow (d / 2) v ∧ DegreeBelow (d / 2) w ∧
      DegreeBelow ((d - 1) / 2) z := by
  have hc (i j e f : ℕ) (he : e < 2) (hf : f < 2) (hd : d ≤ 2 * i + e + (2 * j + f)) :=
    h _ _ hd
  have h0 : 0 < 2 := by decide
  have h1 : 1 < 2 := by decide
  simp +contextual (disch := assumption) only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_lift h0 h0,
    coeff_lift h0 h1, coeff_lift h1 h0, coeff_lift h1 h1] at hc
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i j hij
  · simpa using hc i j 0 0 h0 h0 (by omega)
  · simpa using hc i j 0 1 h0 h1 (by omega)
  · simpa using hc i j 1 0 h1 h0 (by omega)
  · simpa using hc i j 1 1 h1 h1 (by omega)

private theorem order_parts {m k : ℕ} {u v w z : Poly} {p : Fin 2 → Scalar}
    (hk : k = 0 ∨ 2 * k < m)
    (h : VanishesTo p m (lift 0 0 u + lift 0 1 v + lift 1 0 w + lift 1 1 z)) :
    VanishesTo p k u ∧ VanishesTo p k v ∧ VanishesTo p k w ∧ VanishesTo p k z := by
  suffices he : ∀ i j : ℕ, i + j < k → planeJet p i j u = 0 ∧ planeJet p i j v = 0 ∧
      planeJet p i j w = 0 ∧ planeJet p i j z = 0 from
    ⟨fun i j h => (he i j h).1, fun i j h => (he i j h).2.1,
     fun i j h => (he i j h).2.2.1, fun i j h => (he i j h).2.2.2⟩
  intro i j hij
  have ht (e f : ℕ) (he : e < 2) (hf : f < 2) :=
    h (2 * i + e) (2 * j + f) (by omega)
  have h0 : 0 < 2 := by decide
  have h1 : 1 < 2 := by decide
  simp +contextual (disch := assumption) only [map_add, jet_lift h0 h0, jet_lift h0 h1,
    jet_lift h1 h0, jet_lift h1 h1] at ht
  have hz : planeJet p i j z = 0 := by simpa using ht 1 1 h1 h1
  have hw : planeJet p i j w = 0 := by simpa [hz] using ht 1 0 h1 h0
  have hv : planeJet p i j v = 0 := by simpa [hz] using ht 0 1 h0 h1
  exact ⟨by simpa [hz, hw, hv] using ht 0 0 h0 h0, hv, hw, hz⟩

/-- A polynomial of degree strictly below `d`, vanishing to order at least `m` at all
ten points, splits into four parity components with the indicated strict degree bounds.
Each square root vanishes to order at least `k` when `k = 0` or `2 * k < m`. -/
theorem split_jets {d m k : ℕ} {p : Fin 10 → Fin 2 → Scalar} {g : Poly}
    (hg : DegreeBelow d g) (hp : ∀ i, VanishesTo (p i) m g) (hk : k = 0 ∨ 2 * k < m) :
    ∃ u v w z : Poly, g = lift 0 0 u + lift 0 1 v + lift 1 0 w + lift 1 1 z ∧
      DegreeBelow ((d + 1) / 2) u ∧ DegreeBelow (d / 2) v ∧ DegreeBelow (d / 2) w ∧
      DegreeBelow ((d - 1) / 2) z ∧
      (∀ i, VanishesTo (p i) k u) ∧ (∀ i, VanishesTo (p i) k v) ∧
      (∀ i, VanishesTo (p i) k w) ∧ (∀ i, VanishesTo (p i) k z) := by
  obtain ⟨u, v, w, z, rfl⟩ := decompose g
  obtain ⟨hu, hv, hw, hz⟩ := degree_parts hg
  have h i := order_parts hk (hp i)
  exact ⟨u, v, w, z, rfl, hu, hv, hw, hz, fun i => (h i).1, fun i => (h i).2.1,
    fun i => (h i).2.2.1, fun i => (h i).2.2.2⟩

end MathlibExt.LinearAlgebra.PackedElimination.Jets
