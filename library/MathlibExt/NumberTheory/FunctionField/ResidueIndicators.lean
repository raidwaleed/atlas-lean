/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.ResidueTranslates
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Independence of indicator polynomials by specialization

A relation at one matrix propagates to its translates under residue multiplication.
At the identity these translates give the identity matrix of indicator values.
-/

open Matrix Finset

namespace MetaMathlibExt.PolynomialCharacter

variable {ι S B : Type*} [Fintype ι] [CommRing S] [CommRing B]

/-- The polynomial in the entries of `Y` obtained by multiplying `1 - (Y i j - A i j)^(q-1)`
over all entries. Over a field of order `q` it is the indicator of the matrix `A`. -/
@[expose] public def matrixIndicator (q : ℕ) (A Y : Matrix ι ι S) : S :=
  ∏ i, ∏ j, (1 - (Y i j - A i j) ^ (q - 1))

variable [DecidableEq ι]

/-- Applying a ring homomorphism to the value of a matrix indicator polynomial
is the same as mapping both matrices entrywise before evaluation. -/
public lemma map_matrixIndicator (π : S →+* B) (q : ℕ) (A Y : Matrix ι ι S) :
    π (matrixIndicator q A Y) = matrixIndicator q (π.mapMatrix A) (π.mapMatrix Y) := by
  simp [matrixIndicator]

variable {F : Type*} [Field F] [Fintype F]

omit [DecidableEq ι] in
private lemma indicator_eq {A Y : Matrix ι ι F} [Decidable (Y = A)] :
    matrixIndicator (Fintype.card F) A Y = if Y = A then 1 else 0 := by
  split
  · next h => simp [matrixIndicator, h, Nat.sub_ne_zero_of_lt Fintype.one_lt_card]
  · next h =>
    obtain ⟨i, j, hij⟩ : ∃ i j, Y i j ≠ A i j := by
      by_contra! he
      exact h (Matrix.ext he)
    exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j)
      (sub_eq_zero.mpr (FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr hij)).symm))

variable {m : Polynomial F} [Fintype (AdjoinRoot m)ˣ]

private def relation (ρ : AdjoinRoot m →+* Matrix ι ι S) (Z : Matrix ι ι S)
    (c : (AdjoinRoot m)ˣ → S) (u : AdjoinRoot m) : S :=
  ∑ g : (AdjoinRoot m)ˣ, matrixIndicator (Fintype.card F) (ρ g) (ρ u * Z) * c g

private lemma map_relation (ρ : AdjoinRoot m →+* Matrix ι ι S) (Z : Matrix ι ι S)
    (c : (AdjoinRoot m)ˣ → S) (x a b : AdjoinRoot m) (π τ : S →+* B)
    (hρ : ∀ y, τ.mapMatrix (ρ y) = π.mapMatrix (ρ y)) (hc : ∀ g, τ (c g) = π (c g))
    (hz : π.mapMatrix (ρ a) * τ.mapMatrix Z = π.mapMatrix (ρ b * Z)) :
    τ (relation ρ Z c (x * a)) = π (relation ρ Z c (x * b)) := by
  simp only [relation, map_sum, map_mul, map_matrixIndicator, hρ, hc, mul_assoc]
  rw [map_mul] at hz
  simp only [hz]

/-- Suppose `ρ` represents a quotient by a monic polynomial over a finite field by matrices
over a commutative domain. At one evaluation into a nontrivial ring, the representation
descends from a faithful one over the field and `Z` becomes the identity. Suppose also
that, for each nonzero `W`, at every sufficiently large monic irreducible `P` there are
two maps to a common quotient agreeing on the representation and the coefficients `c`.
The first preserves nonvanishing of `W` and the maps are related on `Z` by the displayed
twist with a fixed unit `v`. Then a zero linear combination at `Z` of the indicators
of the represented units has all coefficients zero. -/
public theorem indicator_independence [IsDomain S] [Nontrivial B] (hm : m.Monic)
    (ρ : AdjoinRoot m →+* Matrix ι ι S) (Z : Matrix ι ι S) (c : (AdjoinRoot m)ˣ → S)
    (v : (AdjoinRoot m)ˣ) (ρ₀ : AdjoinRoot m →+* Matrix ι ι F) (hρ₀ : Function.Injective ρ₀)
    (ε : S →+* B) (κ : F →+* B) (hε : ε.mapMatrix Z = 1)
    (hρε : ∀ x, ε.mapMatrix (ρ x) = κ.mapMatrix (ρ₀ x))
    (hspec : ∀ W : S, W ≠ 0 → ∃ N : ℕ, ∀ P : Polynomial F, P.Monic → Irreducible P →
      N < P.natDegree → ∃ (I : Ideal S) (π τ : S →+* S ⧸ I), π W ≠ 0 ∧
        (∀ y, τ.mapMatrix (ρ y) = π.mapMatrix (ρ y)) ∧ (∀ g, τ (c g) = π (c g)) ∧
        π.mapMatrix (ρ (AdjoinRoot.mk m P)) * τ.mapMatrix Z =
          π.mapMatrix (ρ ((v : AdjoinRoot m) ^ P.natDegree) * Z))
    (hz : ∑ g : (AdjoinRoot m)ˣ, matrixIndicator (Fintype.card F) (ρ g) Z * c g = 0) : c = 0 := by
  classical
  let := hm.finite_adjoinRoot
  let := Module.finite_of_finite F (M := AdjoinRoot m)
  let := Fintype.ofFinite (AdjoinRoot m)
  let W := relation ρ Z c
  have hprop (u : AdjoinRoot m) : ∃ N : ℕ, ∀ P : Polynomial F, P.Monic → Irreducible P →
      N < P.natDegree → ∀ x : AdjoinRoot m, u = x * (v : AdjoinRoot m) ^ P.natDegree →
      W (x * AdjoinRoot.mk m P) = 0 → W u = 0 := by
    by_cases hu : W u = 0
    · exact ⟨0, fun _ _ _ _ _ _ _ => hu⟩
    obtain ⟨N, hN⟩ := hspec _ hu
    refine ⟨N, fun P hp hi hn x he hx => ?_⟩
    obtain ⟨I, π, τ, hne, hρ, hc, hZ⟩ := hN P hp hi hn
    apply (hne _).elim
    rw [he, show W = _ from rfl, ← map_relation ρ Z c x _ _ π τ hρ hc hZ]
    exact (congrArg τ hx).trans (map_zero _)
  choose N hN using hprop
  have hW (u : (AdjoinRoot m)ˣ) : W u = 0 := by
    apply all_units_of_prime_translates hm v (fun y => W y = 0) _ (univ.sup N) _ u
    · simpa [W, relation] using hz
    · intro P hp hi hn x
      exact hN _ P hp hi ((le_sup (f := N) (mem_univ _)).trans_lt hn) x rfl
  let M : Matrix (AdjoinRoot m)ˣ (AdjoinRoot m)ˣ S :=
    Matrix.of fun u g => matrixIndicator (Fintype.card F) (ρ g) (ρ u * Z)
  have hM : ε.mapMatrix M = 1 := by
    ext u g
    change ε (matrixIndicator _ _ _) = _
    rw [map_matrixIndicator, map_mul, hε, mul_one, hρε, hρε, ← map_matrixIndicator,
      indicator_eq, Matrix.one_apply]
    simp [hρ₀.eq_iff, Units.val_inj]
  have hdet : M.det ≠ 0 := by
    intro he
    have hh := ε.map_det M
    rw [hM, Matrix.det_one, he, map_zero] at hh
    exact zero_ne_one hh
  by_contra hc
  apply hdet
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc, funext hW⟩

end MetaMathlibExt.PolynomialCharacter
