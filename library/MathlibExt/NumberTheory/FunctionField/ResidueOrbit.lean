/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FiniteFieldLine.FrobeniusTrace

/-!
# Matrix products along a Frobenius orbit

Evaluate the orbit polynomial at the matrix of multiplication by a residue class.
The factorization over a finite field can be transported to any commutative algebra
in which the irreducible polynomial has a specified root.
-/

open Matrix Polynomial Finset

namespace MetaMathlibExt.PolynomialCharacter

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

/-- Product of the matrices `A - x^(q^i) I` for `0 ≤ i < n`, formed by evaluating
the product of the linear polynomials at `A`. -/
@[expose] public noncomputable def orbitMatrix (q : ℕ) (A : Matrix ι ι R) (x : R) (n : ℕ) :
    Matrix ι ι R :=
  aeval A (∏ i ∈ range n, (X - C (x ^ (q ^ i))))

/-- Mapping entries of an orbit product commutes with forming the product. -/
public lemma map_orbitMatrix (φ : R →+* S) (q : ℕ) (A : Matrix ι ι R) (x : R) (n : ℕ) :
    φ.mapMatrix (orbitMatrix q A x n) = orbitMatrix q (φ.mapMatrix A) (φ x) n := by
  have he : (algebraMap S (Matrix ι ι S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix ι ι R)) := by
    ext a i j
    simp [algebraMap_matrix_apply, apply_ite φ]
  rw [orbitMatrix, map_aeval_eq_aeval_map he]
  simp [orbitMatrix, Polynomial.map_prod]

/-- Splitting the orbit at `n` raises its second starting point to the power `q^n`. -/
public lemma orbitMatrix_add (q : ℕ) (A : Matrix ι ι R) (x : R) (n m : ℕ) :
    orbitMatrix q A x (n + m) = orbitMatrix q A x n * orbitMatrix q A (x ^ (q ^ n)) m := by
  simp only [orbitMatrix, prod_range_add, pow_add, pow_mul, map_mul]

/-- Adding one index appends one linear factor to the matrix product. -/
public lemma orbitMatrix_succ (q : ℕ) (A : Matrix ι ι R) (x : R) (n : ℕ) :
    orbitMatrix q A x (n + 1) = orbitMatrix q A x n *
      (A - algebraMap R (Matrix ι ι R) (x ^ (q ^ n))) := by
  simp only [orbitMatrix, prod_range_succ, map_mul, map_sub, aeval_X, aeval_C]

variable {F : Type*} [Field F] [Fintype F] {m : F[X]}

private lemma orbit_aeval (ρ : AdjoinRoot m →ₐ[F] Matrix ι ι F) (φ : F →+* R)
    (x : R) (n : ℕ) (P : F[X]) (h : (∏ i ∈ range n, (X - C (x ^ (Fintype.card F ^ i)))) =
      P.map φ) : orbitMatrix (Fintype.card F) (φ.mapMatrix (ρ (AdjoinRoot.root m))) x n =
        φ.mapMatrix (ρ (AdjoinRoot.mk m P)) := by
  have he : (algebraMap R (Matrix ι ι R)).comp φ =
      φ.mapMatrix.comp (algebraMap F (Matrix ι ι F)) := by
    ext a i j
    simp [algebraMap_matrix_apply, apply_ite φ]
  rw [orbitMatrix, h, ← map_aeval_eq_aeval_map he, aeval_algHom_apply, AdjoinRoot.aeval_eq]

/-- In a finite extension the orbit product through the extension degree is the image
of a power of the minimal polynomial in any matrix representation of a polynomial quotient. -/
public lemma orbitMatrix_extension {K : Type*} [Field K] [Finite K] [Algebra F K]
    (ρ : AdjoinRoot m →ₐ[F] Matrix ι ι F) (x : K) :
    orbitMatrix (Fintype.card F) ((algebraMap F K).mapMatrix (ρ (AdjoinRoot.root m))) x
        (Module.finrank F K) = (algebraMap F K).mapMatrix
          (ρ (AdjoinRoot.mk m (minpoly F x ^ (Module.finrank F K / (minpoly F x).natDegree)))) := by
  apply orbit_aeval
  rw [Polynomial.map_pow, FiniteFieldLine.orbit_product_polynomial]

/-- A power of Frobenius with exponent divisible by the degree of an irreducible
polynomial fixes any of its roots in a commutative algebra over the finite field. -/
public lemma fixed_root (φ : F →+* R) {x : R} {P : F[X]} (hi : Irreducible P)
    (hx : P.eval₂ φ x = 0) (e : ℕ) : x ^ (Fintype.card F ^ (P.natDegree * e)) = x := by
  have hdvd := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_mul_right P.natDegree e)
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨g, hg⟩ := hdvd
  have hz := congrArg (eval₂ φ x) hg
  simpa [hx, sub_eq_zero] using hz

/-- If `x` in a commutative ring is a root of a monic irreducible `P` over a finite field,
the orbit product through `e` blocks of length `deg P` gives the represented class of `P^e`. -/
public lemma orbitMatrix_root (ρ : AdjoinRoot m →ₐ[F] Matrix ι ι F) (φ : F →+* R)
    (P : F[X]) (hp : P.Monic) (hi : Irreducible P) (x : R) (hx : P.eval₂ φ x = 0) (e : ℕ) :
    orbitMatrix (Fintype.card F) (φ.mapMatrix (ρ (AdjoinRoot.root m))) x (P.natDegree * e) =
      φ.mapMatrix (ρ (AdjoinRoot.mk m P)) ^ e := by
  let : Fact (Irreducible P) := ⟨hi⟩
  let := hp.finite_adjoinRoot
  let := Module.finite_of_finite F (M := AdjoinRoot P)
  let ψ := AdjoinRoot.lift φ x hx
  have hd : Module.finrank F (AdjoinRoot P) = P.natDegree :=
    (AdjoinRoot.powerBasis hi.ne_zero).finrank
  have hmin : minpoly F (AdjoinRoot.root P) = P :=
    AdjoinRoot.minpoly_powerBasis_gen_of_monic hp
  have ho := FiniteFieldLine.orbit_product_polynomial (K := F) (AdjoinRoot.root P)
  rw [hd, hmin, Nat.div_self hi.natDegree_pos, pow_one] at ho
  have ht : ψ.comp (algebraMap F (AdjoinRoot P)) = φ := AdjoinRoot.lift_comp_of hx
  have hbase : orbitMatrix (Fintype.card F) (φ.mapMatrix (ρ (AdjoinRoot.root m))) x P.natDegree =
      φ.mapMatrix (ρ (AdjoinRoot.mk m P)) := by
    apply orbit_aeval
    apply_fun Polynomial.map ψ at ho
    simpa only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, map_pow,
      Polynomial.map_pow, show ψ (AdjoinRoot.root P) = x from AdjoinRoot.lift_root hx,
      Polynomial.map_map, ht] using ho
  have hfix : x ^ (Fintype.card F ^ P.natDegree) = x := by
    simpa only [mul_one] using fixed_root φ hi hx 1
  induction e with
  | zero => simp [orbitMatrix]
  | succ e ih =>
    rw [Nat.mul_succ, Nat.add_comm, orbitMatrix_add, hfix, hbase, ih, pow_succ']

end MetaMathlibExt.PolynomialCharacter
