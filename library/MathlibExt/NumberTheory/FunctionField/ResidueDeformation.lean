/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.ResidueOrbit
public import MathlibExt.NumberTheory.FunctionField.ResidueIndicators

/-!
# Deforming an orbit product

Scaling the increment by the characteristic determinant makes the change in each factor
a polynomial matrix multiple of that factor. In the product of the multipliers, the
coefficient of the increment of order `j` has degree at most a constant times `j`.
-/

open Polynomial Matrix Finset

namespace MetaMathlibExt.PolynomialCharacter

variable {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι]

private def Bounded (c a : ℕ) (p : E[X][X]) : Prop :=
  ∀ j : ℕ, (p.coeff j).natDegree ≤ a + c * j

namespace Bounded

variable {c a b : ℕ} {p q : E[X][X]}

private lemma mul (hp : Bounded c a p) (hq : Bounded c b q) : Bounded c (a + b) (p * q) := by
  intro j
  rw [coeff_mul]
  refine natDegree_sum_le_of_forall_le _ _ fun ⟨i, k⟩ hik => ?_
  have he : i + k = j := mem_antidiagonal.mp hik
  apply natDegree_mul_le.trans
  rw [← he, mul_add]
  exact (Nat.add_le_add (hp i) (hq k)).trans (by omega)

private lemma sub (hp : Bounded c a p) (hq : Bounded c a q) : Bounded c a (p - q) := by
  intro j
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hp j) (hq j))

private lemma one : Bounded c 0 (1 : E[X][X]) := by
  intro j
  simp only [coeff_one]
  split <;> simp

private lemma pow (hp : Bounded c a p) (n : ℕ) : Bounded c (n * a) (p ^ n) := by
  induction n with
  | zero => simpa using (one (E := E) (c := c))
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hp

private lemma finite_sum {α : Type*} (s : Finset α) {f : α → E[X][X]}
    (h : ∀ x, Bounded c a (f x)) : Bounded c a (∑ x ∈ s, f x) := by
  intro j
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ => h x j

private lemma finite_product {α : Type*} (s : Finset α) {f : α → E[X][X]}
    (h : ∀ x, Bounded c 0 (f x)) : Bounded c 0 (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact one
  | @insert x s hx ih => rw [prod_insert hx]; exact (h x).mul ih

private lemma monomial (p : E[X]) (n : ℕ) (h : p.natDegree ≤ a + c * n) :
    Bounded c a (C p * X ^ n) := by
  intro j
  rw [coeff_C_mul_X_pow]
  split
  · next he => exact he ▸ h
  · simp

private lemma const (p : E[X]) (h : p.natDegree ≤ a) : Bounded c a (C p) := by
  simpa using monomial (c := c) (a := a) p 0 (by simpa)

omit [DecidableEq ι] in
private lemma matrix_mul {A B : Matrix ι ι E[X][X]}
    (ha : ∀ i j, Bounded c 0 (A i j)) (hb : ∀ i j, Bounded c 0 (B i j)) :
    ∀ i j, Bounded c 0 ((A * B) i j) := by
  intro i j
  rw [Matrix.mul_apply]
  exact finite_sum _ fun k => (ha i k).mul (hb k j)

omit [Fintype ι] in
private lemma matrix_one : ∀ i j : ι, Bounded c 0 ((1 : Matrix ι ι E[X][X]) i j) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact one
  · intro k; simp

end Bounded

private lemma frob_add {R : Type*} [CommRing R] [Algebra F R] (x y : R) (n : ℕ) :
    (x + y) ^ (Fintype.card F ^ n) = x ^ (Fintype.card F ^ n) + y ^ (Fintype.card F ^ n) := by
  have h := map_add (FiniteField.frobeniusAlgHom F R ^ n) x y
  simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using h

private lemma scalar_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f.mapMatrix (algebraMap R (Matrix ι ι R) x) = algebraMap S (Matrix ι ι S) (f x) := by
  ext i j
  simp [Matrix.algebraMap_matrix_apply, apply_ite f]

private lemma moving_factor (A : Matrix ι ι F) (t : E[X]) (n : ℕ) :
    let q := Fintype.card F
    let M := C.mapMatrix ((algebraMap F E).mapMatrix A)
    let H := M - algebraMap E[X] (Matrix ι ι E[X]) t
    let L := H.adjugate.map (· ^ (q ^ n))
    C.mapMatrix M - algebraMap E[X][X] (Matrix ι ι E[X][X])
        ((C t + C H.det * X) ^ (q ^ n)) =
      (1 - (X : E[X][X]) ^ (q ^ n) • C.mapMatrix L) *
        C.mapMatrix (M - algebraMap E[X] (Matrix ι ι E[X]) (t ^ (q ^ n))) := by
  intro q M H L
  let ψ := (FiniteField.frobeniusAlgHom F E[X] ^ n).toRingHom
  have hψ (x : E[X]) : ψ x = x ^ (q ^ n) := by
    change (FiniteField.frobeniusAlgHom F E[X] ^ n) x = _
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  have hM : ψ.mapMatrix M = M := by
    apply Matrix.ext
    intro i j
    change ψ (C (algebraMap F E (A i j))) = C (algebraMap F E (A i j))
    rw [hψ, ← map_pow, ← map_pow, FiniteField.pow_card_pow]
  have hH : ψ.mapMatrix H = M - algebraMap E[X] (Matrix ι ι E[X]) (t ^ (q ^ n)) := by
    unfold H
    rw [map_sub, hM, scalar_map (ι := ι) ψ t, hψ]
  have hL : L = ψ.mapMatrix H.adjugate := Matrix.ext fun _ _ => (hψ _).symm
  have hdet : H.adjugate * H = algebraMap E[X] (Matrix ι ι E[X]) H.det := by
    rw [Matrix.adjugate_mul, Algebra.algebraMap_eq_smul_one]
  rw [← hH, hL, sub_mul, one_mul, smul_mul_assoc, ← map_mul, ← map_mul, hdet,
    scalar_map (ι := ι) ψ H.det, scalar_map (ι := ι) C (ψ H.det), hψ, hH, map_sub,
    scalar_map (ι := ι) C (t ^ (q ^ n)), frob_add (F := F), mul_pow, ← map_pow, ← map_pow,
    map_add, map_mul,
    sub_add_eq_sub_sub, ← map_mul, mul_comm (C _), map_mul]
  exact congrArg (_ - ·) (Algebra.smul_def (X ^ (q ^ n) : E[X][X])
    (algebraMap E[X][X] (Matrix ι ι E[X][X]) (C (H.det ^ (q ^ n))))).symm

private lemma orbit_commute {R : Type*} [CommRing R]
    (q : ℕ) (M : Matrix ι ι R) (x y : R) (n : ℕ) :
    orbitMatrix q M x n * (M - algebraMap R (Matrix ι ι R) y) =
      (M - algebraMap R (Matrix ι ι R) y) * orbitMatrix q M x n := by
  have h : M - algebraMap R (Matrix ι ι R) y = aeval M (X - C y) := by simp
  rw [h, orbitMatrix, ← map_mul, ← map_mul, mul_comm]

private lemma deformation (A : Matrix ι ι F) (t : E[X]) (c : ℕ) :
    let q := Fintype.card F
    let M := C.mapMatrix ((algebraMap F E).mapMatrix A)
    let H := M - algebraMap E[X] (Matrix ι ι E[X]) t
    (∀ i j, (H.adjugate i j).natDegree ≤ c) → ∀ n : ℕ, ∃ B : Matrix ι ι E[X][X],
      (∀ i j, Bounded c 0 (B i j)) ∧
      orbitMatrix q (C.mapMatrix M) (C t + C H.det * X) n =
        B * C.mapMatrix (orbitMatrix q M t n) := by
  intro q M H hc n
  induction n with
  | zero => exact ⟨1, Bounded.matrix_one, by simp [orbitMatrix]⟩
  | succ n ih =>
    obtain ⟨B, hb, he⟩ := ih
    let L := H.adjugate.map (· ^ (q ^ n))
    let W := 1 - (X : E[X][X]) ^ (q ^ n) • C.mapMatrix L
    refine ⟨B * W, Bounded.matrix_mul hb ?_, ?_⟩
    · intro i j
      unfold W
      rw [Matrix.sub_apply]
      refine (Bounded.matrix_one i j).sub ?_
      rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
      apply Bounded.monomial
      rw [zero_add, mul_comm c]
      exact natDegree_pow_le_of_le _ (hc i j)
    · rw [orbitMatrix_succ, he, mul_assoc, map_orbitMatrix, orbit_commute, moving_factor A t n,
        orbitMatrix_succ, map_mul, map_orbitMatrix, mul_assoc, mul_assoc]
      rw [← map_orbitMatrix, ← map_mul, ← map_mul, orbit_commute]

omit [Fintype ι] [DecidableEq ι] in
private lemma constant_matrix (A : Matrix ι ι E) (c : ℕ) (i j : ι) :
    Bounded c 0 (C (C (A i j))) := Bounded.const _ (natDegree_C _).le

private lemma indicator_bound (c q : ℕ) (A V : Matrix ι ι E) (B : Matrix ι ι E[X][X])
    (hb : ∀ i j, Bounded c 0 (B i j)) :
    Bounded c 0 (matrixIndicator q (C.mapMatrix (C.mapMatrix A))
      (B * C.mapMatrix (C.mapMatrix V))) := by
  refine Bounded.finite_product _ fun i => Bounded.finite_product _ fun j =>
    Bounded.one.sub ?_
  have hh := (Bounded.matrix_mul hb (show ∀ i j, Bounded c 0
      ((C.mapMatrix (C.mapMatrix V) : Matrix ι ι E[X][X]) i j) from
        constant_matrix V c) i j).sub (constant_matrix A c i j)
  simpa only [mul_zero] using! hh.pow (q - 1)

/-- Write `M` for a matrix over a finite field of order `q`, viewed over `E[X]`,
and `D` for the determinant of `M - t I`. Shifting `t` by `D Y` multiplies the
orbit product by a polynomial matrix `B`. For any two constant matrices `A`, `V`,
the coefficient of `Y^l` in `(X + D Y)^i` times the indicator of `A` at `B V`
times `X^j` has degree in `X` at most `i+j+c*l`, with `c` independent of the orbit length. -/
public theorem orbit_deformation (A : Matrix ι ι F) (t : E[X]) :
    let q := Fintype.card F
    let M := C.mapMatrix ((algebraMap F E).mapMatrix A)
    let D := (M - algebraMap E[X] (Matrix ι ι E[X]) t).det
    ∃ c : ℕ, ∀ n : ℕ, ∃ B : Matrix ι ι E[X][X],
      orbitMatrix q (C.mapMatrix M) (C t + C D * X) n =
        B * C.mapMatrix (orbitMatrix q M t n) ∧
      ∀ (U V : Matrix ι ι E) (i j l : ℕ),
        (((C X + C D * X) ^ i * matrixIndicator q (C.mapMatrix (C.mapMatrix U))
          (B * C.mapMatrix (C.mapMatrix V)) * C (X ^ j)).coeff l).natDegree ≤ i + j + c * l := by
  intro q M D
  let H := M - algebraMap E[X] (Matrix ι ι E[X]) t
  let c := max D.natDegree (univ.sup fun i => univ.sup fun j => (H.adjugate i j).natDegree)
  have hc (i j) : (H.adjugate i j).natDegree ≤ c :=
    (le_sup (f := fun j => (H.adjugate i j).natDegree) (mem_univ j)).trans
      ((le_sup (f := fun i => univ.sup fun j => (H.adjugate i j).natDegree)
        (mem_univ i)).trans (le_max_right _ _))
  refine ⟨c, fun n => ?_⟩
  obtain ⟨B, hb, he⟩ := deformation A t c hc n
  refine ⟨B, he, fun U V i j l => ?_⟩
  have hx : Bounded c 1 (C X + C D * X) := by
    have h1 := Bounded.const (c := c) (a := 1) (X : E[X]) (natDegree_X_le)
    have h2 : Bounded c 1 (C D * X) := by
      simpa only [pow_one] using Bounded.monomial (c := c) (a := 1) D 1
        (by rw [mul_one]; exact (le_max_left _ _).trans (Nat.le_add_left _ _))
    intro k
    rw [coeff_add]
    exact natDegree_add_le_of_degree_le (h1 k) (h2 k)
  have hj : Bounded c j (C ((X : E[X]) ^ j)) := Bounded.const _ (by simp)
  simpa only [mul_one, add_zero] using
    (((hx.pow i).mul (indicator_bound c q U V B hb)).mul hj) l

end MetaMathlibExt.PolynomialCharacter
