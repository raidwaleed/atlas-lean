/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.MatrixScalarReachability
public import CSLibExt.Computability.Decidability.MatrixSemigroupMembership
public import CSLibExt.Computability.Decidability.MatrixVectorReachability

/-!
# Matrix, vector and scalar reachability over a semiring

Let `A₁, …, A_r` be square matrices of size `n` over a semiring. A word `w = i₁ ⋯ i_k` of indices
has at least one letter, and its product is `A_w = A_{i₁} ⋯ A_{i_k}`. Three problems ask whether
some word satisfies an equation.

## Main definitions

* `MatrixReachable`: `A_w = M`, for a given matrix `M`;
* `VectorReachable`: `α A_w = η`, for given rows `α` and `η`;
* `ScalarReachable`: `α A_w β = γ`, for a given row `α`, column `β` and scalar `γ`;
* `Mortal`: matrix reachability of the zero matrix;
* `MReach S r n`, `VReach S r n`, `SReach S r n`: the three problems over `S` with `r` generators of
  size `n`, as predicates on their instances;
* `WithDimension`: the problem in which the size is part of the instance.

## Main results

* `matrixReachable_iff_exists_word`, `vectorReachable_iff_exists_word`,
  `scalarReachable_iff_exists_word`: the three definitions, stated with words;
* `matrixReachable_int_iff`, `vectorReachable_int_iff`, `scalarReachable_int_iff`, `mortal_int_iff`:
  over the integers, these are the problems of `MatrixSemigroupMembership`,
  `MatrixVectorReachability`, `MatrixScalarReachability` and `MatrixMortality`.

## Implementation notes

The definitions use `Matrix.generatedSemigroup`, whose elements are the products of the words. They
allow any family of generators and any finite index type for the rows and columns. A family without
generators has no words, so it reaches nothing. The integer max-plus semiring `ℤ_max` is
`IntMaxPlus`, in `MathlibExt.Algebra.Tropical.MaxPlus`. Nothing is proved here about the
decidability of the problems.

## References

* S. Gaubert and R. D. Katz, *Reachability problems for products of matrices in semirings*,
  International Journal of Algebra and Computation 16(3), 603–627 (2006),
  [doi:10.1142/S021819670600313X](https://doi.org/10.1142/S021819670600313X). Numbering follows
  arXiv:math/0310028v1; §1 (Problems 1–3 and the discussion of mortality and the max-plus
  operations) and §2.1, equations (8)–(10).
-/

@[expose] public section

namespace Cslib.Decidability.MatrixReachability

open Matrix

variable {ι n S : Type*} [Fintype n] [Semiring S]

/-- **Matrix reachability.** For a family `A` of square matrices over a semiring, for example
`A₁, …, A_r`, and a matrix `M` of the same size: some word `w = i₁ ⋯ i_k` of indices, with `k ≥ 1`,
has the product `A_w = A_{i₁} ⋯ A_{i_k} = M`. In other words, `M` belongs to the semigroup generated
by the family. The empty word is excluded, so the identity matrix is reachable only as the product
of at least one generator. -/
def MatrixReachable (A : ι → Matrix n n S) (M : Matrix n n S) : Prop :=
  M ∈ generatedSemigroup A

/-- **Vector reachability.** For a family `A` of square matrices over a semiring and two rows `α`
and `η`, whose length is the size of the matrices: some nonempty word `w` of indices satisfies
`α A_w = η`. -/
def VectorReachable (A : ι → Matrix n n S) (α η : n → S) : Prop :=
  ∃ P, MatrixReachable A P ∧ α ᵥ* P = η

/-- **Scalar reachability.** For a family `A` of square matrices over a semiring, a row `α` and a
column `β`, whose length is the size of the matrices, and a scalar `γ`: some nonempty word `w` of
indices satisfies `α A_w β = γ`. -/
def ScalarReachable (A : ι → Matrix n n S) (α β : n → S) (γ : S) : Prop :=
  ∃ P, MatrixReachable A P ∧ α ᵥ* P ⬝ᵥ β = γ

/-- **Mortality.** A family of square matrices over a semiring is mortal if it reaches the zero
matrix: some nonempty word of indices has the product zero. -/
def Mortal (A : ι → Matrix n n S) : Prop :=
  MatrixReachable A 0

/-- **The problem `MReach(r, n)`.** Matrix reachability over the semiring `S` for `r` generators of
size `n`. An instance consists of the generators and the target matrix. Usually `r` and `n` are
positive; for `r = 0` there is no word, so every instance has the answer no. -/
def MReach (S : Type*) [Semiring S] (r n : ℕ) :
    (Fin r → Matrix (Fin n) (Fin n) S) × Matrix (Fin n) (Fin n) S → Prop
  | (A, M) => MatrixReachable A M

/-- **The problem `VReach(r, n)`.** Vector reachability over the semiring `S` for `r` generators of
size `n`. An instance consists of the generators, the initial row and the target row. -/
def VReach (S : Type*) [Semiring S] (r n : ℕ) :
    (Fin r → Matrix (Fin n) (Fin n) S) × (Fin n → S) × (Fin n → S) → Prop
  | (A, α, η) => VectorReachable A α η

/-- **The problem `SReach(r, n)`.** Scalar reachability over the semiring `S` for `r` generators of
size `n`. An instance consists of the generators, the row, the column and the target scalar. -/
def SReach (S : Type*) [Semiring S] (r n : ℕ) :
    (Fin r → Matrix (Fin n) (Fin n) S) × (Fin n → S) × (Fin n → S) × S → Prop
  | (A, α, β, γ) => ScalarReachable A α β γ

/-- **The dimension as part of the input.** From a problem `P n` for every dimension `n`, the
problem whose instances consist of a dimension `n ≥ 1` and an instance of `P n`. For `MReach S r`,
`VReach S r` and `SReach S r` these are the problems `MReach(r)`, `VReach(r)` and `SReach(r)`,
written without `n`. -/
def WithDimension {I : ℕ → Type*} (P : ∀ n, I n → Prop) : (Σ n : ℕ+, I n) → Prop
  | ⟨n, x⟩ => P n x

/-- **Matrix reachability by words.** A family `A` reaches the matrix `M` if and only if
`A_{i₁} ⋯ A_{i_k} = M` for some indices `i₁, …, i_k` with `k ≥ 1`. -/
theorem matrixReachable_iff_exists_word [DecidableEq n] (A : ι → Matrix n n S) (M : Matrix n n S) :
    MatrixReachable A M ↔ ∃ w : List ι, w ≠ [] ∧ (w.map A).prod = M := by
  have fold (w : List ι) (P : Matrix n n S) :
      w.foldl (fun P j ↦ P * A j) P = P * (w.map A).prod := by
    induction w generalizing P with
    | nil => simp
    | cons j w ih => simp [ih, Matrix.mul_assoc]
  rw [MatrixReachable, mem_generatedSemigroup_iff]
  constructor
  · rintro ⟨i, w, rfl⟩
    exact ⟨i :: w, by simp, by simp [fold]⟩
  · rintro ⟨_ | ⟨i, w⟩, hw, rfl⟩
    · exact (hw rfl).elim
    · exact ⟨i, w, by simp [fold]⟩

/-- **Vector reachability by words.** A family `A` takes the row `α` to the row `η` if and only if
`α A_{i₁} ⋯ A_{i_k} = η` for some indices `i₁, …, i_k` with `k ≥ 1`. -/
theorem vectorReachable_iff_exists_word [DecidableEq n] (A : ι → Matrix n n S) (α η : n → S) :
    VectorReachable A α η ↔ ∃ w : List ι, w ≠ [] ∧ α ᵥ* (w.map A).prod = η := by
  simp [VectorReachable, matrixReachable_iff_exists_word]

/-- **Scalar reachability by words.** For a row `α` and a column `β`, a family `A` reaches the
scalar `γ` if and only if `α A_{i₁} ⋯ A_{i_k} β = γ` for some indices `i₁, …, i_k` with `k ≥ 1`. -/
theorem scalarReachable_iff_exists_word [DecidableEq n] (A : ι → Matrix n n S) (α β : n → S)
    (γ : S) :
    ScalarReachable A α β γ ↔ ∃ w : List ι, w ≠ [] ∧ α ᵥ* (w.map A).prod ⬝ᵥ β = γ := by
  simp [ScalarReachable, matrixReachable_iff_exists_word]

section Integers

variable {d : ℕ}

/-- **Matrix reachability over the integers.** For a list of integer matrices, matrix reachability
is membership in the generated matrix semigroup. -/
theorem matrixReachable_int_iff (A : List (Matrix (Fin d) (Fin d) ℤ))
    (M : Matrix (Fin d) (Fin d) ℤ) :
    MatrixReachable A.get M ↔ MatrixSemigroupMembership.membership (A, M) :=
  Iff.rfl

/-- **Vector reachability over the integers.** For a list of integer matrices, vector reachability
is the vector reachability problem for integer matrix semigroups. -/
theorem vectorReachable_int_iff (A : List (Matrix (Fin d) (Fin d) ℤ)) (α η : Fin d → ℤ) :
    VectorReachable A.get α η ↔ MatrixVectorReachability.reachable A α η :=
  Iff.rfl

/-- **Scalar reachability over the integers.** For a list of integer matrices, scalar reachability
is the scalar reachability problem for integer matrix semigroups. -/
theorem scalarReachable_int_iff (A : List (Matrix (Fin d) (Fin d) ℤ)) (α β : Fin d → ℤ) (γ : ℤ) :
    ScalarReachable A.get α β γ ↔ MatrixScalarReachability.Reachable A α β γ :=
  Iff.rfl

/-- **Mortality over the integers.** In positive dimension, a list of integer matrices is mortal if
and only if the set of its members is mortal in the sense of the matrix mortality problem. -/
theorem mortal_int_iff [NeZero d] (A : List (Matrix (Fin d) (Fin d) ℤ)) :
    Mortal A.get ↔ MatrixMortal A.toFinset :=
  MatrixSemigroupMembership.membership_zero_iff_matrixMortal A

end Integers

end Cslib.Decidability.MatrixReachability
