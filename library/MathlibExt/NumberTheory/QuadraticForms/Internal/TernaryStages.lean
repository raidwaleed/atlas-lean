/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.NumberTheory.QuadraticForms.Internal.MarkedTernary

/-!
# Ternary forms, extension norms and auxiliary primes

A negative entry denotes a prime at which two different isotropic lines are used. The 21
stages that need no neighbour have the empty list as their only test. The ten stages that
also move at two have no lists here, since the plans in `MixedPlansA` to `MixedPlansD`
give their tests.

The escalation is due to M. Bhargava and J. Hanke, *Universal quadratic forms and the
290-Theorem*, preprint (2011).
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal

/- The data specifying one ternary step and its candidate transfer tests. -/
structure Stage where
  /- Polar matrix. -/
  T : Matrix (Fin 3) (Fin 3) ℤ
  /- Norm of the next vector. -/
  test : ℕ
  /- Primes for which a square factor alone suffices. -/
  direct : List ℤ
  /- Lists of signed auxiliary primes. -/
  rules : List (List ℤ)

/- The ternary form, extension norm and prime tests for this case. -/
def stage0 : Stage :=
  ⟨!![2, 0, 0; 0, 2, 0; 0, 0, 2], 7,
   [],
   [[]]⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage1 : Stage :=
  ⟨!![2, 0, 0; 0, 2, 0; 0, 0, 4], 14,
   [],
   [[]]⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage2 : Stage :=
  ⟨!![2, 0, 0; 0, 2, 0; 0, 0, 6], 6,
   [],
   [[]]⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage3 : Stage :=
  ⟨!![2, 0, 0; 0, 2, 1; 0, 1, 2], 6,
   [],
   [[]]⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage4 : Stage :=
  ⟨!![2, 0, 0; 0, 2, -1; 0, -1, 4], 21,
   [],
   [[]]⟩

/- The ternary form, extension norm and direct primes for this case. -/
def stage5 : Stage :=
  ⟨!![2, 0, 0; 0, 2, -1; 0, -1, 6], 22,
   [3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47],
   []⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage6 : Stage :=
  ⟨!![2, 0, -1; 0, 2, 1; -1, 1, 2], 14,
   [],
   [[]]⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage7 : Stage :=
  ⟨!![2, 0, -1; 0, 2, -1; -1, -1, 6], 6,
   [],
   [[]]⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage8 : Stage :=
  ⟨!![2, 0, 0; 0, 4, 0; 0, 0, 4], 7,
   [],
   [[]]⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage9 : Stage :=
  ⟨!![2, 0, 0; 0, 4, 0; 0, 0, 6], 10,
   [],
   [[]]⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage10 : Stage :=
  ⟨!![2, 0, 0; 0, 4, 0; 0, 0, 8], 14,
   [],
   [[]]⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage11 : Stage :=
  ⟨!![2, 0, 0; 0, 4, 0; 0, 0, 10], 10,
   [],
   [[]]⟩

/- The ternary form, extension norm and direct primes for this case. -/
def stage12 : Stage :=
  ⟨!![2, 0, 0; 0, 4, 1; 0, 1, 6], 23,
   [5, 7, 11, 13, 17, 19, 29, 31, 37, 41, 43, 47],
   []⟩

/- The ternary form, extension norm and direct primes for this case. -/
def stage13 : Stage :=
  ⟨!![2, 0, 0; 0, 4, 1; 0, 1, 8], 31,
   [5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59],
   []⟩

/- The ternary form, extension norm and direct primes for this case. -/
def stage14 : Stage :=
  ⟨!![2, 0, 0; 0, 4, 1; 0, 1, 10], 13,
   [5, 7, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53],
   []⟩

/- The ternary form, extension norm and direct primes for this case. -/
def stage15 : Stage :=
  ⟨!![2, 0, 0; 0, 4, 1; 0, 1, 4], 10,
   [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53],
   []⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage16 : Stage :=
  ⟨!![2, 0, 0; 0, 4, -2; 0, -2, 8], 7,
   [3, 5, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53],
   [[3],
    [5, 11],
    [-5, 19],
    [5, 23],
    [11, 13],
    [13, 19]]⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage17 : Stage :=
  ⟨!![2, 0, 0; 0, 4, -2; 0, -2, 10], 7,
   [],
   [[]]⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage18 : Stage :=
  ⟨!![2, 1, 0; 1, 2, 0; 0, 0, 4], 10,
   [],
   [[]]⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage19 : Stage :=
  ⟨!![2, 0, -1; 0, 4, 0; -1, 0, 6], 10,
   [],
   [[]]⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage20 : Stage :=
  ⟨!![2, 0, -1; 0, 4, 0; -1, 0, 10], 10,
   [3, 5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53],
   [[5],
    [3, 11],
    [3, 17],
    [-13, -17],
    [-23, -31],
    [-23, -41],
    [7, 11, -13],
    [-29, 41],
    [29, -41],
    [7, 13, 23],
    [11, -13, 17],
    [7, 23, 29],
    [13, 17, 23],
    [11, -23, 29]]⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage21 : Stage :=
  ⟨!![2, 0, 1; 0, 4, 1; 1, 1, 4], 13,
   [],
   [[]]⟩

/- The ternary form, extension norm and direct primes for this case. -/
def stage22 : Stage :=
  ⟨!![2, 0, -1; 0, 4, 1; -1, 1, 8], 29,
   [3, 5, 11, 13, 17, 19, 23, 31, 37, 41, 43, 47],
   []⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage23 : Stage :=
  ⟨!![2, 0, 1; 0, 4, 1; 1, 1, 6], 7,
   [],
   [[]]⟩

/- The ternary form, extension norm and direct primes for this case. -/
def stage24 : Stage :=
  ⟨!![2, 0, -1; 0, 4, 1; -1, 1, 10], 29,
   [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47],
   []⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage25 : Stage :=
  ⟨!![2, 0, 1; 0, 4, -2; 1, -2, 6], 14,
   [],
   [[]]⟩

/- The ternary form, extension norm and prime tests for this case. The smallest number that the
form misses is 10; the extension norm is 14, another critical number that it misses. -/
def stage26 : Stage :=
  ⟨!![2, 0, -1; 0, 4, -2; -1, -2, 10], 14,
   [3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43, 47, 53],
   [[3],
    [7],
    [-5, 11],
    [5, 19],
    [13, 19],
    [5, 11, 13]]⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage27 : Stage :=
  ⟨!![2, -1, 0; -1, 4, 0; 0, 0, 4], 5,
   [3, 5, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53],
   [[3],
    [5, 11],
    [-5, 19],
    [5, 23],
    [11, 13],
    [13, 19]]⟩

/- The ternary form, extension norm and direct primes for this case. -/
def stage28 : Stage :=
  ⟨!![2, -1, 0; -1, 4, 0; 0, 0, 6], 6,
   [5, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53],
   []⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage29 : Stage :=
  ⟨!![2, -1, 0; -1, 4, 1; 0, 1, 6], 5,
   [],
   [[]]⟩

/- The ternary form, extension norm and direct primes for this case. -/
def stage30 : Stage :=
  ⟨!![2, -1, -1; -1, 4, -1; -1, -1, 6], 17,
   [3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43, 47],
   []⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage31 : Stage :=
  ⟨!![2, -1, -1; -1, 4, -1; -1, -1, 4], 10,
   [],
   [[]]⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage32 : Stage :=
  ⟨!![2, -1, -1; -1, 2, 0; -1, 0, 4], 5,
   [],
   [[]]⟩

/- The ternary form, extension norm and direct primes for this case. -/
def stage33 : Stage :=
  ⟨!![2, -1, -1; -1, 4, 0; -1, 0, 6], 10,
   [3, 5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47],
   []⟩

/- The ternary form, extension norm and prime tests for this case. -/
def stage34 : Stage :=
  ⟨!![2, -1, 1; -1, 4, -1; 1, -1, 4], 6,
   [],
   [[]]⟩

/- Ternary steps used in the integer representation test. -/
def stages : List Stage :=
  [stage0, stage1, stage2, stage3, stage4, stage5, stage6,
   stage7, stage8, stage9, stage10, stage11, stage12, stage13,
   stage14, stage15, stage16, stage17, stage18, stage19, stage20,
   stage21, stage22, stage23, stage24, stage25, stage26, stage27,
   stage28, stage29, stage30, stage31, stage32, stage33, stage34]

/- An extension of this ternary matrix by the prescribed test norm with positive bordered
determinant. -/
def Stage.admits (S : Stage) (A : Extension) : Prop :=
  A.T = S.T ∧ A.t = S.test ∧ 0 < A.discriminant

/- Among the residues in the radical modulo the determinant, the mark is determined up to integral
automorphisms by its norm modulo twice the determinant squared and its order. -/
def Extension.uniqueMark (A : Extension) (w : ℤ) : Prop :=
  ∀ y : Fin 3 → ℤ, (∀ i, A.T.det ∣ (A.T *ᵥ y) i) →
    (2 * A.T.det ^ 2 ∣ y ⬝ᵥ A.T *ᵥ y - A.shift w ⬝ᵥ A.T *ᵥ A.shift w) →
    (∀ a : ℤ, (∀ i, A.T.det ∣ a * y i) ↔ (∀ i, A.T.det ∣ a * A.shift w i)) →
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, Pᵀ * A.T * P = A.T ∧
      ∀ i, A.T.det ∣ (P *ᵥ y) i - A.shift w i

/- The test at a signed prime: the residual is a square modulo it, and for a negative entry the
square is not zero. -/
def Pass (p g : ℤ) : Prop := (0 < p ∨ ¬ p ∣ g) ∧ ∃ u : ℤ, p ∣ g - u ^ 2

/- Either the common factor `l` is on the direct list, and no rule is needed, or `l = 1` and the
residual passes every test of one of the rules. -/
def Stage.allows (S : Stage) (g l : ℤ) : Prop :=
  l ∈ S.direct ∨ (l = 1 ∧ ∃ r ∈ S.rules, ∀ p ∈ r, Pass p g)

end NumberTheory.QuadraticForms.Internal
