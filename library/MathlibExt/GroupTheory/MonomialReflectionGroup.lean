/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.StdRep

/-!
# The monomial groups `G(m, p, n)` and their complex reflections

For positive integers `m, p, n` with `p ∣ m`, the group `G(m, p, n) ⊆ GL_n(ℂ)` consists of the
matrices that permute the coordinate axes of `ℂⁿ` and scale them by `m`-th roots of unity, the
product of the `n` scalars being an `(m / p)`-th root of unity. This module defines it as a set
of elements of `GL_n(ℂ)`, acting on column vectors by the standard representation, together with
complex reflections and two explicit families of complex reflections.

## Main definitions

* `MonomialReflectionGroup.monomialGroup`: the elements of `G(m, p, n)`.
* `MonomialReflectionGroup.IsComplexReflection`: a nonidentity element whose fixed space has
  codimension one.
* `MonomialReflectionGroup.diagonalReflections`: the diagonal reflections by a nonidentity
  `(m / p)`-th root of unity on one coordinate axis.
* `MonomialReflectionGroup.transpositionReflections`: the reflections `e_i ↦ z e_j`,
  `e_j ↦ z⁻¹ e_i` for `i < j` and an `m`-th root of unity `z`.

## References

* T. Douvropoulos, J. B. Lewis and A. H. Morales, *Hurwitz numbers for reflection groups III:
  Uniform formulas*, arXiv:2308.04751v1, §2.2, p. 5.
* F. Paulin, *Cours d'agrégation : algèbre et géométrie euclidienne et hermitienne*, Orsay,
  2025–26, Exercise E.56(4), pp. 142–143.
-/

@[expose] public section

namespace MonomialReflectionGroup

open Matrix.GeneralLinearGroup

/-- **The monomial group `G(m, p, n)`.** The elements `g` of `GL_n(ℂ)` that permute the coordinate
axes of `ℂⁿ` and scale them by `m`-th roots of unity, with the product of the `n` scalars an
`(m / p)`-th root of unity: there are a permutation `σ` of the coordinates and scalars `c k` with
`c k ^ m = 1` and `(∏ k, c k) ^ (m / p) = 1` such that `g` sends the standard basis vector `e_k`
to `c k • e_{σ k}` in the standard representation.

Source: T. Douvropoulos, J. B. Lewis and A. H. Morales, *Hurwitz numbers for reflection groups
III: Uniform formulas*, arXiv:2308.04751v1, §2.2, p. 5. -/
def monomialGroup (m p n : ℕ) : Set (GL (Fin n) ℂ) :=
  {g | ∃ (σ : Equiv.Perm (Fin n)) (c : Fin n → ℂ), (∀ k, c k ^ m = 1) ∧
    (∏ k, c k) ^ (m / p) = 1 ∧
    ∀ k, stdRep (Fin n) ℂ g (Pi.single k 1) = c k • Pi.single (σ k) 1}

/-- **Complex reflection.** An element `g ≠ 1` of `GL_n(ℂ)` whose fixed space
`{v | g v = v}` in the standard representation has complex codimension one.

Source: T. Douvropoulos, J. B. Lewis and A. H. Morales, *Hurwitz numbers for reflection groups
III: Uniform formulas*, arXiv:2308.04751v1, §2.2, p. 5. -/
def IsComplexReflection {n : ℕ} (g : GL (Fin n) ℂ) : Prop :=
  g ≠ 1 ∧ Module.finrank ℂ (LinearMap.ker (stdRep (Fin n) ℂ g - LinearMap.id)) + 1 = n

/-- **Diagonal reflections of `G(m, p, n)`.** The elements that multiply one coordinate axis
`e_i` by a nonidentity `(m / p)`-th root of unity `ζ` and act identically on all other axes.

Source: T. Douvropoulos, J. B. Lewis and A. H. Morales, *Hurwitz numbers for reflection groups
III: Uniform formulas*, arXiv:2308.04751v1, §2.2, p. 5. -/
def diagonalReflections (m p n : ℕ) : Set (GL (Fin n) ℂ) :=
  {g | ∃ (i : Fin n) (ζ : ℂ), ζ ^ (m / p) = 1 ∧ ζ ≠ 1 ∧
    ∀ k, stdRep (Fin n) ℂ g (Pi.single k 1) = if k = i then ζ • Pi.single k 1 else Pi.single k 1}

/-- **Transposition reflections of `G(m, p, n)`.** For `i < j` and an `m`-th root of unity `z`,
the element sending `e_i ↦ z e_j` and `e_j ↦ z⁻¹ e_i` and fixing the other standard basis vectors.

Source: T. Douvropoulos, J. B. Lewis and A. H. Morales, *Hurwitz numbers for reflection groups
III: Uniform formulas*, arXiv:2308.04751v1, §2.2, p. 5. -/
def transpositionReflections (m n : ℕ) : Set (GL (Fin n) ℂ) :=
  {g | ∃ (i j : Fin n) (z : ℂ), i < j ∧ z ^ m = 1 ∧
    ∀ k, stdRep (Fin n) ℂ g (Pi.single k 1) =
      if k = i then z • Pi.single j 1 else if k = j then z⁻¹ • Pi.single i 1 else Pi.single k 1}

end MonomialReflectionGroup
