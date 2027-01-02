/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import MathlibExt.GroupTheory.MonomialReflectionGroup

/-!
# Reflection generators of the monomial groups

For positive integers `m, p, n` with `p ∣ m`, the complex reflections of `G(m, p, n)` are exactly
the diagonal reflections by a nonidentity `(m / p)`-th root of unity and the reflections
`e_i ↦ z e_j`, `e_j ↦ z⁻¹ e_i` for `i < j` and `z` an `m`-th root of unity; they generate
`G(m, p, n)`, and their fixed hyperplanes are `x_i = 0` and `x_j = z x_i`.

Source: T. Douvropoulos, J. B. Lewis and A. H. Morales, *Hurwitz numbers for reflection groups
III: Uniform formulas*, arXiv:2308.04751v1, §2.2, p. 5; F. Paulin, *Cours d'agrégation : algèbre
et géométrie euclidienne et hermitienne*, Orsay, 2025–26, Exercise E.56(4), pp. 142–143, for
generation by complex reflections, in the notation `m = de`, `p = e`.
-/

@[expose] public section

namespace MonomialReflectionGroup

open Matrix.GeneralLinearGroup

/-- **Reflection generators of the monomial groups.** Let `m, p, n` be positive integers with
`p ∣ m`.
* The complex reflections of `G(m, p, n)` are exactly the diagonal reflections (multiply one
  coordinate axis by a nonidentity `(m / p)`-th root of unity) and the transposition reflections
  (`e_i ↦ z e_j`, `e_j ↦ z⁻¹ e_i` for `i < j` and an `m`-th root of unity `z`).
* These reflections generate `G(m, p, n)`: the subgroup they generate is `G(m, p, n)`.
* The fixed hyperplane of the diagonal reflection on the axis `i` is `x_i = 0`.
* The fixed hyperplane of the transposition reflection for `i < j` and `z` is `x_j = z x_i`.

Source: T. Douvropoulos, J. B. Lewis and A. H. Morales, *Hurwitz numbers for reflection groups
III: Uniform formulas*, arXiv:2308.04751v1, §2.2, p. 5; F. Paulin, *Cours d'agrégation*, Orsay,
2025–26, Exercise E.56(4), pp. 142–143. -/
public theorem_wanted monomialGroup_reflections {m p n : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hn : 0 < n) (hpm : p ∣ m) :
    {g | g ∈ monomialGroup m p n ∧ IsComplexReflection g} =
        diagonalReflections m p n ∪ transpositionReflections m n ∧
      (Subgroup.closure (diagonalReflections m p n ∪ transpositionReflections m n) :
        Set (GL (Fin n) ℂ)) = monomialGroup m p n ∧
      (∀ (g : GL (Fin n) ℂ) (i : Fin n) (ζ : ℂ), ζ ^ (m / p) = 1 → ζ ≠ 1 →
        (∀ k, stdRep (Fin n) ℂ g (Pi.single k 1) =
          if k = i then ζ • Pi.single k 1 else Pi.single k 1) →
        LinearMap.ker (stdRep (Fin n) ℂ g - LinearMap.id) =
          LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i)) ∧
      ∀ (g : GL (Fin n) ℂ) (i j : Fin n) (z : ℂ), i < j → z ^ m = 1 →
        (∀ k, stdRep (Fin n) ℂ g (Pi.single k 1) =
          if k = i then z • Pi.single j 1 else if k = j then z⁻¹ • Pi.single i 1
          else Pi.single k 1) →
        LinearMap.ker (stdRep (Fin n) ℂ g - LinearMap.id) =
          LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j -
            z • LinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i)

end MonomialReflectionGroup
