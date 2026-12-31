/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Logic.Equiv.Fintype

/-!
# Standard smoothness with the first Jacobian block

Mathlib allows a presentation to select any injection of the relation indices into the
variable indices. In the ordered description, relation `i` selects variable `i`.
The entries use `MvPolynomial.pderiv`, with the monomial formula `MvPolynomial.pderiv_monomial`.
The signed sum with permutations acting on columns is `Matrix.det_apply` on the transpose,
using `Matrix.det_transpose`.
-/

namespace Algebra

open MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n c : ℕ}

/-- For `c ≤ n`, a family `f` of `c` equations in `n` variables over a commutative ring
is a standard smooth presentation in the given order if the determinant of its first
Jacobian block is a unit modulo the equations. Row `i` differentiates in variable `i`,
and column `j` uses the polynomial `f j`.

Source: [The Stacks Project Authors, *The Stacks Project* (Definition 10.137.5,
Tag 00T6)][StacksProject-a04446e5] (not read; unverified). -/
@[expose] public def IsStandardSmoothPresentation (h : c ≤ n)
    (f : Fin c → MvPolynomial (Fin n) R) : Prop :=
  IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range f))
    (Matrix.of fun i j => pderiv (Fin.castLE h i) (f j)).det)

private lemma jacobian_unit_iff (P : PreSubmersivePresentation R S (Fin n) (Fin c))
    (h : c ≤ n) (hm : ∀ i, P.map i = Fin.castLE h i) :
    IsUnit P.jacobian ↔ IsStandardSmoothPresentation h P.relation := by
  have he : P.jacobiMatrix = Matrix.of fun i j => pderiv (Fin.castLE h i) (P.relation j) := by
    ext i j : 1
    rw [P.jacobiMatrix_apply, hm, Matrix.of_apply]
  unfold IsStandardSmoothPresentation
  rw [← he, ← isUnit_map_iff (Ideal.quotientEquivAlgOfEq R P.span_range_relation_eq_ker),
    Ideal.quotientEquivAlgOfEq_mk, ← isUnit_map_iff P.quotientEquiv, P.quotientEquiv_mk,
    P.jacobian_eq_jacobiMatrix_det]

/-- A commutative algebra `S` over a commutative ring `R` is standard smooth in Mathlib's
sense exactly when it is isomorphic over `R` to a polynomial algebra on `n` variables modulo
`c ≤ n` equations whose Jacobian in the first `c` variables has unit determinant in the
quotient. The number of equations may be zero.

Source: [The Stacks Project Authors, *The Stacks Project* (Definition 10.137.5,
Tag 00T6)][StacksProject-a04446e5] (not read; unverified) for the ordered presentation. -/
public theorem IsStandardSmooth.iff_exists_firstJacobianBlock :
    IsStandardSmooth R S ↔ ∃ (n c : ℕ) (h : c ≤ n) (f : Fin c → MvPolynomial (Fin n) R),
      IsStandardSmoothPresentation h f ∧
        Nonempty (S ≃ₐ[R] (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range f))) := by
  constructor
  · rintro ⟨ι, σ, hσ, hι, ⟨P⟩⟩
    let _ := Fintype.ofFinite ι
    let _ := Fintype.ofFinite σ
    let Q := P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm
    have h := Fintype.card_le_of_injective P.map P.map_inj
    -- Reindex uses the inverse permutation on variable names.
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair Q.map (Fin.castLE h)
      Q.map_inj (Fin.castLE_injective h)
    let T := Q.reindex π.symm (Equiv.refl _)
    refine ⟨_, _, h, T.relation, (jacobian_unit_iff T.toPreSubmersivePresentation h hπ).mp
      T.jacobian_isUnit, ?_⟩
    exact ⟨(T.quotientEquiv.restrictScalars R).symm.trans
      (Ideal.quotientEquivAlgOfEq R T.span_range_relation_eq_ker.symm)⟩
  · rintro ⟨n, c, h, f, hf, ⟨e⟩⟩
    let P := PreSubmersivePresentation.naive (v := f) (Fin.castLE h) (Fin.castLE_injective h)
    let Q : SubmersivePresentation R (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range f))
        (Fin n) (Fin c) := ⟨P, (jacobian_unit_iff P h (fun _ => rfl)).mpr hf⟩
    exact (Q.ofAlgEquiv e.symm).isStandardSmooth

/-- With no equations the ordered presentation over a commutative ring has determinant
one by `Matrix.det_isEmpty`, and `AlgEquiv.quotientBot` identifies the quotient with the
polynomial algebra. -/
public theorem IsStandardSmoothPresentation.empty (f : Fin 0 → MvPolynomial (Fin n) R) :
    IsStandardSmoothPresentation (Nat.zero_le n) f ∧
      Nonempty ((MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range f)) ≃ₐ[R]
        MvPolynomial (Fin n) R) := by
  constructor
  · unfold IsStandardSmoothPresentation
    rw [Matrix.det_isEmpty, map_one]
    exact isUnit_one
  · have h : Ideal.span (Set.range f) = ⊥ := by rw [Set.range_eq_empty, Ideal.span_empty]
    exact ⟨(Ideal.quotientEquivAlgOfEq R h).trans (AlgEquiv.quotientBot R _)⟩

end Algebra
