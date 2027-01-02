/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.PlaneJetSpecialization
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Analysis.Complex.Cardinality

/-!
# Independent coordinates for plane interpolation

Choose twenty coordinates from a transcendence basis of the complex numbers. If the
Taylor conditions admit a nonzero solution at these points, they admit one within the
same degree bound at any ten points over an integral domain, including the universal
points over the integer polynomial ring in twenty variables.
-/

@[expose] public section

namespace MathlibExt.PlaneInterpolation

/-- The integer polynomial ring in twenty point coordinates. -/
abbrev Params := MvPolynomial (Fin 10 × Fin 2) ℤ

/-- Ten points whose coordinates are the twenty variables. -/
noncomputable def universal (i : Fin 10) (j : Fin 2) : Params := MvPolynomial.X (i, j)

/-- Algebraic independence over the integers of all twenty complex coordinates. -/
def Independent (p : Fin 10 → Fin 2 → ℂ) : Prop :=
  AlgebraicIndependent ℤ (Function.uncurry p)

/-- There are ten points with algebraically independent coordinates. Use
`exists_isTranscendenceBasis'`, `MvPolynomial.cardinalMk_le_max`, and
`Algebra.IsAlgebraic.cardinalMk_le_max` to rule out a finite basis. -/
theorem exists_independent : ∃ p, Independent p := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' ℤ ℂ
  have hi : Infinite ι := by
    constructor
    intro hf
    let S := Algebra.adjoin ℤ (Set.range x)
    have hs : Cardinal.mk S ≤ Cardinal.aleph0 := by
      rw [← Cardinal.mk_congr hx.1.aevalEquiv.toEquiv]
      exact MvPolynomial.cardinalMk_le_max.trans
        (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
    have : Algebra.IsAlgebraic S ℂ := hx.isAlgebraic
    have h := (Algebra.IsAlgebraic.cardinalMk_le_max S ℂ).trans (max_le hs le_rfl)
    rw [Cardinal.mk_complex] at h
    exact Cardinal.aleph0_lt_continuum.not_ge h
  let e : (Fin 10 × Fin 2) ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  let g := e.trans (Infinite.natEmbedding ι)
  exact ⟨fun i j => x (g (i, j)), hx.1.comp g g.injective⟩

variable {p : Fin 10 → Fin 2 → ℂ}

/-- Independent coordinates make each list of ten coordinate values injective,
by `AlgebraicIndependent.injective`. -/
theorem Independent.coordinate (h : Independent p) (j : Fin 2) :
    Function.Injective fun i => p i j := by
  intro i k e
  exact congrArg Prod.fst (AlgebraicIndependent.injective h (a₁ := (i, j)) (a₂ := (k, j)) e)

/-- Evaluate the twenty indeterminates at a configuration in a commutative ring. -/
noncomputable def values {B : Type*} [CommRing B] (q : Fin 10 → Fin 2 → B) : Params →+* B :=
  (MvPolynomial.aeval (Function.uncurry q)).toRingHom

/-- Evaluating the universal points gives the chosen configuration by `MvPolynomial.aeval_X`. -/
theorem values_universal {B : Type*} [CommRing B] (q : Fin 10 → Fin 2 → B) (i : Fin 10) :
    values q ∘ universal i = q i := by
  funext j
  simp [values, universal]

/-- If the prescribed Taylor conditions and strict degree bound admit a nonzero
polynomial at independent complex points, they admit one at any ten points over
an integral domain. This applies `specialize_plane_jets` to the universal points. -/
theorem Independent.specialize (h : Independent p) {d : ℕ} {m : Fin 10 → ℕ}
    {f : MvPolynomial (Fin 2) ℂ} (hf : f ≠ 0) (hd : DegreeBelow d f)
    (hp : ∀ i, VanishesTo (p i) (m i) f) {B : Type*} [CommRing B] [IsDomain B]
    (q : Fin 10 → Fin 2 → B) :
    ∃ g : MvPolynomial (Fin 2) B, g ≠ 0 ∧ DegreeBelow d g ∧ ∀ i, VanishesTo (q i) (m i) g := by
  have he : Function.Injective (values p) := h
  simpa only [values_universal] using specialize_plane_jets (p := universal) (m := m)
    he (values q) hf hd (by simpa only [values_universal] using hp)

end MathlibExt.PlaneInterpolation
