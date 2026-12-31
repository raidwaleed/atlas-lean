/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Correspondences.Components
public import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Products with simplices, and the torus of dimension zero

The algebraic simplices are geometrically irreducible (`simplex_geo`), so the irreducible components
of `Δ^m × U` are those of `U` (`components`). The torus of dimension zero is the point, and the
finite correspondences from `U` to it have one generator for each irreducible component of `U`
(`basis_bijective`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels FiniteTransferProductModels
open MotivicStandardSchemes
open scoped AlgebraicGeometry

variable {k : Type} [Field k] {P : SmoothProductSystem k} (A : StandardSchemes P)

/- Eliminate the zeroth barycentric coordinate. -/
private theorem simplex_poly (k : Type) [Field k] (n : ℕ) :
    Nonempty (simplexRing k n ≃ₐ[k] MvPolynomial (Fin n) k) := by
  let V := MvPolynomial (Fin n) k
  let v : Fin (n + 1) → V := Fin.cases (1 - ∑ i, MvPolynomial.X i) MvPolynomial.X
  let f := MvPolynomial.aeval (R := k) v
  let m := Ideal.Quotient.mkₐ k (simplexRelation k n)
  have hf : ∀ x ∈ simplexRelation k n, f x = 0 := by
    change simplexRelation k n ≤ RingHom.ker f.toRingHom
    rw [simplexRelation, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change f ((∑ i, MvPolynomial.X i) - 1) = 0
    rw [map_sub, map_one, map_sum, Fin.sum_univ_succ]
    simp [f, v, V]
  let g := Ideal.Quotient.liftₐ _ f hf
  let h := MvPolynomial.aeval (R := k) (fun i : Fin n => m (MvPolynomial.X i.succ))
  have e : g.comp m = f := Ideal.Quotient.liftₐ_comp _ _ _
  have hg (i) : g (m (MvPolynomial.X i)) = v i := by
    rw [← AlgHom.comp_apply, e]; exact MvPolynomial.aeval_X _ _
  have h₁ : h.comp g = AlgHom.id k _ := by
    apply Ideal.Quotient.algHom_ext k
    apply MvPolynomial.algHom_ext
    intro i
    change h (g (m (MvPolynomial.X i))) = m (MvPolynomial.X i)
    rw [hg]
    cases i using Fin.cases with
    | zero =>
      have hm : m ((∑ i, MvPolynomial.X i) - 1) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [map_sub, map_sum, map_one, sub_eq_zero, Fin.sum_univ_succ] at hm
      simp only [v, Fin.cases_zero, map_sub, map_one, map_sum]
      simp only [h, MvPolynomial.aeval_X]
      exact sub_eq_of_eq_add hm.symm
    | succ i => simp [h, v]
  have h₂ : g.comp h = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change g (h (MvPolynomial.X i)) = MvPolynomial.X i
    simp only [h, MvPolynomial.aeval_X, hg, v, Fin.cases_succ]
  exact ⟨AlgEquiv.ofAlgHom g h h₂ h₁⟩

private theorem affine_geo (n : ℕ) : GeometricallyIrreducible
    (Spec.map (CommRingCat.ofHom (algebraMap k (affineRing k n)))) := by
  change GeometricallyIrreducible
    (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin n) k)))
  rw [← AffineSpace.SpecIso_inv_over (n := Fin n) (.of k)]
  infer_instance

theorem simplex_geo (m : SimplexCategory) :
    GeometricallyIrreducible (A.simplex.obj m).scheme.hom := by
  let e := (simplex_poly k m.len).some
  let f := CommRingCat.ofHom e.symm.toRingEquiv.toRingHom
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).2 e.symm.bijective
  have h : CommRingCat.ofHom (algebraMap k (simplexRing k m.len)) =
      CommRingCat.ofHom (algebraMap k (affineRing k m.len)) ≫ f := by
    ext x
    exact (e.symm.commutes x).symm
  have := affine_geo (k := k) m.len
  rw [A.simplex_base, h, Spec.map_comp]
  infer_instance

/- Projection from a simplex product preserves the set of irreducible components. -/
def components (m : SimplexCategory) (U : SmoothScheme k) :
    irreducibleComponents (P.obj (A.simplex.obj m) U).scheme.left ≃
      irreducibleComponents U.scheme.left := by
  have := simplex_geo A m
  let f := (P.geometry (A.simplex.obj m) U).snd.left
  have : GeometricallyIrreducible f := by
    change GeometricallyIrreducible ((P.geometry (A.simplex.obj m) U).iso.hom ≫
      pullback.snd (A.simplex.obj m).scheme.hom U.scheme.hom)
    infer_instance
  have : UniversallyOpen f := by
    change UniversallyOpen ((P.geometry (A.simplex.obj m) U).iso.hom ≫
      pullback.snd (A.simplex.obj m).scheme.hom U.scheme.hom)
    infer_instance
  exact f.irreducibleComponentsEquiv f.isOpenMap

theorem torus0_iso : IsIso (A.torus 0).scheme.hom := by
  have h : IsIso A.torusUnit.hom.left := (schemeFunctor (k := k)).map_isIso A.torusUnit.hom
  rw [← Over.w A.torusUnit.hom, P.unit_base]
  infer_instance

def toTorus (U : SmoothScheme k) : U ⟶ A.torus 0 := by
  have := torus0_iso A
  exact Over.homMk (U.scheme.hom ≫ inv (A.torus 0).scheme.hom) (by simp)

variable (G₀ : GraphSystem k)

/- Over the point each component of the source gives exactly one integral support. -/
theorem basis_bijective (U : SmoothScheme k) :
    Function.Bijective (G₀.geometry U (A.torus 0) (toTorus A U)).image := by
  have := torus0_iso A
  let p : productScheme U (A.torus 0) ⟶ U.scheme.left := pullback.fst _ _
  have : IsIso p := by dsimp [p]; infer_instance
  have hp := p.isOpenEmbedding.injective
  let D := G₀.geometry U (A.torus 0) (toTorus A U)
  have h (z : irreducibleComponents U.scheme.left) :
      p '' ((D.image z).support : Set (productScheme U (A.torus 0))) = z.val := by
    let b := graphMap (toTorus A U)
    have hb : b ≫ p = 𝟙 _ := pullback.lift_fst _ _ _
    have he : p (b z.property.1.genericPoint) = z.property.1.genericPoint := by
      rw [← Scheme.Hom.comp_apply, hb]; rfl
    rw [D.image_eq]
    refine (p.homeomorph.image_closure {b z.property.1.genericPoint}).trans ?_
    change closure (p '' {b z.property.1.genericPoint}) = z.val
    rw [Set.image_singleton, he, z.property.1.closure_genericPoint
        (isClosed_of_mem_irreducibleComponents _ z.property)]
  constructor
  · intro x y e
    change D.image x = D.image y at e
    exact Subtype.ext (by rw [← h x, ← h y, e])
  · intro a
    obtain ⟨x, hx⟩ := a.presentation.component
    let z : irreducibleComponents U.scheme.left :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    use z
    have he : (D.image z).support = a.support := by
      apply SetLike.coe_injective
      apply Set.image_injective.mpr hp
      rw [h, component_eq_connected G₀ (X := U) z (x := x) mem_irreducibleComponent,
        ← hx, ← a.presentation.support_eq]
      change Set.range (⇑p ∘ ⇑a.presentation.inclusion) = p '' Set.range a.presentation.inclusion
      rw [Set.range_comp]
    change D.image z = a
    generalize D.image z = b at he ⊢
    cases b; cases a; congr

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
