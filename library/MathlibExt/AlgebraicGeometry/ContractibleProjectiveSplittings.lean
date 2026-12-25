/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BoundedProjectiveDisks
import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.Cycles

/-!
# Splitting a contractible bounded projective complex

Suppose a bounded complex of finite projectives over a commutative ring represents zero
in the derived category. Its identity is homotopic to zero. Restricting the contraction
to cycles splits the preceding differential. This identifies the complex with the disk
complex of its bounded family of finite projective cycle modules.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex

open CategoryTheory CategoryTheory.Limits DerivedCategory

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] (C : Complex R)

open MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction (cycles)

private lemma square_zero (i : ℤ) (x : C.cochain.X i) :
    C.cochain.d (i + 1) (i + 1 + 1) (C.cochain.d i (i + 1) x) = 0 :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (C.cochain.d_comp_d i (i + 1) (i + 1 + 1))) x

variable (h : IsZero C.obj)

private def contracting : Homotopy (𝟙 C.cochain) 0 :=
  C.homotopyOfMapEq C _ _ (h.eq_of_src _ _)

private lemma section_cycle (i : ℤ) (y : cycles C (i + 1)) :
    C.cochain.d i (i + 1) ((contracting C h).hom (i + 1) i y.val) = y.val := by
  let s := contracting C h
  have hh := s.comm (i + 1)
  rw [dNext_eq s.hom (show (ComplexShape.up ℤ).Rel (i + 1) (i + 1 + 1) from rfl),
    prevD_eq s.hom (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl)] at hh
  have hy := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hh) y.val
  change y.val = (s.hom (i + 1 + 1) (i + 1)).hom
    ((C.cochain.d (i + 1) (i + 1 + 1)).hom y.val) + _ + (0 : C.cochain.X (i + 1)) at hy
  rw [show (C.cochain.d (i + 1) (i + 1 + 1)).hom y.val = 0 from y.property, map_zero,
    zero_add, add_zero] at hy
  exact hy.symm

private def projectCycle (i : ℤ) : C.cochain.X i →ₗ[R] cycles C i :=
  (LinearMap.id - ((contracting C h).hom (i + 1) i).hom ∘ₗ (C.cochain.d i (i + 1)).hom).codRestrict
    _ (by
      intro x
      change (C.cochain.d i (i + 1)).hom (x - _) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (section_cycle C h i ⟨_, square_zero C i x⟩).symm)

private lemma projectCycle_left (i : ℤ) (x : cycles C i) :
    projectCycle C h i x.val = x := by
  apply Subtype.ext
  change x.val - ((contracting C h).hom (i + 1) i).hom
    ((C.cochain.d i (i + 1)).hom x.val) = x.val
  rw [show (C.cochain.d i (i + 1)).hom x.val = 0 from x.property, map_zero, sub_zero]

/-- If a bounded complex of finite projectives over a commutative ring represents zero in the
derived category, its cycles form a bounded family of finite projectives. -/
def cycleFamily : Family R where
  X i := ModuleCat.of R (cycles C i)
  bounded := by
    obtain ⟨a, b, hz⟩ := C.bounded
    refine ⟨a, b, fun i hi => ?_⟩
    have := ModuleCat.isZero_iff_subsingleton.mp (hz i hi)
    exact ModuleCat.isZero_iff_subsingleton.mpr (inferInstanceAs (Subsingleton (cycles C i)))
  finite i := Module.Finite.of_surjective (projectCycle C h i)
    fun y => ⟨_, projectCycle_left C h i y⟩
  projective i := Module.Projective.of_split (cycles C i).subtype (projectCycle C h i)
    (LinearMap.ext (projectCycle_left C h i))

private def splitCycles (i : ℤ) : C.cochain.X i ≃ₗ[R] cycles C i × cycles C (i + 1) :=
  LinearEquiv.ofLinearMap
    ((projectCycle C h i).prod ((C.cochain.d i (i + 1)).hom.codRestrict _ (square_zero C i)))
    ((cycles C i).subtype.coprod (((contracting C h).hom (i + 1) i).hom.comp
      (cycles C (i + 1)).subtype)) (by
      apply LinearMap.ext
      rintro ⟨x, y⟩
      let s := ((contracting C h).hom (i + 1) i).hom
      let d := (C.cochain.d i (i + 1)).hom
      have hd : d (x.val + s y.val) = y.val := by
        rw [map_add, show d x.val = 0 from x.property, zero_add]
        exact section_cycle C h i y
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext hd)
      change x.val + s y.val - s (d (x.val + s y.val)) = x.val
      rw [hd, add_sub_cancel_right]) (by
      apply LinearMap.ext
      intro x
      exact sub_add_cancel _ _)

/-- If a bounded complex of finite projectives over a commutative ring represents zero
in the derived category, splitting on cycles gives a cochain isomorphism to the disk
complex of its cycle modules. -/
def diskIso : C.cochain ≅ (cycleFamily C h).disk.cochain :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (splitCycles C h i).toModuleIso) (by
    intro i j hij
    change i + 1 = j at hij
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (cycleFamily C h).disk.cochain.d i (i + 1) (splitCycles C h i x) =
      splitCycles C h (i + 1) (C.cochain.d i (i + 1) x)
    refine ((cycleFamily C h).d_apply i (splitCycles C h i x)).trans ?_
    exact Prod.ext (projectCycle_left C h (i + 1) ⟨_, square_zero C i x⟩).symm
      (Subtype.ext (square_zero C i x).symm))

end MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex
