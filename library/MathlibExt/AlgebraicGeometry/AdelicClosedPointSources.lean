/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicClosedCycleHeights
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import MathlibExt.AlgebraicGeometry.NisnevichResidueFieldModels

/-!
# Residue fields of closed points in adelic cycles

The structure map on the spectrum of a closed point's residue field comes from evaluating
base scalars at that point. This gives the scalar action used by the degree of a cycle.
-/

namespace WantedExt.AlgebraicGeometry.AdelicClosedCycleHeights

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdelicClosedCycleHeights

attribute [local instance] residueAlgebra

/-- For a scheme locally of finite type over a field, take the canonical closed immersion
from each closed point's residue field, with its finite extension of the base field. -/
public noncomputable def closedPointSources (K : Type) [Field K] (X : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] : ClosedPointSources X where
  point p := by
    have hi := isClosed_singleton_iff_isClosedImmersion.mp p.property
    have ev : (X.left.fromSpecResidueField p.val).appTop =
        X.left.Γevaluation p.val ≫ (Scheme.ΓSpecIso (X.left.residueField p.val)).inv := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      exact Scheme.fromSpecResidueField_appLE p.val (V := ⊤) trivial le_top
    have w : X.left.fromSpecResidueField p.val ≫ X.hom =
        Spec.map (CommRingCat.ofHom (residueScalars X p)) := by
      apply ext_of_isAffine
      rw [Scheme.Hom.comp_appTop, ev, ← cancel_epi (Scheme.ΓSpecIso (.of K)).inv,
        ← Scheme.ΓSpecIso_inv_naturality]
      change _ = ((Scheme.ΓSpecIso (.of K)).inv ≫ X.hom.appTop ≫ X.left.Γevaluation p.val) ≫ _
      simp only [Category.assoc]
      rfl
    have hf : IsFinite (X.left.fromSpecResidueField p.val ≫ X.hom) :=
      isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
    rw [w, IsFinite.SpecMap_iff] at hf
    letI : FiniteDimensional K (X.left.residueField p.val) := hf
    exact { point := { map := Over.homMk _ w, closed := hi }, normalized := rfl }

end WantedExt.AlgebraicGeometry.AdelicClosedCycleHeights
