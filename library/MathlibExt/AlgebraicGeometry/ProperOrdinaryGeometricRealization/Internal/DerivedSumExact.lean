/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution

/-!
# Quasi-isomorphisms and direct sums of complexes

When the discrete colimit is exact, direct sums of quasi-isomorphisms are quasi-isomorphisms.
This condition can be tested after applying a conservative family of exact functors preserving
these sums, even if the functors take values in different categories.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DerivedSum

open _root_.CategoryTheory _root_.CategoryTheory.Limits HomologicalComplex

universe u v t

variable {A : Type u} [Category.{v} A] [Abelian A]

section Discrete

variable {I : Type t} [HasColimitsOfShape (Discrete I) A]
    {V W : I → CochainComplex A ℤ}

/- Coproducts of quasi-isomorphisms indexed by `I` are quasi-isomorphisms. -/
def ExactSums (A : Type u) [Category.{v} A] [Abelian A] (I : Type t)
    [HasColimitsOfShape (Discrete I) A] : Prop :=
  ∀ ⦃V W : I → CochainComplex A ℤ⦄ (f : ∀ i, V i ⟶ W i),
    (∀ i, QuasiIso (f i)) → QuasiIso (Limits.Sigma.map f)

/- If coproducts indexed by `I` are exact, `ExactSums A I` holds. -/
theorem of_exact [HasExactColimitsOfShape (Discrete I) A] : ExactSums A I :=
  fun V W f h => CochainComplex.quasiIso_sigmaMap A V W f h

variable {B : Type*} [Category* B] [Abelian B] [HasColimitsOfShape (Discrete I) B]
    (L : A ⥤ B) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesColimitsOfShape (Discrete I) L]

/- The functor `L` sends a coproduct of quasi-isomorphisms to a quasi-isomorphism. -/
theorem mapped (hb : ExactSums B I) (f : ∀ i, V i ⟶ W i) (hf : ∀ i, QuasiIso (f i)) :
    QuasiIso ((L.mapHomologicalComplex (.up ℤ)).map (Limits.Sigma.map f)) := by
  let H := L.mapHomologicalComplex (.up ℤ)
  have hH : PreservesColimitsOfShape (Discrete I) H :=
    HomologicalComplex.preservesColimitsOfShape_of_eval H (fun n =>
      inferInstanceAs (PreservesColimitsOfShape (Discrete I) (eval A (.up ℤ) n ⋙ L)))
  let a (i : I) := H.map (f i)
  have hq : QuasiIso (Limits.Sigma.map a) := hb a fun i =>
    HomologicalComplex.quasiIso_map_of_preservesHomology (f i) L
  have e : sigmaComparison H V ≫ H.map (Limits.Sigma.map f) = Limits.Sigma.map a ≫
    sigmaComparison H W := by
    apply Sigma.hom_ext
    intro i
    rw [ι_comp_sigmaComparison_assoc, ← H.map_comp, Sigma.ι_map,
      Sigma.ι_map_assoc, ι_comp_sigmaComparison, H.map_comp]
  change QuasiIso (H.map (Limits.Sigma.map f))
  rw [← quasiIso_iff_comp_left (sigmaComparison H V), e]
  infer_instance

end Discrete

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DerivedSum
