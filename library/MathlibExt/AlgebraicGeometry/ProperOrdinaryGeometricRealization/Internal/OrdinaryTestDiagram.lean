/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGTestDiagram
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryTestGenerators

/-!
# Representable weights on an augmented frame

For the diagram of replacements, exactness on representable modules is verified after
postcomposition by the augmentation of the target. The augmentation of the source can be
cancelled because the original test complexes are K-injective.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Diagram
open CochainComplex CochainComplex.HomComplex

universe v u t
attribute [local instance] HasDerivedCategory.standard

variable {k : Type v} [CommRing k] {I : Type t} {W : DGCat k}
    {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {V B : EnrichedFunctor (Cochains k) W (CochainComplex A ℤ)} (r : I → W)
    (c : DGNatTrans V B) {n : ℤ}

/- `V.obj (r j)` is the weighted colimit of its tests. -/
abbrev repDiagram (V : EnrichedFunctor (Cochains k) W (CochainComplex A ℤ)) (j : I) :=
  (tests V r).repWeighted (dense V r) j

private theorem repDiagram_leg (i j : I) (a : DGHom k n (r i) (r j)) :
    (repDiagram r V j).leg i n (dgPostcompHom k (r i) (r j) n a) = V.dgMap n a := by
  unfold repDiagram tests
  apply action_eq
  · exact dense V r
  · exact fun Z => heq_of_eq (acts V Z a)

/- The chain map from `V.obj (r i)` to `B.obj (r i)` given by the closed morphism `c`. -/
def augmentation (i : I) : V.obj (r i) ⟶ B.obj (r i) :=
  (closedCochainCone (c.dgApp (r i)) ((mem_dgCycles k).1 (c.dgApp_mem_dgCycles (r i)))).1

private theorem augmentation_class (i : I) : homClass k (augmentation r c i) =
    DGExt.mk (c.dgApp (r i)) ((mem_dgCycles k).1 (c.dgApp_mem_dgCycles (r i))) := by
  unfold homClass
  congr 1
  exact Cocycle.cochain_ofHom_homOf_eq_coe (Cocycle.mk _ 1 (by omega)
    ((dgDifferential_linearHomComplex k 0 _).symm.trans
      ((mem_dgCycles k).1 (c.dgApp_mem_dgCycles (r i)))))

private theorem repDiagram_post (i j : I) (x : DGExt k n (r i) (r j)) :
    ((repDiagram r V j).legH i n (DGExt.map (dgYoneda k) x)).comp
      (homClass k (augmentation r c j)) (add_zero n) =
        pre k (augmentation r c i) n (B.obj (r j)) (DGExt.map B x) := by
  obtain ⟨a, ha, rfl⟩ := x.exists_rep
  rw [DGExt.map_mk, DGExt.map_mk, pre, DGExt.compLeft_apply, augmentation_class, augmentation_class,
    DGExt.mk_comp_mk]
  have e (b : DGHom k n (rep (r i)) (rep (r j))) (hb : dgDifferential k n b = 0) :
      (repDiagram r V j).legH i n (DGExt.mk b hb) = DGExt.mk ((repDiagram r V j).leg i n b)
        (by rw [(repDiagram r V j).d_leg i n b, hb]; exact (repDiagram r V j).leg_zero _ _) := rfl
  rw [e, DGExt.mk_comp_mk]
  congr 1
  rw [dgYoneda_dgMap, repDiagram_leg]
  exact c.dgComp_dgMap_dgApp a

/- The weighted colimit `repDiagram r V j` is exact, for K-injective `B.obj (r j)`. -/
theorem repDiagram_exact (j : I) [(B.obj (r j)).IsKInjective]
    (hq : ∀ i, QuasiIso (augmentation r c i)) (hb : ∀ i, QuasiIso (B.map (r i) (r j))) :
    (repDiagram r V j).Exact := by
  refine Weighted.exact_of_resolution (augmentation r c j) fun i n => ?_
  have hy : QuasiIso ((dgYoneda k).map (r i) (r j)) := by
    have := isIso_map_dgYoneda k (r i) (r j)
    infer_instance
  have h := bijective_map_of_quasiIso (dgYoneda k) _ _ hy n
  apply (Function.Bijective.of_comp_iff _ h).1
  have e := funext (repDiagram_post r c i j (n := n))
  refine (congrArg Function.Bijective e).mpr ?_
  exact (pre_bijective (k := k) (Y := B.obj (r j)) (augmentation r c i) n).comp
    (bijective_map_of_quasiIso B _ _ (hb i) n)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
