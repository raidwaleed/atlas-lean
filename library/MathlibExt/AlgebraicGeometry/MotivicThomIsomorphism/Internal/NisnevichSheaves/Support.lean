/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.SmashAssoc

/-!
# Empty schemes

The empty sieve covers an empty smooth scheme (`empty_cover`). So the reduced complexes of `W ∧ X₊`
and of `W ∧ Th(G)` are zero if `X` is empty (`empty_base_complex`, `empty_thom_complex`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels NisnevichTransferModels MotivicBundleModels
open PointedMotivicModels PointedMotivicQuotients MotivicCohomologyProducts
open ReducedMotivicCohomologyModels EffectiveMotivicComplexModels MotivicRealizationComparisons

variable {k : Type} [Field k]

/- The induced Nisnevich topology covers the empty scheme by the empty sieve. -/
theorem empty_cover (U : SmoothScheme k) [IsEmpty U.scheme.left] :
    ⊥ ∈ nisnevichTopology U := by
  apply Sheaf.mem_finestTopology_of_forall_isSheafFor
  rintro _ ⟨L, rfl⟩ Y f
  have : IsEmpty Y.scheme.left := Function.isEmpty f.left
  have he : ⊥ ∈ MathlibExt.NisSource.AlgebraicGeometry.Scheme.nisnevichTopology Y.scheme.left :=
    MathlibExt.NisSource.AlgebraicGeometry.Scheme.zariskiTopology_le_nisnevichTopology _
      (Scheme.bot_mem_grothendieckTopology Y.scheme.left)
  have h := Types.isTerminalEquivUnique _ (L.isTerminalOfBotCover _ he)
  intro x _
  refine ⟨h.default, ?_, ?_⟩
  · intro Z g hg; exact False.elim hg
  · intro y _; exact h.uniq y

private theorem empty_values (L : NisModules (k := k)) (U : SmoothScheme k)
    [IsEmpty U.scheme.left] :
    Subsingleton (L.obj.obj (op U)) := by
  apply ModuleCat.isZero_iff_subsingleton.mp
  apply (IsZero.iff_id_eq_zero _).2
  exact (L.isTerminalOfBotCover U (empty_cover U)).hom_ext _ _

variable [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (Q : PointedSimplicialModuleFunctor k) (F : ReducedFreeNisSystem k)
  (J : ReducedFreeAdjunction F Q) (W : PointedSpaces (k := k))

include J in
private theorem supported_at_empty (Y : PointedSpaces (k := k))
    (hy : ∀ n U (y : vals n U Y), y ≠ pt n U Y → IsEmpty U.unop.scheme.left) :
    IsZero ((reducedComplexFunctor F).obj (smash W Y)) := by
  let L := (reducedSimplicialFunctor F).obj (smash W Y)
  have hz : IsZero L := by
    apply (IsZero.iff_id_eq_zero _).2
    apply (J.adjunction.homEquiv _ _).injective
    apply smash_ext
    intro n U x y
    by_cases h : y = pt n U Y
    · rw [h, smash_right_pt]
      exact (at_base _ _ _ _).trans (at_base _ _ _ _).symm
    · have := hy n U y h
      have hh (a b : vals n U (Q.functor.obj L)) : a = b := by
        have ab := (empty_values (L.obj n) U.unop).elim
          ((((Q.underlyingIso.app L).hom.app U).app n) a)
          ((((Q.underlyingIso.app L).hom.app U).app n) b)
        exact (ConcreteCategory.bijective_of_isIso (((Q.underlyingIso.app L).hom.app U).app n)).1 ab
      exact hh _ _
  let e := Abelian.DoldKan.equivalence (A := NisModules (k := k))
  have h0 : IsZero (e.functor.obj L) := by
    apply (IsZero.iff_id_eq_zero _).2
    obtain ⟨f, hf⟩ := e.functor.map_surjective (0 : e.functor.obj L ⟶ e.functor.obj L)
    rw [← hf, hz.eq_of_src f (𝟙 L), e.functor.map_id]
  exact (negativeEmbedding.extendFunctor (NisModules (k := k))).map_isZero h0

include J in
theorem empty_base_complex (X : SmoothScheme k) [IsEmpty X.scheme.left] :
    IsZero ((reducedComplexFunctor F).obj (smash W (representedPointed X))) := by
  apply supported_at_empty Q F J
  intro n U y hy
  obtain ⟨f, _⟩ := section_nonbase n U hy
  exact Function.isEmpty f.left

include J in
theorem empty_thom_complex {X : SmoothScheme k} [IsEmpty X.scheme.left]
    {M : X.scheme.left.Modules} {d : ℕ} (G : BundleGeometry X M d) :
    IsZero ((reducedComplexFunctor F).obj (smash W G.thom)) := by
  apply supported_at_empty Q F J
  intro n U y hy
  obtain ⟨f, _⟩ := fiber_nonbase n U G.complementInclusion hy
  exact Function.isEmpty (f ≫ G.projection).left

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
