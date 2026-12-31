/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BrauerEvaluation
import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.CechComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Exactness of the represented free Čech complex

At each test scheme choose one vertex per nonempty fiber. Prepending it
contracts the augmented chains in all nonnegative degrees. The choices
need not be natural, since presheaf exactness is detected objectwise.
Only surjectivity onto the augmentation target requires the étale topology.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicTopology MathlibExt.AlgebraicGeometry.ProEtaleVanishing

namespace AlgebraicGeometry.BrauerEvaluation

set_option backward.isDefEq.respectTransparency false

private abbrev gen {T X : Scheme.{0}} (x : T ⟶ X) :=
  FreeAbelianGroup.of (ULift.up.{1} x)

/-- For a small scheme `X` and a big étale sheaf of abelian groups in universe one,
evaluation on the lifted identity gives the additive equivalence from maps out of
the represented free sheaf to sections over `X`, by `uliftYonedaEquiv` and the two
adjunctions. -/
public def representedFreeEquiv (X : Scheme.{0}) (F : EtaleAb) :
    (representedFreeSheaf.obj X ⟶ F) ≃+ F.obj.obj (op X) :=
  let e := ((sheafificationAdjunction _ _).homEquiv (freeRepresentablePresheaf X) F).trans
    (((AddCommGrpCat.adj.whiskerRight Scheme.{0}ᵒᵖ).homEquiv
      (liftedRepresentable X) F.obj).trans uliftYonedaEquiv.{1})
  { e with
    map_add' := by
      intro a b
      let d := (sheafificationAdjunction _ _).homAddEquiv (freeRepresentablePresheaf X) F
      change ((d (a + b)).app (op X)).hom (gen (𝟙 X)) = _
      rw [map_add]
      rfl }

/-- Under `representedFreeEquiv`, precomposition by the free sheaf map of a morphism
of small schemes is restriction of sections of the big étale sheaf `F`, by
`uliftYonedaEquiv_naturality` and naturality of the adjunctions. -/
public lemma representedFreeEquiv_map {X Y : Scheme.{0}} {F : EtaleAb} (p : X ⟶ Y)
    (a : representedFreeSheaf.obj Y ⟶ F) :
    representedFreeEquiv X F (representedFreeSheaf.map p ≫ a) =
      F.obj.map p.op (representedFreeEquiv Y F a) :=
  freeSheafHomEquiv_naturality.{1} Scheme.etaleTopology p F a

/-- The image under `representedFreeEquiv` of the map defined by a unit on a small
scheme is its section of the associated big étale multiplicative sheaf, by
`AddEquiv.eq_symm_apply` for the evaluation equivalence. -/
public lemma representedFreeEquiv_unitSectionMap (X : Scheme.{0})
    (s : unitsPresheaf.obj (op X)) :
    representedFreeEquiv X gmSheaf (unitSectionMap X s) = unitSection X s := by
  exact (AddEquiv.eq_symm_apply (representedFreeEquiv X gmSheaf)).mp rfl

variable {K : Type} [Field K] (P : GaloisCechChart K)

private lemma cover_mem :
    Presieve.singleton (galoisCover P).hom ∈ Scheme.etalePrecoverage (galoisCover P).right := by
  apply (Scheme.singleton_mem_precoverage_iff _ _).mpr
  refine ⟨?_, P.etale⟩
  intro y
  exact ⟨(default : PrimeSpectrum P.E), Subsingleton.elim (α := PrimeSpectrum K) _ _⟩

private lemma quasiIso_augmentation :
    QuasiIso (AlternatingFaceMapComplex.ε.app (augmentedFreeCech P)) := by
  have h := cechAug_exactAt.{1} Scheme.etaleTopology (galoisCover P).hom
    (Precoverage.generate_mem_toGrothendieck (cover_mem P))
  refine ⟨fun i => ?_⟩
  cases i with
  | zero =>
    have h0 := ((HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp)).mp (h 0)).epi_f
      (by simp)
    have h1 := (HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)).mp (h 1)
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ (by simp)
      (by simp) (by simp)]
    exact ⟨h1, h0⟩
  | succ n =>
    rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
      HomologicalComplex.exactAt_iff' _ (n + 2) _ n (by simp) (by simp)]
    exact (HomologicalComplex.exactAt_iff' _ (n + 3) _ (n + 1) (by simp) (by simp)).mp (h (n + 2))

/-- For every finite Galois chart of a field the canonical augmentation from the
represented free Čech complex on the big étale site, extended by `n ↦ -n`, is a
quasi-isomorphism. -/
public theorem geometricCechAugmentation_quasiIso :
    QuasiIso (geometricCechAugmentation P) := by
  have := quasiIso_augmentation P
  unfold geometricCechAugmentation
  infer_instance

end AlgebraicGeometry.BrauerEvaluation
