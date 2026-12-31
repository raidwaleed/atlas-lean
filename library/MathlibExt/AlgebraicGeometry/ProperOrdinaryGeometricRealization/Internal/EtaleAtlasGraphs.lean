/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.EtaleAtlasFibres

/-!
# The permutation graphs of the ordered chart

On the self-intersection of the chart of distinct lifts, the graphs of relabelling are
disjoint. Away from the next open of the filtration every point lies on one of these graphs.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
open scoped AlgebraicGeometry

universe u

variable {X : SourceSpace.{u}} (U : EtaleChart X) [IsAffine U.scheme] [IsAffine (pair U U).scheme]
    (n : ℕ)

/- The endomorphism of the ordered chart that permutes the entries by `σ`. -/
def relabel (σ : Equiv.Perm (Fin (n + 1))) : orderedChart U n ⟶ orderedChart U n :=
  order (entry U n ∘ σ) (fun _ _ p => (entries_injective U n p).comp σ.injective)

/- The entry `i` after relabelling by `σ` is the entry `σ i`. -/
@[reassoc]
theorem relabel_entry (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    relabel U n σ ≫ entry U n i = entry U n (σ i) := order_entry _ _ _

private theorem relabel_one : relabel U n 1 = 𝟙 _ := by
  apply order_ext
  intro i
  rw [relabel_entry, Category.id_comp]
  rfl

/- Relabelling by `σ * τ` is relabelling by `σ` followed by relabelling by `τ`. -/
theorem relabel_mul (σ τ : Equiv.Perm (Fin (n + 1))) :
    relabel U n (σ * τ) = relabel U n σ ≫ relabel U n τ := by
  apply order_ext
  intro i
  rw [relabel_entry, Category.assoc, relabel_entry, relabel_entry]
  rfl

omit [IsAffine U.scheme] [IsAffine (pair U U).scheme] in
/- Maps to a tuple chart are equal if their components are. -/
theorem leg_ext {Y : Scheme.{u}} (a b : Y ⟶ (tuple U n).scheme)
    (h : ∀ i, a ≫ (leg U n i).schemeMap = b ≫ (leg U n i).schemeMap) : a = b := by
  induction n with
  | zero =>
    have e : a ≫ 𝟙 _ = b ≫ 𝟙 _ := h 0
    rwa [Category.comp_id, Category.comp_id] at e
  | succ n ih =>
    apply pair_ext (U := U) (V := tuple U n) (h 0)
    apply ih
    intro i
    rw [Category.assoc, Category.assoc]
    exact h i.succ

private theorem entry_ext {Y : Scheme.{u}} (a b : Y ⟶ (orderedChart U n).scheme)
    (h : ∀ i, a ≫ (entry U n i).schemeMap = b ≫ (entry U n i).schemeMap) : a = b := by
  rw [← cancel_mono (locus U n).ι]
  apply leg_ext
  intro i
  rw [Category.assoc, Category.assoc]
  exact h i

variable {K : Type u} [Field K]

/- Permutations act freely on the field-valued points of the ordered chart. -/
theorem relabel_free (a : Spec (.of K) ⟶ (orderedChart U n).scheme) :
    Function.Injective (fun σ => a ≫ (relabel U n σ).schemeMap) := by
  intro σ τ e
  apply Equiv.ext
  intro i
  apply entries_injective U n a
  have h (ρ : Equiv.Perm (Fin (n + 1))) : (relabel U n ρ).schemeMap ≫ (entry U n i).schemeMap =
      (entry U n (ρ i)).schemeMap := congrArg ChartHom.schemeMap (relabel_entry U n ρ i)
  exact ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (h σ))).symm.trans
    ((congrArg (· ≫ (entry U n i).schemeMap) e).trans
      ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (h τ))))

/- Two points of the ordered chart over one point differ by a permutation, off the next level. -/
theorem relabel_exists (a b : Spec (.of K) ⟶ (orderedChart U n).scheme)
    (e : represented.map a ≫ (orderedChart U n).map = represented.map b ≫ (orderedChart U n).map)
    (hp : a default ∉ level U (n + 1) (orderedChart U n)) :
    ∃ σ, a ≫ (relabel U n σ).schemeMap = b := by
  obtain ⟨σ, hσ, -⟩ := enumerate a _ (entries_injective U n a)
    (fun i => by rw [Functor.map_comp, Category.assoc, (entry U n i).commutes]) hp _
    (entries_injective U n b) (fun i => by rw [Functor.map_comp, Category.assoc,
      (entry U n i).commutes, e])
  refine ⟨σ, entry_ext U n _ _ fun i => ?_⟩
  rw [Category.assoc, show (relabel U n σ).schemeMap ≫ (entry U n i).schemeMap =
    (entry U n (σ i)).schemeMap from congrArg ChartHom.schemeMap (relabel_entry U n σ i)]
  exact hσ i

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas
