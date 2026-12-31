/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.EtaleAtlasPairs

/-!
# Ordered tuples of lifts of an étale chart

An ordered tuple of positive length is represented by an iterated intersection. The legs
and their universal property give all reindexings and the action on the ring of sections
by permutations. The indexing convention is that level `n` has `n+1` legs.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
open scoped AlgebraicGeometry

universe u

variable {X : SourceSpace.{u}} (U : EtaleChart X)

/- The iterated fibre product of `n + 1` copies of `U`. -/
def tuple : ℕ → EtaleChart X
  | 0 => U
  | n + 1 => pair U (tuple n)

/- The `i`-th projection of the tuple chart. -/
def leg : ∀ n : ℕ, Fin (n + 1) → (tuple U n ⟶ U)
  | 0, _ => 𝟙 U
  | n + 1, i => Fin.cases (fst U (tuple U n)) (fun j => snd U (tuple U n) ≫ leg n j) i

/- The projection `0` of the tuple chart is the first projection of the fibre product. -/
@[simp]
theorem leg_zero (n : ℕ) : leg U (n + 1) 0 = fst U (tuple U n) := rfl

/- The projection `i + 1` is the second projection followed by the projection `i`. -/
@[simp]
theorem leg_succ (n : ℕ) (i : Fin (n + 1)) :
    leg U (n + 1) i.succ = snd U (tuple U n) ≫ leg U n i := rfl

variable {U} {W : EtaleChart X}

/- The map to the tuple chart given by its components. -/
def assemble : ∀ {n : ℕ}, (Fin (n + 1) → (W ⟶ U)) → (W ⟶ tuple U n)
  | 0, a => a 0
  | n + 1, a => pairing (a 0) (assemble (n := n) fun i => a i.succ)

/- The components of `assemble a` are the maps `a i`. -/
@[reassoc (attr := simp)]
theorem assemble_leg {n : ℕ} (a : Fin (n + 1) → (W ⟶ U)) (i : Fin (n + 1)) :
    assemble a ≫ leg U n i = a i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact Category.comp_id _
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [assemble, leg_zero, pairing_fst]
    | succ j => rw [assemble, leg_succ, pairing_snd_assoc, ih]

/- Maps of charts to a tuple chart are equal if their components are. -/
theorem tuple_ext {n : ℕ} {a b : W ⟶ tuple U n}
    (h : ∀ i, a ≫ leg U n i = b ≫ leg U n i) : a = b := by
  induction n with
  | zero => simpa only [tuple, leg, Category.comp_id] using h 0
  | succ n ih =>
    change W ⟶ pair U (tuple U n) at a b
    apply ChartHom.ext
    apply pair_ext
    · exact congrArg ChartHom.schemeMap (h 0)
    · have e : a ≫ snd U (tuple U n) = b ≫ snd U (tuple U n) := by
        apply ih
        intro i
        rw [Category.assoc, Category.assoc]
        exact h i.succ
      exact congrArg ChartHom.schemeMap e

variable (U) {m n l : ℕ}

/- The map of tuple charts that reindexes the entries by `f`. -/
def reindex (f : Fin (m + 1) → Fin (n + 1)) : tuple U n ⟶ tuple U m :=
  assemble fun i => leg U n (f i)

/- The component `i` of the reindexing map by `f` is the projection `f i`. -/
@[reassoc (attr := simp)]
theorem reindex_leg (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (m + 1)) :
    reindex U f ≫ leg U m i = leg U n (f i) := assemble_leg _ _

@[simp]
private theorem reindex_id (n : ℕ) : reindex U (id : Fin (n + 1) → _) = 𝟙 _ := by
  apply tuple_ext
  intro i
  rw [reindex_leg, Category.id_comp]
  rfl

private theorem reindex_comp (f : Fin (m + 1) → Fin (n + 1)) (g : Fin (l + 1) → Fin (m + 1)) :
    reindex U f ≫ reindex U g = reindex U (f ∘ g) := by
  apply tuple_ext
  intro i
  rw [Category.assoc, reindex_leg, reindex_leg, reindex_leg]
  rfl

/- The global functions on the tuple chart. -/
abbrev sections (n : ℕ) := Γ((tuple U n).scheme, ⊤)

/- The action of a permutation on the functions of the tuple chart. -/
def permute (σ : Equiv.Perm (Fin (n + 1))) : sections U n →+* sections U n :=
  (reindex U σ).schemeMap.appTop.hom

/- The identity permutation acts as the identity. -/
theorem permute_one (n : ℕ) : permute U (1 : Equiv.Perm (Fin (n + 1))) = RingHom.id _ := by
  change (reindex U (id : Fin (n + 1) → _)).schemeMap.appTop.hom = _
  rw [reindex_id]
  change (Scheme.Hom.appTop (𝟙 (tuple U n).scheme)).hom = _
  simp

/- A product of permutations acts as the composite of their actions. -/
theorem permute_mul (σ τ : Equiv.Perm (Fin (n + 1))) :
    permute U (σ * τ) = (permute U σ).comp (permute U τ) := by
  have h : (reindex U (σ * τ)).schemeMap = (reindex U σ).schemeMap ≫ (reindex U τ).schemeMap :=
    congrArg ChartHom.schemeMap (reindex_comp U σ τ).symm
  unfold permute
  rw [h, Scheme.Hom.comp_appTop]
  rfl

/- The action of the permutations on the functions of the tuple chart. -/
@[instance_reducible]
def permutationAction (n : ℕ) : MulSemiringAction (Equiv.Perm (Fin (n + 1))) (sections U n) where
  smul σ x := permute U σ x
  one_smul x := congrArg (fun f => f x) (permute_one U n)
  mul_smul σ τ x := congrArg (fun f => f x) (permute_mul U σ τ)
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

variable {D : ProperSpaceSituation.{u}} {T : FamilyTest D}

/- Over an affine base, the tuple charts of an affine chart are affine. -/
theorem tuple_affine [IsAffine T.scheme] (U : EtaleChart (familySpace D T)) [IsAffine U.scheme]
    (n : ℕ) : IsAffine (tuple U n).scheme := by
  induction n with
  | zero => exact ‹IsAffine U.scheme›
  | succ n ih => exact pair_affine U (tuple U n)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas
