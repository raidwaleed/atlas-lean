/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.Data.Finset.Functor
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Finitary functors on sets

The support condition below concerns individual elements. The supporting finite subset need
not be unique or minimal. The powerset functors act by direct image.
-/

@[expose] public section

universe u

namespace CategoryTheory

open Limits

/-- A set endofunctor is finitary if each element of `T.obj X` comes from `T.obj S` under
the inclusion of some finite subset `S` of `X`.

Source: L. Schröder, "Expressivity of coalgebraic modal logic: the limits and beyond", in
*Foundations of Software Science and Computation Structures (FoSSaCS 2005)*, LNCS 3441,
Springer, 2005, 440–454,
[doi:10.1007/978-3-540-31982-5_28](https://doi.org/10.1007/978-3-540-31982-5_28):
Definition 4 (not read; unverified), for the notion of an accessible functor. -/
def Functor.IsFinitaryOnSets (T : Type u ⥤ Type u) : Prop :=
  ∀ (X : Type u) (t : T.obj X), ∃ S : Set X, S.Finite ∧
    ∃ y : T.obj S, T.map (TypeCat.ofHom (Subtype.val : S → X)) y = t

/-- The subfunctor of probability mass functions with finite support, with pushforward
along arbitrary functions. The ambient type need not be finite. -/
noncomputable def finiteDistributions : Subfunctor (ofTypeFunctor PMF.{u}) where
  obj X := {p : PMF X | p.support.Finite}
  map {X Y} f p hp := by
    change PMF X at p
    change p.support.Finite at hp
    change (p.map f.hom).support.Finite
    rw [PMF.support_map]
    exact hp.image _

private theorem distributions_finitary : finiteDistributions.{u}.toFunctor.IsFinitaryOnSets := by
  rintro X ⟨p, hp⟩
  change PMF X at p
  change p.support.Finite at hp
  let q : PMF p.support := p.bindOnSupport fun x hx => PMF.pure ⟨x, hx⟩
  have : Finite p.support := hp
  refine ⟨p.support, hp, ⟨q, Set.toFinite _⟩, Subtype.ext ?_⟩
  change q.map Subtype.val = p
  unfold q PMF.map
  rw [← PMF.bindOnSupport_eq_bind, PMF.bindOnSupport_bindOnSupport]
  simp only [PMF.pure_bindOnSupport, Function.comp_apply, PMF.bindOnSupport_pure]

open Classical in
/-- **Finitary functors on sets.** Preservation of colimits indexed by nonempty directed
partial orders implies the finite-subset condition. Both the finite powerset functor and
the functor of finitely supported probability distributions satisfy it. The full powerset
functor does not: on any infinite type, no finite subset can support the universal set.

The colimit used here is `HasCardinalLT.Set.isColimitCocone` at `Cardinal.aleph0`. -/
theorem finite_subobject_witness :
    (∀ T : Type u ⥤ Type u,
      (∀ (J : Type u) [PartialOrder J] [Nonempty J] [IsDirectedOrder J],
        PreservesColimitsOfShape J T) → T.IsFinitaryOnSets) ∧
    (ofTypeFunctor Finset.{u}).IsFinitaryOnSets ∧
    finiteDistributions.{u}.toFunctor.IsFinitaryOnSets ∧
    ¬(ofTypeFunctor Set.{u}).IsFinitaryOnSets ∧
    ∀ (X : Type u) [Infinite X] (S : Set X), S.Finite →
      ∀ A : Set S, (Subtype.val : S → X) '' A ≠ Set.univ := by
  have misses (X : Type u) [Infinite X] (S : Set X) (hS : S.Finite) (A : Set S) :
      (Subtype.val : S → X) '' A ≠ Set.univ := by
    intro h
    exact Set.infinite_univ (h ▸ hS.subset (Subtype.coe_image_subset S A))
  refine ⟨?_, ?_, distributions_finitary, ?_, misses⟩
  · intro T hT X t
    let J := HasCardinalLT.Set X Cardinal.aleph0.{u}
    have : IsFiltered J := HasCardinalLT.Set.isFiltered_of_aleph0_le X _ le_rfl
    have : Nonempty J := IsFiltered.nonempty
    have : IsDirectedOrder J := IsFiltered.isDirectedOrder J
    have : PreservesColimitsOfShape J T := hT J
    have hc := HasCardinalLT.Set.isColimitCocone X Cardinal.aleph0.{u} le_rfl
    obtain ⟨S, y, hy⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves T hc) t
    exact ⟨S.val, (hasCardinalLT_aleph0_iff _).mp S.property, y, hy⟩
  · intro X s
    change Finset X at s
    exact ⟨s, s.finite_toSet, s.attach, Finset.attach_image_val⟩
  · intro h
    obtain ⟨S, hS, A, hA⟩ := h (ULift.{u} ℕ) Set.univ
    exact misses _ S hS A hA

end CategoryTheory
