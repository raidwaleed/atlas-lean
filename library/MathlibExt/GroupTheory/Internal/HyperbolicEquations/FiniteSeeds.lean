/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.TreeAssembly

/-!
# Finite sets of vertices supporting a relative generating family
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set MulAction

namespace MathlibExt.GroupTheory.Shortening.Internal

open Approx

variable {G X : Type*} [Group G] {A : Subgroup G} [MulAction A X]

private theorem finite_marks (o : X) {S : Set G} (hs : S.Finite) (hle : S ⊆ A) :
    ∃ K : Set X, K.Finite ∧ ∀ L : Subgroup A, (∀ a : A, a • o ∈ K → a ∈ L) →
      S ⊆ L.map A.subtype := by
  let r (x : S) := (⟨x.val, hle x.property⟩ : A)
  have : Finite S := hs.to_subtype
  refine ⟨range (fun x => r x • o), finite_range _, fun L hL x hx => ?_⟩
  exact ⟨r ⟨x, hx⟩, hL _ (mem_range_self (⟨x, hx⟩ : S)), rfl⟩

private theorem abelian_marks (hd : Detects G) (hc : Captures A X) (o : X)
    (E : Subgroup G) (he : Approx.IsAbelian E) (ha : E ≤ A) :
    ∃ K : Set X, K.Finite ∧ ∀ L : Subgroup A, (∀ a : A, a • o ∈ K → a ∈ L) →
      (∀ x ∈ K, stabilizer A x ≤ L) → E ≤ L.map A.subtype := by
  by_cases hf : E.FG
  · obtain ⟨S, hs, hfin⟩ := (Subgroup.fg_iff _).mp hf
    have hS : S ⊆ A := Subgroup.subset_closure.trans (hs.symm ▸ ha)
    obtain ⟨K, hK, hk⟩ := finite_marks o hfin hS
    exact ⟨K, hK, fun L hL _ => hs ▸ ((Subgroup.closure_le _).mpr (hk L hL))⟩
  obtain ⟨x, D, hD, hx, S, hfin, hs⟩ := hc E (hd E he hf) ha
  have hS : S ⊆ A := by
    have ht : Subgroup.closure (S ∪ (D : Set G)) ≤ A := hs.le.trans ha
    exact subset_union_left.trans (Subgroup.subset_closure.trans ht)
  obtain ⟨K, hK, hk⟩ := finite_marks o hfin hS
  refine ⟨insert x K, hK.insert _, fun L hL hfix => ?_⟩
  rw [← hs, Subgroup.closure_le]
  exact union_subset (hk L (fun a hm => hL a (mem_insert_of_mem _ hm)))
    (hx.trans (Subgroup.map_mono (hfix x (mem_insert _ _))))

-- A finite set of orbit points and vertex stabilizers detects generation in a capturing action.
theorem finite_seeds (hd : Detects G) (hc : Captures A X) (hA : RelativeFG A) (o : X) :
    ∃ K : Set X, K.Finite ∧ ∀ L : Subgroup A, (∀ a : A, a • o ∈ K → a ∈ L) →
      (∀ x ∈ K, stabilizer A x ≤ L) → L = ⊤ := by
  obtain ⟨S, D, hs, hf, ha, hgen⟩ := hA
  have hS : Subgroup.closure S ≤ A := le_sup_left.trans hgen.le
  have hD : ∀ E ∈ D, E ≤ A := fun _ he => (le_sup_of_le_right (le_sSup he)).trans hgen.le
  obtain ⟨K, hK, hk⟩ := finite_marks o hs (Subgroup.subset_closure.trans hS)
  have : Finite D := hf.to_subtype
  choose R hr hR using fun E : D => abelian_marks hd hc o E (ha _ E.property) (hD _ E.property)
  refine ⟨K ∪ ⋃ E, R E, hK.union (finite_iUnion hr), fun L hL hfix => ?_⟩
  have hle : A ≤ L.map A.subtype := by
    apply hgen.ge.trans
    refine sup_le ((Subgroup.closure_le _).mpr (hk L fun x hx => hL x (Or.inl hx)))
      (sSup_le fun E he => ?_)
    exact hR ⟨E, he⟩ L (fun x hx => hL x (Or.inr (mem_iUnion.mpr ⟨⟨E, he⟩, hx⟩)))
      (fun x hx => hfix x (Or.inr (mem_iUnion.mpr ⟨⟨E, he⟩, hx⟩)))
  apply top_unique
  intro g _
  obtain ⟨g', hg', he⟩ := hle g.property
  exact (show g' = g from A.subtype_injective he) ▸ hg'

end MathlibExt.GroupTheory.Shortening.Internal
