/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Hyperproperties

/-!
# Finite observations of hyperproperties

A system is a set of infinite traces. Each observed finite prefix may come from a different
trace in the system. We use the prefix characterizations of hypersafety and hyperliveness
rather than the corresponding properties of individual traces.
-/

@[expose] public section

namespace ObservationClosure

open Cslib Cslib.Temporal

variable {S High Low : Type*}

/-- **Generalized noninterference.** The projections `high` and `low` give a trace's sequence
of high inputs and sequence of low events. Their types are arbitrary since only equality of
these sequences matters. A system belongs to this hyperproperty if for any two of its traces
it contains a trace combining the high inputs of the first with the low events of the second.

Source: [M. R. Clarkson and F. B. Schneider, *Hyperproperties* (§2.3)][clarkson2010hyperproperties]
(not read; unverified). -/
def gni (high : ωSequence S → High) (low : ωSequence S → Low) : Hyperproperty S :=
  {T | ∀ x ∈ T, ∀ y ∈ T, ∃ z ∈ T, high z = high x ∧ low z = low y}

private lemma hypersafety_isLowerSet {H : Hyperproperty S} (h : IsHypersafety H) :
    IsLowerSet H := by
  intro T U hUT hT
  by_contra hU
  obtain ⟨M, hM, hbad⟩ := isHypersafety_iff.mp h U hU
  refine hbad T ?_ hT
  intro u hu
  obtain ⟨t, ht, hp⟩ := hM u hu
  exact ⟨t, (ωLanguage.le_def _ _).mp hUT ht, hp⟩

private lemma rectangle_not_lower (high : ωSequence S → High) (low : ωSequence S → Low)
    (h : Bool → High) (l : Bool → Low) (hh : Function.Injective h) (hl : Function.Injective l)
    (cells : ∀ i j, ∃ x, high x = h i ∧ low x = l j) : ¬ IsLowerSet (gni high low) := by
  let t (i j : Bool) := (cells i j).choose
  have ht (i j : Bool) : high (t i j) = h i ∧ low (t i j) = l j := (cells i j).choose_spec
  let full : ωLanguage S := .ofSet {x | ∃ i j, x = t i j}
  let diag : ωLanguage S := .ofSet {x | ∃ i, x = t i i}
  have hfull : full ∈ gni high low := by
    rintro _ ⟨i, j, rfl⟩ _ ⟨p, q, rfl⟩
    exact ⟨t i q, ⟨i, q, rfl⟩, (ht i q).1.trans (ht i j).1.symm,
      (ht i q).2.trans (ht p q).2.symm⟩
  have hsub : diag ≤ full := by
    rw [ωLanguage.le_def]
    rintro _ ⟨i, rfl⟩
    exact ⟨i, i, rfl⟩
  -- A trace on the diagonal cannot have the first high view and the second low view.
  intro hclosed
  have hd := hclosed hsub hfull
  obtain ⟨x, ⟨i, rfl⟩, hx, hy⟩ :=
    hd (t false false) ⟨false, rfl⟩ (t true true) ⟨true, rfl⟩
  have hi := hh ((ht i i).1.symm.trans (hx.trans (ht false false).1))
  have hj := hl ((ht i i).2.symm.trans (hy.trans (ht true true).2))
  exact Bool.false_ne_true (hi.symm.trans hj)

/-- **Decomposition of hyperproperties.** Over a nonempty state type, every set of systems is
an intersection of a hypersafety property and a hyperliveness property. Hypersafety is closed
under taking subsets of systems, including the empty subset. If two distinct high-input
sequences and two distinct low-event sequences occur in all four combinations among the
infinite traces, generalized noninterference is neither subset-closed nor hypersafety.

Source: [M. R. Clarkson and F. B. Schneider, *Hyperproperties* (§§2.3, 2.5, 2.6, 3–5,
Theorems 1 and 5)][clarkson2010hyperproperties] (not read; unverified). -/
theorem safety_liveness_and_rectangle (S : Type*) [Nonempty S] :
    (∀ H : Hyperproperty S, (∃ P L, IsHypersafety P ∧ IsHyperliveness L ∧ H = P ∩ L) ∧
      (IsHypersafety H → IsLowerSet H)) ∧
    ∀ {High Low : Type*} (high : ωSequence S → High) (low : ωSequence S → Low)
      (h : Bool → High) (l : Bool → Low), Function.Injective h → Function.Injective l →
      (∀ i j, ∃ x, high x = h i ∧ low x = l j) →
      ¬ IsLowerSet (gni high low) ∧ ¬ IsHypersafety (gni high low) := by
  constructor
  · intro H
    let sees (T : ωLanguage S) (M : Finset (List S)) :=
      ∀ u ∈ M, ∃ t ∈ T, ωSequence.take u.length t = u
    let P : Hyperproperty S := {T | ∀ M, sees T M → ∃ U ∈ H, sees U M}
    have hsub : H ⊆ P := fun T hT _ hm => ⟨T, hT, hm⟩
    refine ⟨⟨P, H ∪ Pᶜ, isHypersafety_iff.mpr ?_, isHyperliveness_iff.mpr ?_, ?_⟩,
      hypersafety_isLowerSet⟩
    · intro T hT
      change ¬ ∀ M, sees T M → ∃ U ∈ H, sees U M at hT
      obtain ⟨M, hM⟩ := not_forall.mp hT
      obtain ⟨ht, hn⟩ := not_imp.mp hM
      exact ⟨M, ht, fun U hu hU => hn (hU M hu)⟩
    · intro M
      obtain ⟨s⟩ := ‹Nonempty S›
      have ht : sees ⊤ M := by
        intro u _
        refine ⟨u ++ω ωSequence.const s, ωLanguage.mem_top _, ?_⟩
        rw [ωSequence.take_append_of_le_length _ _ _ le_rfl, List.take_length]
      by_cases hp : (⊤ : ωLanguage S) ∈ P
      · obtain ⟨U, hU, hu⟩ := hp M ht
        exact ⟨U, Or.inl hU, hu⟩
      · exact ⟨⊤, Or.inr hp, ht⟩
    · rw [Set.inter_union_distrib_left, Set.inter_eq_self_of_subset_right hsub,
        Set.inter_compl_self, Set.union_empty]
  · intro High Low high low h l hh hl cells
    have hn := rectangle_not_lower high low h l hh hl cells
    exact ⟨hn, fun hs => hn (hypersafety_isLowerSet hs)⟩

end ObservationClosure
