/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.ScheduleChoiceContracts
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union

@[expose] public section

/-!
# Choice from finite menus

A `Rule` chooses a nonempty subset of every nonempty finite menu. It uses the finite-menu
API of `Contracts.ChoiceFn`: `Substitutes` is Chernoff contraction and `IRC` is outcast.
Path independence is equivalent to these two conditions together. Menus may overlap, and
different alternatives may be chosen at the same time.

## References

* [Plott, C. R. (1973). Path independence, rationality, and social choice.
  Econometrica 41, 1075.](https://doi.org/10.2307/1914037) (not read; unverified)
* [Aizerman, M. A. and Malishevski, A. V. (1981). General theory of best variants choice:
  some aspects. IEEE Transactions on Automatic Control 26,
  1030-1040.](https://doi.org/10.1109/tac.1981.1102777) (not read; unverified)
-/

namespace Domains.Economics.MenuChoice

open Finset MathlibExt.GameTheory.Matching

/-- A set-valued choice on finite menus. Unlike a general `Contracts.ChoiceFn`, it always
chooses at least one alternative from a nonempty menu. The subset condition forces the
choice from the empty menu to be empty. -/
structure Rule (X : Type*) [DecidableEq X] extends Contracts.ChoiceFn X where
  /-- Every nonempty menu has a winner. -/
  selects : ∀ A, A.Nonempty → (choose A).Nonempty

namespace Rule

variable {X : Type*} [DecidableEq X] (C : Rule X)

/-- The empty menu has no winner, by `Contracts.ChoiceFn.choose_subset`. -/
@[simp] theorem choose_empty : C.choose ∅ = ∅ := subset_empty.mp (C.choose_subset ∅)

/-- A singleton menu must return its one alternative, by `Finset.subset_singleton_iff`. -/
@[simp] theorem choose_singleton (x : X) : C.choose {x} = {x} :=
  (subset_singleton_iff.mp (C.choose_subset {x})).resolve_left
    (C.selects _ (singleton_nonempty x)).ne_empty

/-- Extend a choice defined only on nonempty menus by assigning the empty menu to itself. -/
def ofNonempty (f : ∀ A : Finset X, A.Nonempty → {B : Finset X // B.Nonempty ∧ B ⊆ A}) :
    Rule X where
  choose A := if h : A.Nonempty then (f A h).val else ∅
  choose_subset A := by
    split
    · exact (f A ‹_›).property.2
    · exact empty_subset _
  selects A h := by
    rw [dite_eq_left h]
    exact (f A h).property.1

/-- The extension `ofNonempty` agrees with the given choice on each nonempty menu. -/
@[simp] theorem choose_ofNonempty
    (f : ∀ A : Finset X, A.Nonempty → {B : Finset X // B.Nonempty ∧ B ⊆ A})
    {A : Finset X} (h : A.Nonempty) : (ofNonempty f).choose A = (f A h).val :=
  dite_eq_left h

/-- **Path independence.** Choosing from a union has the same result as choosing from the
union of the two choices. -/
def PathIndependent : Prop :=
  ∀ A B, C.choose (A ∪ B) = C.choose (C.choose A ∪ C.choose B)

/-- Testing path independence on nonempty menus suffices, even with the empty menu allowed. -/
theorem pathIndependent_iff_nonempty :
    C.PathIndependent ↔ ∀ A B, A.Nonempty → B.Nonempty →
      C.choose (A ∪ B) = C.choose (C.choose A ∪ C.choose B) := by
  refine ⟨fun h A B _ _ => h A B, fun h => ?_⟩
  have idem (A : Finset X) : C.choose A = C.choose (C.choose A) := by
    by_cases hA : A = ∅
    · simp [hA]
    · have ha := nonempty_of_ne_empty hA
      simpa only [union_self] using h A A ha ha
  intro A B
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simpa using idem B
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simpa using idem A
  exact h A B hA hB

/-- `Contracts.ChoiceFn.Substitutes` can be tested on nonempty finite menus alone. -/
theorem substitutes_iff_nonempty :
    C.Substitutes ↔ ∀ S T, S.Nonempty → T.Nonempty → S ⊆ T → C.choose T ∩ S ⊆ C.choose S := by
  refine ⟨fun h S T _ _ => h S T, fun h S T hST => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  exact h S T hS (hS.mono hST) hST

/-- `Contracts.ChoiceFn.IRC` can be tested on nonempty finite menus alone. -/
theorem irc_iff_nonempty :
    C.IRC ↔ ∀ S T, S.Nonempty → T.Nonempty → C.choose T ⊆ S → S ⊆ T → C.choose S = C.choose T := by
  refine ⟨fun h S T _ _ => h S T, fun h S T hTS hST => ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [subset_empty.mp hST]
  exact h S T ((C.selects T hT).mono hTS) hT hTS hST

variable {C}

/-- For a path-independent choice, choosing again among the winners changes nothing. -/
theorem PathIndependent.choose_choose (h : C.PathIndependent) (A : Finset X) :
    C.choose (C.choose A) = C.choose A := by
  simpa only [union_self] using (h A A).symm

/-- **Chernoff contraction.** Under path independence, a winner that remains available
when the menu shrinks is still chosen. -/
theorem PathIndependent.substitutes (h : C.PathIndependent) : C.Substitutes := by
  intro S T hST x hx
  obtain ⟨hwin, hxS⟩ := mem_inter.mp hx
  have he := h S (T \ S)
  rw [union_sdiff_of_subset hST] at he
  rw [he] at hwin
  exact (mem_union.mp (C.choose_subset _ hwin)).resolve_right fun hx' =>
    (mem_sdiff.mp (C.choose_subset _ hx')).2 hxS

/-- **Outcast.** Under path independence, removing only unchosen alternatives leaves
the entire choice unchanged. -/
theorem PathIndependent.irc (h : C.PathIndependent) : C.IRC := by
  intro S T hTS hST
  have hsub : C.choose T ⊆ C.choose S := by
    simpa only [inter_eq_left.mpr hTS] using h.substitutes S T hST
  have he := h S T
  rw [union_eq_right.mpr hST, union_eq_left.mpr hsub, h.choose_choose] at he
  exact he.symm

/-- **Plott's characterization.** On finite menus, path independence is equivalent to
Chernoff contraction and outcast together. The converse uses `ScheduleChoice.ofContracts`
and `ScheduleChoice.Choice.stationary` for each of the two menus. -/
theorem pathIndependent_iff_substitutes_and_irc (C : Rule X) :
    C.PathIndependent ↔ C.Substitutes ∧ C.IRC := by
  refine ⟨fun h => ⟨h.substitutes, h.irc⟩, ?_⟩
  rintro ⟨hs, ho⟩ A B
  have step (S T : Finset X) : C.choose (S ∪ T) = C.choose (C.choose S ∪ T) :=
    (ScheduleChoice.ofContracts C.toChoiceFn ho hs).stationary S T
  rw [step A B, union_comm, step B, union_comm]

/-- **Path independence on nonempty finite menus.** For a nonempty set of alternatives,
choosing from a union agrees with choosing from the two sets of winners exactly when
Chernoff contraction and outcast both hold on nonempty menus. Nonemptiness of the alternative
set describes the choice problem but is not needed by `pathIndependent_iff_substitutes_and_irc`.
The restrictions use `pathIndependent_iff_nonempty`, `substitutes_iff_nonempty` and
`irc_iff_nonempty`. -/
theorem plott_path_independence [_hX : Nonempty X] (C : Rule X) :
    (∀ A B : Finset X, A.Nonempty → B.Nonempty →
      C.choose (A ∪ B) = C.choose (C.choose A ∪ C.choose B)) ↔
    (∀ S T : Finset X, S.Nonempty → T.Nonempty → S ⊆ T → C.choose T ∩ S ⊆ C.choose S) ∧
    (∀ S T : Finset X, S.Nonempty → T.Nonempty → C.choose T ⊆ S → S ⊆ T →
      C.choose S = C.choose T) := by
  rw [← C.pathIndependent_iff_nonempty, ← C.substitutes_iff_nonempty, ← C.irc_iff_nonempty]
  exact C.pathIndependent_iff_substitutes_and_irc

/-- For a path-independent choice, the winners from a finite union are obtained by choosing
among the winners from its members. This includes empty menus and the empty family. -/
theorem PathIndependent.choose_biUnion {ι : Type*} (h : C.PathIndependent)
    (I : Finset ι) (A : ι → Finset X) :
    C.choose (I.biUnion A) = C.choose (I.biUnion fun i => C.choose (A i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => rfl
  | insert i I _ ih =>
    rw [biUnion_insert, biUnion_insert, h (A i), ih,
      h (C.choose (A i)) (I.biUnion fun j => C.choose (A j)), h.choose_choose]

variable {ι : Type*} [Fintype ι] [Nonempty ι] (orders : ι → LinearOrder X)

/-- Choose the union of the maxima for a nonempty finite family of linear orders. A family
indexed by `Unit` gives the rule choosing the greatest alternative in one fixed order. -/
def ofLinearOrders : Rule X :=
  ofNonempty fun A hA =>
    ⟨univ.image (fun i => @max' X (orders i) A hA), univ_nonempty.image _,
      image_subset_iff.mpr fun i _ => @max'_mem X (orders i) A hA⟩

/-- On a nonempty menu, `ofLinearOrders` returns one maximum per order, ignoring repetitions. -/
theorem choose_ofLinearOrders {A : Finset X} (hA : A.Nonempty) :
    (ofLinearOrders orders).choose A = univ.image (fun i => @max' X (orders i) A hA) :=
  choose_ofNonempty _ hA

/-- Any nonempty finite family of linear orders gives a path-independent rule by taking the
union of their maxima. The set of alternatives need not be finite. -/
theorem pathIndependent_ofLinearOrders : (ofLinearOrders orders).PathIndependent := by
  apply (pathIndependent_iff_substitutes_and_irc _).mpr
  rw [substitutes_iff_nonempty, irc_iff_nonempty]
  have restrict {S T : Finset X} (hS : S.Nonempty) (hT : T.Nonempty) (hST : S ⊆ T)
      (i : ι) (hx : @max' X (orders i) T hT ∈ S) :
      @max' X (orders i) S hS = @max' X (orders i) T hT :=
    (@max'_eq_iff X (orders i) S hS _).mpr
      ⟨hx, fun y hy => @le_max' X (orders i) T y (hST hy)⟩
  constructor
  · intro S T hS hT hST x hx
    rw [choose_ofLinearOrders orders hT, mem_inter, mem_image] at hx
    obtain ⟨⟨i, hi, rfl⟩, hxS⟩ := hx
    rw [choose_ofLinearOrders orders hS]
    exact mem_image.mpr ⟨i, hi, restrict hS hT hST i hxS⟩
  · intro S T hS hT hTS hST
    rw [choose_ofLinearOrders orders hT] at hTS
    rw [choose_ofLinearOrders orders hS, choose_ofLinearOrders orders hT]
    exact image_congr fun i hi => restrict hS hT hST i (hTS (mem_image_of_mem _ hi))

end Rule

end Domains.Economics.MenuChoice
