/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.CapacityExpansion

/-!
# Priority prefixes and stability in school choice

With one school, the willing students' priority order determines which feasible, individually
rational rosters have no justified envy. In general, a student can block by pointing to a
vacancy or to an incumbent with lower priority.
-/

open Finset

namespace MathlibExt

/-- **Priority prefixes at one school.** The school has `q` seats and ranks every student
above a vacancy. The injective list `s` gives the distinct labels of the `m` students who
strictly prefer the school to being unassigned, in decreasing priority. A roster determines
the assignment: everyone else is unassigned. Individual rationality means that all roster
members are listed. Absence of justified envy means that every earlier student is on the
roster whenever a later one is.

The feasible, individually rational rosters without justified envy are exactly the `r + 1`
prefixes of lengths `0` through `r = min q m`. Only the last is stable. The `r` shorter ones
are wasteful: there is a vacancy and a willing student outside the roster. If capacity or
demand is zero, the empty prefix is the only roster in this classification. -/
public theorem one_school_prefix_stable (m q : ℕ) (s : Fin m → ℕ) (hs : Function.Injective s) :
    let r := min q m
    let P := fun j : ℕ => (univ.filter (fun i : Fin m => i.val < j)).image s
    let ok := fun U : Finset ℕ => U.card ≤ q ∧ (∀ u ∈ U, ∃ i, s i = u) ∧
      (∀ i j : Fin m, i < j → s j ∈ U → s i ∈ U)
    let waste := fun U : Finset ℕ => U.card < q ∧ ∃ i, s i ∉ U
    (∀ U, ok U ↔ ∃ j ≤ r, U = P j) ∧ (∀ j ≤ r, (P j).card = j) ∧
      (∀ j ≤ r, (ok (P j) ∧ ¬ waste (P j) ↔ j = r) ∧ (waste (P j) ↔ j < r)) ∧
      P 0 = ∅ ∧ ((range (r + 1)).image P).card = r + 1 ∧ ((range r).image P).card = r := by
  intro r P ok waste
  have mem (i : Fin m) (j : ℕ) : s i ∈ P j ↔ i.val < j := by
    simp only [P, hs.mem_finset_image, mem_filter, mem_univ, true_and]
  have size (j : ℕ) (hj : j ≤ m) : (P j).card = j := by
    unfold P
    rw [card_image_of_injective _ hs]
    refine Eq.trans ?_ (card_range j)
    refine card_bij (fun i _ => i.val) (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.val_injective h) ?_
    intro i hi
    have h := mem_range.mp hi
    exact ⟨⟨i, h.trans_le hj⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  have valid (j : ℕ) (hj : j ≤ r) : ok (P j) := by
    obtain ⟨hq, hm⟩ := le_min_iff.mp hj
    refine ⟨(size j hm).le.trans hq, ?_, ?_⟩
    · intro u hu
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      exact ⟨i, rfl⟩
    · exact fun i l hil hl => (mem i j).mpr (lt_trans hil ((mem l j).mp hl))
  have classify (U : Finset ℕ) : ok U ↔ ∃ j ≤ r, U = P j := by
    constructor
    · rintro ⟨hq, hir, hfair⟩
      have bound (j : ℕ) (hj : j ≤ m) (h : ∀ i, s i ∈ U → i.val < j) : U.card ≤ j := by
        refine (card_le_card (t := P j) ?_).trans (size j hj).le
        intro u hu
        obtain ⟨i, rfl⟩ := hir u hu
        exact (mem i j).mpr (h i hu)
      have hm := bound m le_rfl fun i _ => i.isLt
      refine ⟨U.card, le_min hq hm, (eq_of_subset_of_card_le ?_ (size U.card hm).ge).symm⟩
      intro u hu
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      -- Missing `s i` would confine the entire roster to the first `i` positions.
      by_contra hn
      apply (not_le.mpr (mem_filter.mp hi).2)
      refine bound i.val i.isLt.le fun l hl => ?_
      rcases lt_trichotomy l i with h | rfl | h
      · exact h
      · exact (hn hl).elim
      · exact (hn (hfair i l h hl)).elim
    · rintro ⟨j, hj, rfl⟩
      exact valid j hj
  have count (b : ℕ) (hb : b ≤ r + 1) : ((range b).image P).card = b := by
    refine (card_image_of_injOn ?_).trans (card_range b)
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    exact (size i (by omega)).symm.trans ((congrArg Finset.card he).trans (size j (by omega)))
  refine ⟨classify, fun j hj => size j (le_min_iff.mp hj).2, ?_, card_eq_zero.mp (size 0 (by simp)),
    count _ le_rfl, count _ (Nat.le_succ _)⟩
  intro j hj
  have hw : waste (P j) ↔ j < r := by
    unfold waste
    rw [size j (le_min_iff.mp hj).2, lt_min_iff]
    refine and_congr_right fun _ => ⟨?_, fun h => ⟨⟨j, h⟩, fun hi => ?_⟩⟩
    · rintro ⟨i, hi⟩
      exact lt_of_le_of_lt (le_of_not_gt (mt (mem i j).mpr hi)) i.isLt
    · exact (lt_irrefl j) ((mem _ _).mp hi)
  refine ⟨?_, hw⟩
  rw [and_iff_right (valid j hj), hw, not_lt]
  exact ⟨le_antisymm hj, fun h => h.ge⟩

open GameTheory.Matching CapacityExpansion CollegeAdmissions RuralHospitals

/-- **Stability, non-wastefulness and the absence of justified envy.** In a finite school-choice
market with strict student preferences and strict school priorities, every school ranks vacancies
last. An `Assignment` respects capacities, and `IsMatching` means individual rationality.
It is stable exactly when it is individually rational, every school preferred to a student's
assignment is full, and every incumbent there has strictly higher priority than that student.
The proof works school by school, so it does not need finiteness of the school set.

With one willing student, one school and one seat, the empty assignment is individually rational
and has no justified envy but is wasteful and unstable. -/
public theorem school_choice_stability_no_envy :
    let full := fun {S C : Type} [Fintype S] (Γ : SchoolChoice S C)
        (μ : Assignment S C Γ.capacity) =>
      ∀ s c, (Γ.pref s).lt (some c) (μ.assign s) → (roster μ.assign c).card = Γ.capacity c
    let fair := fun {S C : Type} [Fintype S] (Γ : SchoolChoice S C)
        (μ : Assignment S C Γ.capacity) =>
      ∀ s c, (Γ.pref s).lt (some c) (μ.assign s) → ∀ t, μ.assign t = some c → (Γ.priority c).lt t s
    (∀ {S C : Type} [Fintype S] [_schools : Fintype C] (Γ : SchoolChoice S C)
      (μ : Assignment S C Γ.capacity),
      Γ.IsStableMatching μ ↔ Γ.IsMatching μ ∧ full Γ μ ∧ fair Γ μ) ∧
    ∃ (Γ : SchoolChoice Unit Unit) (μ : Assignment Unit Unit Γ.capacity),
      Γ.capacity () = 1 ∧ (Γ.pref ()).lt (some ()) none ∧ μ.assign () = none ∧
      Γ.IsMatching μ ∧ fair Γ μ ∧ ¬ full Γ μ ∧ ¬ Γ.IsStableMatching μ := by
  intro full fair
  have criterion {S C : Type} [Fintype S] (Γ : SchoolChoice S C) (μ : Assignment S C Γ.capacity) :
      Γ.IsStableMatching μ ↔ Γ.IsMatching μ ∧ full Γ μ ∧ fair Γ μ := by
    constructor
    · rintro ⟨hir, hnb⟩
      refine ⟨hir, fun s c hsc => ?_, fun s c hsc t ht => ?_⟩
      · exact le_antisymm (μ.capacity c) (le_of_not_gt fun h =>
          hnb s c (Γ.blocks_iff.mpr ⟨hsc, Or.inl h⟩))
      · have hne : t ≠ s := by
          intro h
          subst t
          rw [ht] at hsc
          exact (Γ.pref s).irrefl _ hsc
        exact ((Γ.priority c).total hne).resolve_right fun h =>
          hnb s c (Γ.blocks_iff.mpr ⟨hsc, Or.inr ⟨t, ht, h⟩⟩)
    · rintro ⟨hir, hfull, hfair⟩
      refine ⟨hir, fun s c hb => ?_⟩
      obtain ⟨hsc, hv | ⟨t, ht, hst⟩⟩ := Γ.blocks_iff.mp hb
      · exact hv.ne (hfull s c hsc)
      · exact (Γ.priority c).irrefl s ((Γ.priority c).trans hst (hfair s c hsc t ht))
  refine ⟨fun Γ μ => criterion Γ μ, ?_⟩
  let order : Order.StrictTotalOrder Unit :=
    ⟨fun _ _ => False, fun _ => id, fun {_ _ _} h => h.elim,
      fun {_ _} h => (h (Subsingleton.elim _ _)).elim⟩
  let Γ : SchoolChoice Unit Unit := ⟨fun _ => withSingleLast order, fun _ => order, fun _ => 1⟩
  let μ : Assignment Unit Unit Γ.capacity := ⟨fun _ => none, fun c => by simp [roster]⟩
  have hw : ¬ full Γ μ := by
    intro h
    have he := h () () trivial
    simp [μ, Γ, roster] at he
  refine ⟨Γ, μ, rfl, trivial, rfl, Γ.none_mem_feasiblePairs, ?_, hw,
    fun h => hw ((criterion Γ μ).mp h).2.1⟩
  exact fun _ _ _ _ h => by cases h

end MathlibExt
