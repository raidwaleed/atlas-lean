/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SchoolChoice.PriorityPrefixes

/-! # Boundary cases for priority prefixes and stability -/

open MathlibExt MathlibExt.GameTheory.Matching Finset
open CapacityExpansion CollegeAdmissions

/-- With no seats or no willing students, the empty roster is the only valid prefix. -/
example (m q : ℕ) (s : Fin m → ℕ) (hs : Function.Injective s) (h : q = 0 ∨ m = 0)
    (U : Finset ℕ) :
    (U.card ≤ q ∧ (∀ u ∈ U, ∃ i, s i = u) ∧
      (∀ i j : Fin m, i < j → s j ∈ U → s i ∈ U)) ↔ U = ∅ := by
  have hr : min q m = 0 := by omega
  simpa [hr] using (one_school_prefix_stable m q s hs).1 U

/-- When capacity is below demand, the longest prefix fills the school and every shorter
prefix wastes an available seat. -/
example (m q : ℕ) (s : Fin m → ℕ) (hs : Function.Injective s) (h : q < m) :
    let P := fun j : ℕ => (univ.filter (fun i : Fin m => i.val < j)).image s
    (P q).card = q ∧ ¬ ((P q).card < q ∧ ∃ i, s i ∉ P q) ∧
      ∀ j < q, (P j).card < q ∧ ∃ i, s i ∉ P j := by
  have hp := one_school_prefix_stable m q s hs
  have hr : min q m = q := min_eq_left h.le
  have hstable := (hp.2.2.1 q hr.ge).1.mpr hr.symm
  refine ⟨hp.2.1 q hr.ge, hstable.2, fun j hj => ?_⟩
  exact (hp.2.2.1 j (hj.le.trans hr.ge)).2.mpr (hj.trans_eq hr.symm)

/-- A school with one seat can be full yet unstable: it chose the lower-priority student. -/
example (Γ : SchoolChoice Bool Unit) (hq : Γ.capacity () = 1)
    (ht : (Γ.pref true).lt (some ()) none) (hf : (Γ.pref false).lt (some ()) none)
    (hp : (Γ.priority ()).lt true false) :
    ∃ μ : Assignment Bool Unit Γ.capacity, Γ.IsMatching μ ∧
      (roster μ.assign ()).card = Γ.capacity () ∧ ¬ Γ.IsStableMatching μ := by
  let u : Bool → Option Unit := fun b => if b then none else some ()
  have hr : roster u () = {false} := by
    ext b
    cases b <;> simp [u]
  let μ : Assignment Bool Unit Γ.capacity := ⟨u, fun c => by cases c; simp [hr, hq]⟩
  refine ⟨μ, ?_, by change (roster u ()).card = _; simp [hr, hq], ?_⟩
  · intro b
    cases b
    · exact Γ.some_mem_feasiblePairs.mpr hf
    · exact Γ.none_mem_feasiblePairs true
  · intro h
    have he := ((school_choice_stability_no_envy.1 Γ μ).mp h).2.2 true () ht false rfl
    exact (Γ.priority ()).irrefl true ((Γ.priority ()).trans hp he)
