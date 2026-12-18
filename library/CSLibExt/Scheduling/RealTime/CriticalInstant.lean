/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.RealTime.PeriodicTasks
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # The critical instant theorem for fixed-priority periodic tasks -/

namespace Cslib.Scheduling.RealTime

open Finset

section CriticalInstantAux

variable {ι π : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder π]

/-- The tasks preceding `i` under `rule`: higher priority, or equal priority and smaller index. -/
private def hp (rule : PriorityRule ι π) (i : ι) : Finset ι :=
  univ.filter fun j => rule j 0 < rule i 0 ∨ (rule j 0 = rule i 0 ∧ j < i)

private lemma mem_hp {rule : PriorityRule ι π} {i j : ι} :
    j ∈ hp rule i ↔ rule j 0 < rule i 0 ∨ (rule j 0 = rule i 0 ∧ j < i) := by
  simp [hp]

private lemma not_mem_hp_self (rule : PriorityRule ι π) (i : ι) : i ∉ hp rule i := by
  simp [hp]

private lemma hp_trans {rule : PriorityRule ι π} {i j k : ι} (hjk : j ∈ hp rule k)
    (hij : rule i 0 < rule j 0 ∨ (rule i 0 = rule j 0 ∧ i ≤ j)) : i ∈ hp rule k := by
  rw [mem_hp] at hjk ⊢
  rcases hij with h | ⟨h1, h2⟩ <;> rcases hjk with h' | ⟨h1', h2'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h.trans_eq h1')
  · exact Or.inl (h1.trans_lt h')
  · exact Or.inr ⟨h1.trans h1', h2.trans_lt h2'⟩

/-- The demand bound for task `i` over a window of length `L`: its own run-time plus
`⌈L / T_j⌉ C_j` for each preceding task `j`. -/
private def demand (ts : TaskSet ι) (rule : PriorityRule ι π) (i : ι) (L : ℕ) : ℕ :=
  (ts i).C + ∑ j ∈ hp rule i, (ts j).C * ((L + (ts j).T - 1) / (ts j).T)

/-- The requests of task `j` released in the window `[a, b)`. -/
private def relSet (ts : TaskSet ι) (j : ι) (a b : ℕ) : Finset ℕ :=
  (range b).filter fun q => a ≤ release ts j q ∧ release ts j q < b

omit [LinearOrder ι] in
private lemma le_release (ts : TaskSet ι) (j : ι) (q : ℕ) : q ≤ release ts j q := by
  have h := Nat.le_mul_of_pos_right q (ts j).hT
  unfold release
  omega

omit [LinearOrder ι] in
private lemma mem_relSet {ts : TaskSet ι} {j : ι} {a b q : ℕ} :
    q ∈ relSet ts j a b ↔ a ≤ release ts j q ∧ release ts j q < b := by
  simp only [relSet, mem_filter, mem_range, and_iff_right_iff_imp]
  exact fun h => lt_of_le_of_lt (le_release ts j q) h.2

omit [LinearOrder ι] in
private lemma release_add (ts : TaskSet ι) (j : ι) (q d : ℕ) :
    release ts j (q + d) = release ts j q + d * (ts j).T := by
  unfold release
  ring

omit [LinearOrder ι] in
private lemma card_relSet_le (ts : TaskSet ι) (j : ι) (a L : ℕ) :
    (relSet ts j a (a + L)).card ≤ (L + (ts j).T - 1) / (ts j).T := by
  have hT := (ts j).hT
  obtain ⟨m, hm⟩ : ∃ m, m = (L + (ts j).T - 1) / (ts j).T := ⟨_, rfl⟩
  rw [← hm]
  rcases (relSet ts j a (a + L)).eq_empty_or_nonempty with h | h
  · rw [h, card_empty]
    exact Nat.zero_le _
  · obtain ⟨q0, hq0m, hmin⟩ : ∃ q0 ∈ relSet ts j a (a + L),
        ∀ q ∈ relSet ts j a (a + L), q0 ≤ q :=
      ⟨_, min'_mem _ h, fun q hq => min'_le _ q hq⟩
    have hq0 := mem_relSet.1 hq0m
    calc (relSet ts j a (a + L)).card ≤ (Ico q0 (q0 + m)).card := by
          refine card_le_card fun q hq => ?_
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hmin q hq)
          have hd := mem_relSet.1 hq
          rw [release_add] at hd
          have h1 : (d + 1) * (ts j).T ≤ L + (ts j).T - 1 := by
            rw [Nat.add_mul, one_mul]
            omega
          have h2 : d + 1 ≤ m := hm ▸ (Nat.le_div_iff_mul_le hT).2 h1
          rw [mem_Ico]
          omega
      _ = m := by rw [Nat.card_Ico]; omega

omit [LinearOrder ι] in
private lemma le_card_relSet (ts : TaskSet ι) (j : ι) (q0 L : ℕ) :
    (L + (ts j).T - 1) / (ts j).T ≤
      (relSet ts j (release ts j q0) (release ts j q0 + L)).card := by
  have hT := (ts j).hT
  obtain ⟨m, hm⟩ : ∃ m, m = (L + (ts j).T - 1) / (ts j).T := ⟨_, rfl⟩
  rw [← hm]
  calc m = (Ico q0 (q0 + m)).card := by rw [Nat.card_Ico]; omega
    _ ≤ _ := by
        refine card_le_card fun q hq => ?_
        rw [mem_Ico] at hq
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq.1
        have h1 : (d + 1) * (ts j).T ≤ L + (ts j).T - 1 :=
          (Nat.le_div_iff_mul_le hT).1 (by rw [← hm]; omega)
        rw [Nat.add_mul, one_mul] at h1
        rw [mem_relSet, release_add]
        omega

private lemma receivedWork_succ (ts : TaskSet ι) (sched : Schedule ι) (i : ι) (k t : ℕ) :
    receivedWork ts sched i k (t + 1) = receivedWork ts sched i k t +
      if release ts i k ≤ t ∧ t < deadline ts i k ∧ sched t = some i then 1 else 0 := by
  unfold receivedWork
  by_cases h1 : release ts i k ≤ t
  · by_cases h2 : t < deadline ts i k
    · have hmin1 : min (t + 1) (deadline ts i k) = t + 1 := by omega
      have hmin2 : min t (deadline ts i k) = t := by omega
      rw [hmin1, hmin2, ← Nat.succ_eq_add_one, Nat.Ico_succ_right_eq_insert_Ico h1,
        filter_insert]
      by_cases h3 : sched t = some i
      · rw [ite_eq_left h3, card_insert_of_notMem (by simp), ite_eq_left ⟨h1, h2, h3⟩]
      · rw [ite_eq_right h3, ite_eq_right (by tauto), Nat.add_zero]
    · have hmin1 : min (t + 1) (deadline ts i k) = deadline ts i k := by omega
      have hmin2 : min t (deadline ts i k) = deadline ts i k := by omega
      rw [hmin1, hmin2, ite_eq_right (by tauto), Nat.add_zero]
  · rw [Ico_eq_empty_of_le (by omega), Ico_eq_empty_of_le (by omega), ite_eq_right (by tauto),
      Nat.add_zero]

private lemma receivedWork_zero_of_le (ts : TaskSet ι) (sched : Schedule ι) (i : ι) {k t : ℕ}
    (h : t ≤ release ts i k) : receivedWork ts sched i k t = 0 := by
  unfold receivedWork
  rw [Ico_eq_empty_of_le (by omega), filter_empty, card_empty]

private lemma not_live_mono (ts : TaskSet ι) (sched : Schedule ι) {j : ι} {q a s : ℕ}
    (hrel : release ts j q ≤ a) (hnl : ¬ IsLive ts sched j q a) (has : a ≤ s) :
    ¬ IsLive ts sched j q s := by
  rintro ⟨-, hd, hw⟩
  exact hnl ⟨hrel, by omega, lt_of_le_of_lt (receivedWork_mono ts sched j q a s has) hw⟩

private lemma live_of_live_succ (ts : TaskSet ι) (sched : Schedule ι) {j : ι} {q a : ℕ}
    (hrel : release ts j q ≤ a) (h : IsLive ts sched j q (a + 1)) : IsLive ts sched j q a :=
  ⟨hrel, by have := h.2.1; omega,
    lt_of_le_of_lt (receivedWork_mono ts sched j q a (a + 1) (Nat.le_succ a)) h.2.2⟩

/-- Under a fixed priority rule, a live request forces the slot to run a task of no lower
precedence. -/
private lemma sched_le_of_live (ts : TaskSet ι) (rule : PriorityRule ι π)
    (hfixed : IsFixedPriority ι π rule) {j : ι} {q s : ℕ}
    (hlive : IsLive ts (produceSchedule ts rule) j q s) :
    ∃ j', produceSchedule ts rule s = some j' ∧
      (rule j' 0 < rule j 0 ∨ (rule j' 0 = rule j 0 ∧ j' ≤ j)) := by
  cases hS : produceSchedule ts rule s with
  | none => exact absurd ⟨j, q, hlive⟩ ((produceSchedule_idle_iff ts rule s).1 hS)
  | some j' =>
    obtain ⟨k', -, -, hmin⟩ := (produceSchedule_spec ts rule s).2 j' hS
    refine ⟨j', rfl, ?_⟩
    have h := hmin j q hlive
    rwa [hfixed j' k' 0, hfixed j q 0] at h

private lemma sched_hp_of_live_hp (ts : TaskSet ι) (rule : PriorityRule ι π)
    (hfixed : IsFixedPriority ι π rule) {i j : ι} {q s : ℕ} (hj : j ∈ hp rule i)
    (hlive : IsLive ts (produceSchedule ts rule) j q s) :
    ∃ j', produceSchedule ts rule s = some j' ∧ j' ∈ hp rule i := by
  obtain ⟨j', hS, hle⟩ := sched_le_of_live ts rule hfixed hlive
  exact ⟨j', hS, hp_trans hj hle⟩

private lemma sched_of_live_self (ts : TaskSet ι) (rule : PriorityRule ι π)
    (hfixed : IsFixedPriority ι π rule) {i : ι} {l s : ℕ}
    (hlive : IsLive ts (produceSchedule ts rule) i l s) :
    ∃ j', produceSchedule ts rule s = some j' ∧ (j' = i ∨ j' ∈ hp rule i) := by
  obtain ⟨j', hS, hle⟩ := sched_le_of_live ts rule hfixed hlive
  refine ⟨j', hS, ?_⟩
  rcases eq_or_ne j' i with h | h
  · exact Or.inl h
  · right
    rw [mem_hp]
    rcases hle with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, lt_of_le_of_ne h2 h⟩

private lemma not_live_hp_of_sched_self (ts : TaskSet ι) (rule : PriorityRule ι π)
    (hfixed : IsFixedPriority ι π rule) {i j : ι} {q s : ℕ}
    (hS : produceSchedule ts rule s = some i) (hj : j ∈ hp rule i) :
    ¬ IsLive ts (produceSchedule ts rule) j q s := by
  intro hlive
  obtain ⟨j', hS', hj'⟩ := sched_hp_of_live_hp ts rule hfixed hj hlive
  rw [hS] at hS'
  obtain rfl := Option.some_inj.1 hS'
  exact not_mem_hp_self rule i hj'

private lemma live_of_sched (ts : TaskSet ι) (rule : PriorityRule ι π) {i : ι} {k t : ℕ}
    (hS : produceSchedule ts rule t = some i) (h1 : release ts i k ≤ t)
    (h2 : t < deadline ts i k) : IsLive ts (produceSchedule ts rule) i k t := by
  obtain ⟨q, hlive, hcr, -⟩ := (produceSchedule_spec ts rule t).2 i hS
  have hph : (ts i).phase ≤ t := le_trans (Nat.le_add_right _ _) h1
  have hq := (currentRequest_spec ts i t q hph).1 hcr
  obtain rfl := request_window_unique ts i t k q ⟨h1, h2⟩ hq
  exact hlive

private lemma receivedWork_le_C (ts : TaskSet ι) (rule : PriorityRule ι π) (i : ι) (k t : ℕ) :
    receivedWork ts (produceSchedule ts rule) i k t ≤ (ts i).C := by
  induction t with
  | zero =>
    unfold receivedWork
    rw [Ico_eq_empty_of_le (by omega), filter_empty, card_empty]
    exact Nat.zero_le _
  | succ t ih =>
    rw [receivedWork_succ]
    by_cases h : release ts i k ≤ t ∧ t < deadline ts i k ∧
        produceSchedule ts rule t = some i
    · rw [ite_eq_left h]
      exact (live_of_sched ts rule h.2.2 h.1 h.2.1).2.2
    · rw [ite_eq_right h, Nat.add_zero]
      exact ih

/-- The slots of `[a, b)` running task `j` are covered by the work of the requests of `j`
released in `[a, b)`, provided no earlier request of `j` is live at `a`. -/
private lemma card_sched_le_sum_work (ts : TaskSet ι) (rule : PriorityRule ι π) {j : ι}
    {a b : ℕ} (hquiet : ∀ q, release ts j q < a → ¬ IsLive ts (produceSchedule ts rule) j q a) :
    ((Ico a b).filter (fun s => produceSchedule ts rule s = some j)).card ≤
      ∑ q ∈ relSet ts j a b, receivedWork ts (produceSchedule ts rule) j q b := by
  calc _ ≤ ((relSet ts j a b).biUnion fun q =>
        (Ico (release ts j q) (min b (deadline ts j q))).filter
          (fun s => produceSchedule ts rule s = some j)).card := by
        refine card_le_card fun s hs => ?_
        rw [mem_filter, mem_Ico] at hs
        obtain ⟨⟨has, hsb⟩, hSs⟩ := hs
        obtain ⟨q, hlive, -, -⟩ := (produceSchedule_spec ts rule s).2 j hSs
        have hrel : a ≤ release ts j q := by
          by_contra hlt
          rw [not_le] at hlt
          exact not_live_mono ts _ hlt.le (hquiet q hlt) has hlive
        rw [mem_biUnion]
        refine ⟨q, mem_relSet.2 ⟨hrel, lt_of_le_of_lt hlive.1 hsb⟩, ?_⟩
        rw [mem_filter, mem_Ico]
        exact ⟨⟨hlive.1, lt_min hsb hlive.2.1⟩, hSs⟩
    _ ≤ _ := card_biUnion_le

omit [Fintype ι] in
private lemma sum_card_filter_le (sched : Schedule ι) (X : Finset ℕ) (J : Finset ι) :
    ∑ j ∈ J, (X.filter (fun s => sched s = some j)).card ≤ X.card := by
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.2 fun j _ => filter_subset _ _)
  · intro j _ j' _ hne
    exact disjoint_filter.2 fun s _ h1 h2 => hne (Option.some_inj.1 (h1.symm.trans h2))

/-- **Busy-window bound.** If request `l` of task `i` is still unfinished `t ≤ T_i` slots after
its release, then `L < demand L` for every `L ≤ t`. -/
private lemma lt_demand_of_incomplete (ts : TaskSet ι) (rule : PriorityRule ι π)
    (hfixed : IsFixedPriority ι π rule) (i : ι) (l t : ℕ) (ht : t ≤ (ts i).T)
    (hw : receivedWork ts (produceSchedule ts rule) i l (release ts i l + t) < (ts i).C) :
    ∀ L ≤ t, L < demand ts rule i L := by
  classical
  set S := produceSchedule ts rule with hSdef
  set s0 := release ts i l with hs0
  let Quiet : ℕ → Prop := fun a =>
    ∀ j ∈ hp rule i, ∀ q, release ts j q < a → ¬ IsLive ts S j q a
  have hQ0 : Quiet 0 := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  set a := Nat.findGreatest Quiet s0 with ha
  have hQa : Quiet a := Nat.findGreatest_spec (Nat.zero_le s0) hQ0
  have has0 : a ≤ s0 := Nat.findGreatest_le s0
  have hnotQ : ∀ x, a < x → x ≤ s0 → ¬ Quiet x := fun _ h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have hnotQ' : ∀ x, a < x → x ≤ s0 →
      ∃ j ∈ hp rule i, ∃ q, release ts j q < x ∧ IsLive ts S j q x := by
    intro x h1 h2
    have hx := hnotQ x h1 h2
    simp only [Quiet, not_forall, not_not, exists_prop] at hx
    exact hx
  have hbusy : ∀ s, a ≤ s → s < s0 → ∃ j, S s = some j ∧ j ∈ hp rule i := by
    intro s h1 h2
    obtain ⟨j, hj, q, hq, hlive⟩ := hnotQ' (s + 1) (by omega) (by omega)
    exact sched_hp_of_live_hp ts rule hfixed hj (live_of_live_succ ts S (by omega) hlive)
  have hT0 : ∀ j, 1 ≤ (ts j).T := fun j => (ts j).hT
  -- the work of each preceding task over `[a, a + L)` is bounded by its demand
  have hdem : ∀ L, ∀ j ∈ hp rule i,
      ∑ q ∈ relSet ts j a (a + L), receivedWork ts S j q (a + L) ≤
        (ts j).C * ((L + (ts j).T - 1) / (ts j).T) := by
    intro L j _
    calc _ ≤ ∑ _q ∈ relSet ts j a (a + L), (ts j).C :=
          sum_le_sum fun q _ => receivedWork_le_C ts rule j q _
      _ = (relSet ts j a (a + L)).card * (ts j).C := sum_const_nat fun _ _ => rfl
      _ ≤ _ := by
          rw [mul_comm]
          exact Nat.mul_le_mul_left _ (card_relSet_le ts j a L)
  have hslots : ∀ L, ∀ j ∈ hp rule i,
      ((Ico a (a + L)).filter (fun s => S s = some j)).card ≤
        ∑ q ∈ relSet ts j a (a + L), receivedWork ts S j q (a + L) := fun L j hj =>
    card_sched_le_sum_work ts rule (fun q hq => hQa j hj q hq)
  intro L hL
  by_cases hcase : a + L < s0
  · -- the window `[a, a + L)` lies in the busy period before the release
    rcases Nat.eq_zero_or_pos L with hL0 | hL0
    · subst hL0
      unfold demand
      have := (ts i).hC
      omega
    obtain ⟨j₀, hj₀, q₀, hq₀, hlive₀⟩ := hnotQ' (a + L) (by omega) hcase.le
    have hrel₀ : a ≤ release ts j₀ q₀ := by
      by_contra hlt
      rw [not_le] at hlt
      exact not_live_mono ts S hlt.le (hQa j₀ hj₀ q₀ hlt) (by omega) hlive₀
    have hcover : Ico a (a + L) ⊆ (hp rule i).biUnion
        (fun j => (Ico a (a + L)).filter (fun s => S s = some j)) := by
      intro s hs
      rw [mem_Ico] at hs
      obtain ⟨j, hSs, hj⟩ := hbusy s hs.1 (by omega)
      rw [mem_biUnion]
      exact ⟨j, hj, mem_filter.2 ⟨mem_Ico.2 hs, hSs⟩⟩
    have hstrict : ∑ j ∈ hp rule i,
          ∑ q ∈ relSet ts j a (a + L), receivedWork ts S j q (a + L) <
        ∑ j ∈ hp rule i, ∑ _q ∈ relSet ts j a (a + L), (ts j).C := by
      refine sum_lt_sum (fun j _ => sum_le_sum fun q _ => receivedWork_le_C ts rule j q _)
        ⟨j₀, hj₀, sum_lt_sum (fun q _ => receivedWork_le_C ts rule j₀ q _)
          ⟨q₀, mem_relSet.2 ⟨hrel₀, hq₀⟩, hlive₀.2.2⟩⟩
    have hconst : ∀ j ∈ hp rule i, ∑ _q ∈ relSet ts j a (a + L), (ts j).C ≤
        (ts j).C * ((L + (ts j).T - 1) / (ts j).T) := by
      intro j _
      rw [sum_const_nat fun _ _ => rfl, mul_comm]
      exact Nat.mul_le_mul_left _ (card_relSet_le ts j a L)
    calc L = (Ico a (a + L)).card := by rw [Nat.card_Ico]; omega
      _ ≤ _ := card_le_card hcover
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ j ∈ hp rule i,
            ∑ q ∈ relSet ts j a (a + L), receivedWork ts S j q (a + L) :=
          sum_le_sum fun j hj => hslots L j hj
      _ < _ := hstrict
      _ ≤ _ := sum_le_sum hconst
      _ ≤ demand ts rule i L := by unfold demand; omega
  · -- the window `[a, a + L)` reaches past the release of request `l`
    rw [not_lt] at hcase
    have hb : a + L ≤ s0 + t := by omega
    have hdl : deadline ts i l = s0 + (ts i).T := by
      simp only [hs0, release, deadline, Nat.add_mul, one_mul]
      omega
    have hwork_le : receivedWork ts S i l (a + L) < (ts i).C :=
      lt_of_le_of_lt (receivedWork_mono ts S i l _ _ hb) hw
    have hcover : Ico a (a + L) ⊆ (hp rule i).biUnion
          (fun j => (Ico a (a + L)).filter (fun s => S s = some j)) ∪
        (Ico s0 (a + L)).filter (fun s => S s = some i) := by
      intro s hs
      rw [mem_Ico] at hs
      rw [mem_union, mem_biUnion]
      by_cases hss : s < s0
      · obtain ⟨j, hSs, hj⟩ := hbusy s hs.1 hss
        exact Or.inl ⟨j, hj, mem_filter.2 ⟨mem_Ico.2 hs, hSs⟩⟩
      · rw [not_lt] at hss
        have hlive : IsLive ts S i l s :=
          ⟨hss, by omega, lt_of_le_of_lt (receivedWork_mono ts S i l _ _ hs.2.le) hwork_le⟩
        obtain ⟨j', hSs, hj'⟩ := sched_of_live_self ts rule hfixed hlive
        rcases hj' with rfl | hj'
        · exact Or.inr (mem_filter.2 ⟨mem_Ico.2 ⟨hss, hs.2⟩, hSs⟩)
        · exact Or.inl ⟨j', hj', mem_filter.2 ⟨mem_Ico.2 hs, hSs⟩⟩
    have hown : ((Ico s0 (a + L)).filter (fun s => S s = some i)).card ≤
        receivedWork ts S i l (a + L) := by
      unfold receivedWork
      rw [← hs0, min_eq_left (by omega)]
    calc L = (Ico a (a + L)).card := by rw [Nat.card_Ico]; omega
      _ ≤ _ := card_le_card hcover
      _ ≤ _ := card_union_le _ _
      _ ≤ ∑ j ∈ hp rule i, (ts j).C * ((L + (ts j).T - 1) / (ts j).T) + ((ts i).C - 1) := by
          refine add_le_add ((card_biUnion_le).trans (sum_le_sum fun j hj =>
            (hslots L j hj).trans (hdem L j hj))) ?_
          omega
      _ < demand ts rule i L := by
          unfold demand
          have := (ts i).hC
          omega

/-- **Critical-instant demand.** If request `k` of task `i` is released together with a request
of every preceding task, no request of a preceding task overflows, and request `k` receives
its last slot of work at slot `e`, then `demand R ≤ R` for its response time `R`. -/
private lemma demand_le_of_crit (ts : TaskSet ι) (rule : PriorityRule ι π)
    (hfixed : IsFixedPriority ι π rule) (i : ι) (k e : ℕ)
    (hsync : ∀ j ∈ hp rule i, ∃ q, release ts j q = release ts i k)
    (hnov : ∀ j ∈ hp rule i, ∀ q, ¬ RequestOverflow ts (produceSchedule ts rule) j q)
    (hlt : receivedWork ts (produceSchedule ts rule) i k e < (ts i).C)
    (hge : (ts i).C ≤ receivedWork ts (produceSchedule ts rule) i k (e + 1)) :
    release ts i k ≤ e ∧
      demand ts rule i (e + 1 - release ts i k) ≤ e + 1 - release ts i k := by
  set S := produceSchedule ts rule with hSdef
  set s0 := release ts i k with hs0
  have hinc : s0 ≤ e ∧ e < deadline ts i k ∧ S e = some i := by
    rw [receivedWork_succ] at hge
    by_contra hno
    rw [ite_eq_right hno, Nat.add_zero] at hge
    omega
  obtain ⟨hs0e, -, hSe⟩ := hinc
  refine ⟨hs0e, ?_⟩
  set R := e + 1 - s0 with hR
  have hR' : e + 1 = s0 + R := by omega
  -- every request of a preceding task released in `[s0, e]` is finished by `e + 1`
  have hfin : ∀ j ∈ hp rule i, ∀ q ∈ relSet ts j s0 (e + 1),
      (ts j).C ≤ receivedWork ts S j q (e + 1) := by
    intro j hj q hq
    have hrel := mem_relSet.1 hq
    have hnl := not_live_hp_of_sched_self ts rule hfixed (q := q) hSe hj
    by_cases hd : deadline ts j q ≤ e
    · rw [receivedWork_stable_after_deadline ts S j q (e + 1) (by omega)]
      exact not_lt.1 (hnov j hj q)
    · have : ¬ receivedWork ts S j q e < (ts j).C := fun hw =>
        hnl ⟨by omega, by omega, hw⟩
      exact (not_lt.1 this).trans (receivedWork_mono ts S j q _ _ (Nat.le_succ e))
  -- the finished requests of `j` occupy distinct slots of `[s0, e + 1)`
  have hpack : ∀ j ∈ hp rule i,
      ∑ q ∈ relSet ts j s0 (e + 1), receivedWork ts S j q (e + 1) ≤
        ((Ico s0 (e + 1)).filter (fun s => S s = some j)).card := by
    intro j _
    unfold receivedWork
    rw [← card_biUnion]
    · refine card_le_card fun s hs => ?_
      rw [mem_biUnion] at hs
      obtain ⟨q, hq, hs⟩ := hs
      rw [mem_filter, mem_Ico] at hs ⊢
      have := (mem_relSet.1 hq).1
      exact ⟨⟨by omega, lt_of_lt_of_le hs.1.2 (min_le_left _ _)⟩, hs.2⟩
    · intro q _ q' _ hne
      refine disjoint_left.2 fun s hs hs' => hne ?_
      rw [mem_filter, mem_Ico] at hs hs'
      exact request_window_unique ts j s q q'
        ⟨hs.1.1, lt_of_lt_of_le hs.1.2 (min_le_right _ _)⟩
        ⟨hs'.1.1, lt_of_lt_of_le hs'.1.2 (min_le_right _ _)⟩
  have hown : (ts i).C ≤ ((Ico s0 (e + 1)).filter (fun s => S s = some i)).card := by
    refine hge.trans (card_le_card fun s hs => ?_)
    rw [mem_filter, mem_Ico] at hs ⊢
    exact ⟨⟨hs.1.1, lt_of_lt_of_le hs.1.2 (min_le_left _ _)⟩, hs.2⟩
  have hcount : ∀ j ∈ hp rule i, (ts j).C * ((R + (ts j).T - 1) / (ts j).T) ≤
      ((Ico s0 (e + 1)).filter (fun s => S s = some j)).card := by
    intro j hj
    obtain ⟨q0, hq0⟩ := hsync j hj
    have hcard := le_card_relSet ts j q0 R
    rw [hq0, ← hR'] at hcard
    calc (ts j).C * ((R + (ts j).T - 1) / (ts j).T)
        ≤ (ts j).C * (relSet ts j s0 (e + 1)).card := Nat.mul_le_mul_left _ hcard
      _ = ∑ _q ∈ relSet ts j s0 (e + 1), (ts j).C := by
          rw [sum_const_nat fun _ _ => rfl, mul_comm]
      _ ≤ _ := sum_le_sum (hfin j hj)
      _ ≤ _ := hpack j hj
  have htot := sum_card_filter_le S (Ico s0 (e + 1)) (insert i (hp rule i))
  rw [sum_insert (not_mem_hp_self rule i), Nat.card_Ico] at htot
  unfold demand
  have := sum_le_sum hcount
  omega

private lemma responseTime_eq_some (ts : TaskSet ι) (sched : Schedule ι) (i : ι) {l r : ℕ}
    (h : responseTime ts sched i l = some r) :
    ∃ tf, r = tf - release ts i l ∧ (ts i).C ≤ receivedWork ts sched i l tf ∧
      ∀ t < tf, receivedWork ts sched i l t < (ts i).C := by
  unfold responseTime at h
  split_ifs at h with hex
  exact ⟨_, (Option.some_inj.1 h).symm, Nat.find_spec hex,
    fun t ht => not_le.1 (Nat.find_min hex ht)⟩

/-- A request finishing at `tf` has `tf - 1` as the slot of its last unit of work. -/
private lemma last_slot (ts : TaskSet ι) (rule : PriorityRule ι π) (i : ι) {l tf : ℕ}
    (hge : (ts i).C ≤ receivedWork ts (produceSchedule ts rule) i l tf)
    (hlt : ∀ t < tf, receivedWork ts (produceSchedule ts rule) i l t < (ts i).C) :
    ∃ e, tf = e + 1 ∧ release ts i l ≤ e ∧ e < deadline ts i l ∧
      receivedWork ts (produceSchedule ts rule) i l e < (ts i).C := by
  rcases Nat.eq_zero_or_pos tf with h0 | hpos
  · subst h0
    rw [receivedWork_zero_of_le ts _ i (Nat.zero_le _)] at hge
    have := (ts i).hC
    omega
  obtain ⟨e, rfl⟩ : ∃ e, tf = e + 1 := ⟨tf - 1, by omega⟩
  have he := hlt e (Nat.lt_succ_self e)
  have hge' := hge
  rw [receivedWork_succ] at hge'
  by_cases hc : release ts i l ≤ e ∧ e < deadline ts i l ∧
      produceSchedule ts rule e = some i
  · exact ⟨e, rfl, hc.1, hc.2.1, he⟩
  · rw [ite_eq_right hc, Nat.add_zero] at hge'
    omega

end CriticalInstantAux


/-- Fix the run-times and periods of a finite set of periodic tasks and a fixed priority rule.
Only periodic tasks run. Time is in slots, phases are arbitrary natural-number release offsets,
and the priority-driven schedule breaks equal priorities by the task index (smaller comes first).
Each request's deadline is its task's next release; an unfinished request is dropped then.

If the rule is feasible for every phase vector, then any request for task $i$ released together
with a request for every task preceding $i$ has a response time that is largest among all
requests for $i$ over all phase vectors. Precedence compares the fixed priorities first, then
indices. A missed deadline has no response time in this slot model.

Separately, if every first request in the all-zero phase vector is fulfilled by its deadline,
then the same rule is feasible for every phase vector. This implication does not assume
feasibility in advance.

Sources: C. L. Liu and J. W. Layland, *Scheduling algorithms for multiprogramming in a
hard-real-time environment*, J. ACM 20(1) (1973), 46–61, §4, Theorem 1 and the following remark;
R. Bettati, *Priority Driven Scheduling*, CPSC 663 lecture slides (2016), p. 12, for the
completion hypothesis in the response-time claim. The source does not prove this formulation
for a discrete scheduler that drops jobs at their deadlines. -/
public theorem critical_instant_theorem {ι π : Type*} [Fintype ι] [LinearOrder ι]
    [LinearOrder π] (tasks : TaskSet ι) (rule : PriorityRule ι π)
    (hfixed : IsFixedPriority ι π rule) :
    let phased : (ι → ℕ) → TaskSet ι := fun φ i ↦ { tasks i with phase := φ i }
    let sched := fun φ ↦ produceSchedule (phased φ) rule
    let zeroPhases : ι → ℕ := fun _ ↦ 0
    ((∀ φ, Feasible (phased φ) (sched φ)) →
      ∀ φ i k,
        (∀ j, (rule j 0 < rule i 0 ∨ (rule j 0 = rule i 0 ∧ j < i)) →
          ∃ l, release (phased φ) j l = release (phased φ) i k) →
        ∃ r, responseTime (phased φ) (sched φ) i k = some r ∧
          ∀ ψ l r', responseTime (phased ψ) (sched ψ) i l = some r' → r' ≤ r) ∧
    ((∀ i, ¬ RequestOverflow (phased zeroPhases) (sched zeroPhases) i 0) →
      ∀ φ, Feasible (phased φ) (sched φ)) := by
  intro phased sched zeroPhases
  have hdem : ∀ φ ψ : ι → ℕ, demand (phased φ) rule = demand (phased ψ) rule := fun _ _ => rfl
  have hhp : ∀ i j, j ∈ hp rule i ↔ (rule j 0 < rule i 0 ∨ (rule j 0 = rule i 0 ∧ j < i)) :=
    fun _ _ => mem_hp
  -- any finished request of any phase vector responds within any `R` with `demand R ≤ R`
  have hbound : ∀ ψ i l r' R, responseTime (phased ψ) (sched ψ) i l = some r' →
      demand (phased ψ) rule i R ≤ R → r' ≤ R := by
    intro ψ i l r' R hr' hR
    obtain ⟨tf, rfl, hge, hlt⟩ := responseTime_eq_some _ _ i hr'
    obtain ⟨e, rfl, hre, hed, hwe⟩ := last_slot (phased ψ) rule i hge hlt
    have hdl : deadline (phased ψ) i l = release (phased ψ) i l + (phased ψ i).T := by
      simp only [release, deadline, Nat.add_mul, one_mul]
      omega
    have hw : receivedWork (phased ψ) (sched ψ) i l
        (release (phased ψ) i l + (e - release (phased ψ) i l)) < (phased ψ i).C := by
      rwa [Nat.add_sub_cancel' hre]
    have h := lt_demand_of_incomplete (phased ψ) rule hfixed i l _ (by omega) hw
    by_contra hcon
    have := h R (by omega)
    omega
  refine ⟨fun hfeas φ i k hsync => ?_, fun hfirst φ => ?_⟩
  · have hex : ∃ t, (phased φ i).C ≤ receivedWork (phased φ) (sched φ) i k t :=
      ⟨_, not_lt.1 (hfeas φ i k)⟩
    classical
    have hge := Nat.find_spec hex
    have hlt : ∀ t < Nat.find hex, receivedWork (phased φ) (sched φ) i k t < (phased φ i).C :=
      fun t ht => not_le.1 (Nat.find_min hex ht)
    obtain ⟨e, he, -, -, hwe⟩ := last_slot (phased φ) rule i hge hlt
    rw [he] at hge
    obtain ⟨-, hcrit⟩ := demand_le_of_crit (phased φ) rule hfixed i k e
      (fun j hj => hsync j ((hhp i j).1 hj)) (fun j _ q => hfeas φ j q) hwe hge
    refine ⟨e + 1 - release (phased φ) i k, ?_, fun ψ l r' hr' => ?_⟩
    · rw [← he]
      exact responseTime_of_fulfilled _ _ i k _ hlt (he ▸ hge)
    · exact hbound ψ i l r' _ hr' (by rw [hdem ψ φ]; exact hcrit)
  · -- strong induction along the precedence order
    have key : ∀ n i, (hp rule i).card = n → ∀ φ l,
        ¬ RequestOverflow (phased φ) (sched φ) i l := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i hn φ l hov
        have hpre : ∀ j ∈ hp rule i, ∀ ψ q, ¬ RequestOverflow (phased ψ) (sched ψ) j q := by
          intro j hj
          refine ih _ ?_ j rfl
          rw [← hn]
          refine card_lt_card ⟨fun x hx => hp_trans hj ?_, fun hsub => ?_⟩
          · rcases mem_hp.1 hx with h | ⟨h1, h2⟩
            · exact Or.inl h
            · exact Or.inr ⟨h1, h2.le⟩
          · exact not_mem_hp_self rule j (hsub hj)
        -- the first request of `i` at the all-zero phase vector
        have hex : ∃ t, (phased zeroPhases i).C ≤
            receivedWork (phased zeroPhases) (sched zeroPhases) i 0 t :=
          ⟨_, not_lt.1 (hfirst i)⟩
        classical
        have hge := Nat.find_spec hex
        have hlt : ∀ t < Nat.find hex, receivedWork (phased zeroPhases) (sched zeroPhases) i 0 t <
            (phased zeroPhases i).C := fun t ht => not_le.1 (Nat.find_min hex ht)
        have hfle : Nat.find hex ≤ deadline (phased zeroPhases) i 0 :=
          Nat.find_min' hex (not_lt.1 (hfirst i))
        obtain ⟨e, he, -, -, hwe⟩ := last_slot (phased zeroPhases) rule i hge hlt
        rw [he] at hge hfle
        obtain ⟨-, hcrit⟩ := demand_le_of_crit (phased zeroPhases) rule hfixed i 0 e
          (fun j _ => ⟨0, by simp [release, phased, zeroPhases]⟩)
          (fun j hj q => hpre j hj zeroPhases q) hwe hge
        -- an overflowing request at phase vector `φ` would need more than this demand
        have hdl : deadline (phased φ) i l = release (phased φ) i l + (phased φ i).T := by
          simp only [release, deadline, Nat.add_mul, one_mul]
          omega
        have hw : receivedWork (phased φ) (sched φ) i l
            (release (phased φ) i l + (phased φ i).T) < (phased φ i).C := by
          rw [← hdl]
          exact hov
        have h := lt_demand_of_incomplete (phased φ) rule hfixed i l _ le_rfl hw
        have hdz : deadline (phased zeroPhases) i 0 = (phased φ i).T := by
          simp [deadline, phased, zeroPhases]
        have hrz : release (phased zeroPhases) i 0 = 0 := by
          simp [release, phased, zeroPhases]
        rw [hrz, Nat.sub_zero] at hcrit
        rw [hdz] at hfle
        have := h (e + 1) hfle
        rw [hdem φ zeroPhases] at this
        omega
    exact fun i l => key _ i rfl φ l

private abbrev idxRule : PriorityRule (Fin 3) (Fin 3) := fun i _ ↦ i

private def At : TaskSet (Fin 3) :=
  ![⟨2, 5, 0, by decide, by decide⟩, ⟨1, 2, 0, by decide, by decide⟩,
    ⟨1, 5, 0, by decide, by decide⟩]

private def Bt (φ : Fin 3 → ℕ) : TaskSet (Fin 3) :=
  ![⟨3, 6, φ 0, by decide, by decide⟩, ⟨1, 3, φ 1, by decide, by decide⟩,
    ⟨1, 6, φ 2, by decide, by decide⟩]

/-- Under the index rule, a live request whose task index is least among live requests runs. -/
private theorem sched_eq_of_least {ι : Type*} [Fintype ι] [LinearOrder ι] (tasks : TaskSet ι)
    (rule : PriorityRule ι ι) (hrule : ∀ i k, rule i k = i) (j : ι) (q t : ℕ)
    (hlive : IsLive tasks (produceSchedule tasks rule) j q t)
    (hmin : ∀ j' q', IsLive tasks (produceSchedule tasks rule) j' q' t → j ≤ j') :
    produceSchedule tasks rule t = some j := by
  have hspec := produceSchedule_spec tasks rule t
  cases hS : produceSchedule tasks rule t with
  | none => exact absurd ⟨j, q, hlive⟩ (hspec.1 hS)
  | some i =>
    obtain ⟨k, hk, -, hle⟩ := hspec.2 i hS
    have h1 : i ≤ j := by
      rcases hle j q hlive with h | ⟨-, h⟩
      · rw [hrule, hrule] at h
        exact h.le
      · exact h
    rw [le_antisymm h1 (hmin i k hk)]

private theorem receivedWork_le_of_not_run {ι : Type*} [Fintype ι] [DecidableEq ι]
    (tasks : TaskSet ι) (sched : Schedule ι) (i : ι) (k t a : ℕ)
    (hrun : ∀ s, a ≤ s → s < t → sched s ≠ some i) :
    receivedWork tasks sched i k t ≤ a - release tasks i k := by
  unfold receivedWork
  calc _ ≤ (Finset.Ico (release tasks i k) a).card := by
        apply Finset.card_le_card
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_Ico] at hs ⊢
        by_contra h
        exact hrun s (by omega) (by omega) hs.2
    _ = a - release tasks i k := Nat.card_Ico _ _

private theorem le_receivedWork_of_run {ι : Type*} [Fintype ι] [DecidableEq ι]
    (tasks : TaskSet ι) (sched : Schedule ι) (i : ι) (k t a b : ℕ)
    (ha : release tasks i k ≤ a) (hb : b ≤ t) (hbd : b ≤ deadline tasks i k)
    (hrun : ∀ s, a ≤ s → s < b → sched s = some i) :
    b - a ≤ receivedWork tasks sched i k t := by
  unfold receivedWork
  rw [← Nat.card_Ico a b]
  apply Finset.card_le_card
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_Ico] at hs ⊢
  exact ⟨⟨by omega, by omega⟩, hrun s hs.1 hs.2⟩

/-! ### The first task set -/

private theorem A_overflow : RequestOverflow At (produceSchedule At idxRule) 1 0 := by
  decide

private theorem A_resp0 : responseTime At (produceSchedule At idxRule) 2 0 = some 4 := by
  rw [responseTime_of_fulfilled _ _ 2 0 4 (by decide) (by decide)]
  rfl

private theorem A_resp1 : responseTime At (produceSchedule At idxRule) 2 1 = some 5 := by
  rw [responseTime_of_fulfilled _ _ 2 1 10 (by decide) (by decide)]
  rfl

/-! ### The second task set, at any phase vector -/

private theorem Bt_any (φ : Fin 3 → ℕ) (k l : ℕ)
    (h : release (Bt φ) 0 k = release (Bt φ) 1 l) :
    RequestOverflow (Bt φ) (produceSchedule (Bt φ) idxRule) 1 l := by
  have hrel0 : release (Bt φ) 0 k = φ 0 + k * 6 := rfl
  have hdl0 : deadline (Bt φ) 0 k = φ 0 + (k + 1) * 6 := rfl
  have hrel1 : release (Bt φ) 1 l = φ 1 + l * 3 := rfl
  have hdl1 : deadline (Bt φ) 1 l = φ 1 + (l + 1) * 3 := rfl
  have hC0 : (Bt φ 0).C = 3 := rfl
  have hC1 : (Bt φ 1).C = 1 := rfl
  have hrun : ∀ s, release (Bt φ) 0 k ≤ s → s < release (Bt φ) 0 k + 3 →
      produceSchedule (Bt φ) idxRule s = some 0 := by
    intro s hs1 hs2
    apply sched_eq_of_least (Bt φ) idxRule (fun _ _ ↦ rfl) 0 k s
    · have hw := receivedWork_le_of_not_run (Bt φ) (produceSchedule (Bt φ) idxRule) 0 k s s
        (fun _ _ h2 ↦ absurd h2 (by omega))
      exact ⟨hs1, by omega, by omega⟩
    · intro j' _ _
      exact Fin.zero_le j'
  unfold RequestOverflow
  have hw := receivedWork_le_of_not_run (Bt φ) (produceSchedule (Bt φ) idxRule) 1 l
    (deadline (Bt φ) 1 l) (release (Bt φ) 1 l) (fun s hs1 hs2 ↦ by
      rw [hrun s (by omega) (by omega)]
      decide)
  omega

/-! ### The second task set, at phases `0, 1, 5` -/

private abbrev B0 : TaskSet (Fin 3) := Bt ![0, 1, 5]

local notation "S₀" => produceSchedule B0 idxRule

private def pat (r : ℕ) : Fin 3 := if r < 3 then 0 else if r < 5 then 1 else 2

private theorem B0_rel0 (q : ℕ) : release B0 0 q = 0 + q * 6 := rfl
private theorem B0_rel1 (q : ℕ) : release B0 1 q = 1 + q * 3 := rfl
private theorem B0_rel2 (q : ℕ) : release B0 2 q = 5 + q * 6 := rfl
private theorem B0_dl0 (q : ℕ) : deadline B0 0 q = 0 + (q + 1) * 6 := rfl
private theorem B0_dl1 (q : ℕ) : deadline B0 1 q = 1 + (q + 1) * 3 := rfl
private theorem B0_dl2 (q : ℕ) : deadline B0 2 q = 5 + (q + 1) * 6 := rfl
private theorem B0_C0 : (B0 0).C = 3 := rfl
private theorem B0_C1 : (B0 1).C = 1 := rfl
private theorem B0_C2 : (B0 2).C = 1 := rfl

private theorem B0_sched (s : ℕ) : S₀ s = some (pat (s % 6)) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 6 ∧ s = 6 * m + r :=
    ⟨s / 6, s % 6, Nat.mod_lt _ (by omega), by omega⟩
  have hih : ∀ c, c < r → S₀ (6 * m + c) = some (pat c) := by
    intro c hc
    have h := ih (6 * m + c) (by omega)
    rwa [show (6 * m + c) % 6 = c by omega] at h
  rw [show (6 * m + r) % 6 = r by omega]
  -- Task 0 is not live from slot `6m + 3` on.
  have hn0 : 3 ≤ r → ∀ q, ¬ IsLive B0 S₀ 0 q (6 * m + r) := by
    intro h3 q hl
    unfold IsLive at hl
    obtain ⟨h1, h2, hw⟩ := hl
    rw [B0_rel0] at h1
    rw [B0_dl0] at h2
    have hq : q = m := by omega
    have hw' := le_receivedWork_of_run B0 S₀ 0 q (6 * m + r) (6 * m) (6 * m + 3)
      (by rw [B0_rel0]; omega) (by omega) (by rw [B0_dl0]; omega) (fun s' hs1 hs2 ↦ by
        have h := hih (s' - 6 * m) (by omega)
        rw [show 6 * m + (s' - 6 * m) = s' by omega] at h
        rw [h]
        simp [pat, show s' - 6 * m < 3 by omega])
    rw [B0_C0] at hw
    omega
  by_cases hlt3 : r < 3
  · rw [show pat r = 0 by simp [pat, hlt3]]
    apply sched_eq_of_least B0 idxRule (fun _ _ ↦ rfl) 0 m
    · have hw := receivedWork_le_of_not_run B0 S₀ 0 m (6 * m + r) (6 * m + r)
        (fun _ _ h2 ↦ absurd h2 (by omega))
      rw [B0_rel0] at hw
      exact ⟨by rw [B0_rel0]; omega, by rw [B0_dl0]; omega, by rw [B0_C0]; omega⟩
    · intro j' _ _
      exact Fin.zero_le j'
  obtain rfl | rfl | rfl : r = 3 ∨ r = 4 ∨ r = 5 := by omega
  · change S₀ (6 * m + 3) = some 1
    apply sched_eq_of_least B0 idxRule (fun _ _ ↦ rfl) 1 (2 * m)
    · have hw := receivedWork_le_of_not_run B0 S₀ 1 (2 * m) (6 * m + 3)
        (release B0 1 (2 * m)) (fun s' hs1 hs2 ↦ by
          rw [B0_rel1] at hs1
          have h := hih (s' - 6 * m) (by omega)
          rw [show 6 * m + (s' - 6 * m) = s' by omega] at h
          rw [h, show pat (s' - 6 * m) = 0 by simp [pat, show s' - 6 * m < 3 by omega]]
          decide)
      exact ⟨by rw [B0_rel1]; omega, by rw [B0_dl1]; omega, by rw [B0_C1]; omega⟩
    · intro j' q' hl
      fin_cases j'
      · exact absurd hl (hn0 (by omega) q')
      · decide
      · decide
  · change S₀ (6 * m + 4) = some 1
    apply sched_eq_of_least B0 idxRule (fun _ _ ↦ rfl) 1 (2 * m + 1)
    · have hw := receivedWork_le_of_not_run B0 S₀ 1 (2 * m + 1) (6 * m + 4) (6 * m + 4)
        (fun _ _ h2 ↦ absurd h2 (by omega))
      rw [B0_rel1] at hw
      exact ⟨by rw [B0_rel1]; omega, by rw [B0_dl1]; omega, by rw [B0_C1]; omega⟩
    · intro j' q' hl
      fin_cases j'
      · exact absurd hl (hn0 (by omega) q')
      · decide
      · decide
  · change S₀ (6 * m + 5) = some 2
    have hn1 : ∀ q', ¬ IsLive B0 S₀ 1 q' (6 * m + 5) := by
      intro q' hl
      unfold IsLive at hl
      obtain ⟨h1, h2, hw⟩ := hl
      rw [B0_rel1] at h1
      rw [B0_dl1] at h2
      have hq : q' = 2 * m + 1 := by omega
      have hw' := le_receivedWork_of_run B0 S₀ 1 q' (6 * m + 5) (6 * m + 4) (6 * m + 5)
        (by rw [B0_rel1]; omega) (by omega) (by rw [B0_dl1]; omega) (fun s' hs1 hs2 ↦ by
          rw [show s' = 6 * m + 4 by omega, hih 4 (by omega)]
          decide)
      rw [B0_C1] at hw
      omega
    apply sched_eq_of_least B0 idxRule (fun _ _ ↦ rfl) 2 m
    · have hw := receivedWork_le_of_not_run B0 S₀ 2 m (6 * m + 5) (6 * m + 5)
        (fun _ _ h2 ↦ absurd h2 (by omega))
      rw [B0_rel2] at hw
      exact ⟨by rw [B0_rel2]; omega, by rw [B0_dl2]; omega, by rw [B0_C2]; omega⟩
    · intro j' q' hl
      fin_cases j'
      · exact absurd hl (hn0 (by omega) q')
      · exact absurd hl (hn1 q')
      · decide

private theorem B0_ok0 (k : ℕ) : ¬ RequestOverflow B0 S₀ 0 k := by
  unfold RequestOverflow
  rw [not_lt, B0_C0]
  have hw := le_receivedWork_of_run B0 S₀ 0 k (deadline B0 0 k) (6 * k) (6 * k + 3)
    (by rw [B0_rel0]; omega) (by rw [B0_dl0]; omega) (by rw [B0_dl0]; omega)
    (fun s hs1 hs2 ↦ by
      rw [B0_sched, show pat (s % 6) = 0 by simp [pat, show s % 6 < 3 by omega]])
  omega

private theorem B0_ok1 (k : ℕ) : ¬ RequestOverflow B0 S₀ 1 k := by
  unfold RequestOverflow
  rw [not_lt, B0_C1]
  obtain ⟨n, rfl | rfl⟩ : ∃ n, k = 2 * n ∨ k = 2 * n + 1 := ⟨k / 2, by omega⟩
  · have hw := le_receivedWork_of_run B0 S₀ 1 (2 * n) (deadline B0 1 (2 * n))
      (6 * n + 3) (6 * n + 4) (by rw [B0_rel1]; omega) (by rw [B0_dl1]; omega)
      (by rw [B0_dl1]; omega) (fun s hs1 hs2 ↦ by
        rw [B0_sched, show s % 6 = 3 by omega]
        decide)
    omega
  · have hw := le_receivedWork_of_run B0 S₀ 1 (2 * n + 1) (deadline B0 1 (2 * n + 1))
      (6 * n + 4) (6 * n + 5) (by rw [B0_rel1]; omega) (by rw [B0_dl1]; omega)
      (by rw [B0_dl1]; omega) (fun s hs1 hs2 ↦ by
        rw [B0_sched, show s % 6 = 4 by omega]
        decide)
    omega

private theorem B0_ok2 (k : ℕ) : ¬ RequestOverflow B0 S₀ 2 k := by
  unfold RequestOverflow
  rw [not_lt, B0_C2]
  have hw := le_receivedWork_of_run B0 S₀ 2 k (deadline B0 2 k) (6 * k + 5) (6 * k + 6)
    (by rw [B0_rel2]; omega) (by rw [B0_dl2]; omega) (by rw [B0_dl2]; omega)
    (fun s hs1 hs2 ↦ by
      rw [B0_sched, show s % 6 = 5 by omega]
      decide)
  omega

private theorem B0_feasible : Feasible B0 S₀ := by
  intro i k
  fin_cases i
  · exact B0_ok0 k
  · exact B0_ok1 k
  · exact B0_ok2 k

/-- Two examples distinguishing feasibility for every phase vector from feasibility at a
single phase vector. Priorities are fixed in the listed order, highest first, and a task triple
is (run-time, period, phase).

1. For $(2,5,0),(1,2,0),(1,5,0)$ the second task's first request overflows, and the third task's
   requests at times $0$ and $5$ have response times $4$ and $5$, respectively.
2. For $(3,6,0),(1,3,1),(1,6,5)$ the schedule is feasible. Keeping the run-times and periods
   and varying all three phases, whenever a request of the first task is released together
   with a request of the second task, that second-task request overflows.

Liu and Layland do not prove these two examples; they are calculations in the dropping
slot model rather than examples from the continuous-time source. -/
public theorem critical_instant_feasibility_examples :
    let rule : PriorityRule (Fin 3) (Fin 3) := fun i _ ↦ i
    let A : TaskSet (Fin 3) :=
      ![⟨2, 5, 0, by decide, by decide⟩, ⟨1, 2, 0, by decide, by decide⟩,
        ⟨1, 5, 0, by decide, by decide⟩]
    let B : (Fin 3 → ℕ) → TaskSet (Fin 3) := fun φ ↦
      ![⟨3, 6, φ 0, by decide, by decide⟩, ⟨1, 3, φ 1, by decide, by decide⟩,
        ⟨1, 6, φ 2, by decide, by decide⟩]
    let B₀ := B ![0, 1, 5]
    RequestOverflow A (produceSchedule A rule) 1 0 ∧
      responseTime A (produceSchedule A rule) 2 0 = some 4 ∧
      responseTime A (produceSchedule A rule) 2 1 = some 5 ∧
      Feasible B₀ (produceSchedule B₀ rule) ∧
      ∀ φ k l, release (B φ) 0 k = release (B φ) 1 l →
        RequestOverflow (B φ) (produceSchedule (B φ) rule) 1 l := by
  intro rule A B B₀
  exact ⟨A_overflow, A_resp0, A_resp1, B0_feasible, Bt_any⟩

end Cslib.Scheduling.RealTime
