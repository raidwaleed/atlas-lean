/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseTotalCompletionDefs
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Complexity.NPComplete.HPFolding.Encoder
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hardness of the two-machine unit no-wait job shop with release dates and total completion

We use the exact four-item packing instances arising from the reduction of three-colorability
in `MPMParallelTwoMachinesUnitChainsWeightedCompletion`, with the correctness and unary size
bounds from `HPFolding.Strips.input_spec` and `HPFolding.Strips.preparedGraph`. Single-operation
jobs reserve both machines between packing windows. Their total waiting time bounds the work
done in each gap, regardless of the order in which the scheduler serves them.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseTotalCompletion

open Finset
open MetaMathlibExt BitstringEncoding ComplexityTheory
open JobShopScheduling (Task taskLength taskProcessor)
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

private abbrev Job := List (ℕ × ℕ) × ℕ
private abbrev Shop := TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance
private abbrev Feasible := TwoMachineUnitNoWaitJobShopReleaseTotalCompletionFeasible
private abbrev Idx (i : Shop) := Fin (toJobShop i).2.1.length

private def jobAt (i : Shop) (j : Idx i) : Job := i.1.get (Fin.cast (by simp) j)

private theorem route_eq (i : Shop) (j : Idx i) :
    (toJobShop i).2.1.get j = (jobAt i j).1 := by simp [jobAt]

private def machine (a : Job) (k : ℕ) : ℕ := (a.1.getD k (0, 0)).2

private def Plan {α : Type} [Fintype α] (J : α → Job) (K : ℕ) (s : α → ℕ) : Prop :=
  (∀ i, (J i).2 ≤ s i) ∧
  (∀ i j k l, k < (J i).1.length → l < (J j).1.length → s i + k = s j + l →
    machine (J i) k = machine (J j) l → i = j) ∧
  (∑ i, (s i + (J i).1.length)) ≤ K

private theorem task_data {i : Shop} (hw : WellFormed i) (j : Idx i)
    (k : Fin ((toJobShop i).2.1.get j).length) :
    taskLength (toJobShop i) ⟨j, k⟩ = 1 ∧
      taskProcessor (toJobShop i) ⟨j, k⟩ = machine (jobAt i j) k.val := by
  obtain ⟨k, hk⟩ := k
  have hr := route_eq i j
  have hj : jobAt i j ∈ i.1 := List.get_mem ..
  have hk' : k < (jobAt i j).1.length := by rwa [← hr]
  have h1 := hw.2 _ hj _ (List.getElem_mem hk')
  simpa only [taskLength, taskProcessor, machine, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk', Option.getD_some, List.get_eq_getElem,
    show (toJobShop i).2.1[j.val] = (jobAt i j).1 from hr, and_true] using h1

private theorem finish_eq {i : Shop} (hw : WellFormed i) (σ : Task (toJobShop i) → ℕ)
    (j : Idx i) (s : ℕ) (hs : ∀ k, σ ⟨j, k⟩ = s + k.val) :
    completionTime i σ j = s + (jobAt i j).1.length := by
  rw [← route_eq]
  have hp := List.length_pos_iff.mpr (hw.1.2.1 _ (List.get_mem _ j))
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    rw [hs, (task_data hw j k).1]
    omega
  · let k : Fin ((toJobShop i).2.1.get j).length := ⟨_ - 1, Nat.pred_lt hp.ne'⟩
    apply le_trans _ (le_sup (f := fun r => σ ⟨j, r⟩ + taskLength (toJobShop i) ⟨j, r⟩)
      (mem_univ k))
    rw [hs, (task_data hw j k).1]
    dsimp [k]
    omega

-- Index jobs by any convenient type. Unit durations and no-wait leave only one start per job.
private theorem plan_iff {i : Shop} (hw : WellFormed i) {α : Type} [Fintype α]
    (e : α ≃ Idx i) (J : α → Job) (he : ∀ a, jobAt i (e a) = J a) :
    Feasible i ↔ ∃ s, Plan J i.2 s := by
  have hlen (a : α) : ((toJobShop i).2.1.get (e a)).length = (J a).1.length := by
    rw [route_eq, he]
  constructor
  · rintro ⟨σ, hinj, -, hchain, hrel, hK⟩
    have pos (j : Idx i) := List.length_pos_iff.mpr (hw.1.2.1 _ (List.get_mem _ j))
    let u (j : Idx i) := σ ⟨j, ⟨0, pos j⟩⟩
    have hu (j : Idx i) (k : Fin ((toJobShop i).2.1.get j).length) : σ ⟨j, k⟩ = u j + k.val := by
      rcases k with ⟨k, hk⟩
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [hchain j ⟨k, by omega⟩ _ rfl, (task_data hw j _).1, ih]
        rfl
    refine ⟨u ∘ e, fun a => ?_, ?_, ?_⟩
    · rw [← he]; exact hrel (e a) ⟨0, pos _⟩
    · intro a b k l hk hl ht hm
      let x : Fin ((toJobShop i).2.1.get (e a)).length := ⟨k, by rwa [hlen]⟩
      let y : Fin ((toJobShop i).2.1.get (e b)).length := ⟨l, by rwa [hlen]⟩
      apply e.injective
      exact congrArg Sigma.fst (hinj ⟨e a, x⟩ ⟨e b, y⟩
        (by rw [(task_data hw _ _).2, (task_data hw _ _).2, he, he]; exact hm)
        (by rw [hu, hu]; exact ht))
    · rw [← e.sum_comp (completionTime i σ)] at hK
      simpa only [fun a => finish_eq hw σ (e a) (u (e a)) (hu _), he, Function.comp_apply] using hK
  · rintro ⟨s, hr, hc, hK⟩
    let σ (t : Task (toJobShop i)) := s (e.symm t.1) + t.2.val
    refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨j, k⟩ ⟨j', l⟩ hm ht
      rw [(task_data hw _ _).2, (task_data hw _ _).2] at hm
      have hj (j : Idx i) : J (e.symm j) = jobAt i j := by rw [← he, e.apply_symm_apply]
      have eq := hc (e.symm j) (e.symm j') k.val l.val
        (by rw [hj, ← route_eq]; exact k.isLt) (by rw [hj, ← route_eq]; exact l.isLt) ht
        (by rwa [hj, hj])
      obtain rfl := e.symm.injective eq
      have : k = l := Fin.ext (Nat.add_left_cancel ht)
      rw [this]
    · rintro _ ⟨j, k⟩ _ ht
      rw [(task_data hw _ _).1]; exact ht
    · intro j k l hl
      rw [(task_data hw _ _).1]; dsimp [σ]; omega
    · intro j k
      have h := hr (e.symm j)
      rw [← he, e.apply_symm_apply] at h
      exact le_trans h (Nat.le_add_right ..)
    · rw [← e.sum_comp (completionTime i σ)]
      simpa only [fun a => finish_eq hw σ (e a) (s a) (by simp [σ]), he] using hK

/-! ### The calendar -/

private def scale (p : ℕ) := 32 * (p + 1) * (p + 1)
private def width (p B : ℕ) := scale p * (4 * (B + 1) + B)
private def span (p w : ℕ) := p * (5 * w)
private def slack (p w : ℕ) := 4 * p * span p w
private def horizon (p w : ℕ) := slack p w + span p w + 2 * w
private def size (p B a : ℕ) := scale p * (a + (B + 1))

-- In an open window one lane is free: machine 1 at even times, 2 at odd times.
private def free (p w t : ℕ) : Prop := t < span p w ∧ t % (5 * w) < w
private instance instDecidableFree (p w t : ℕ) : Decidable (free p w t) := by
  unfold free; infer_instance

private abbrev Slot := ℕ × ℕ
private def reserved (p w t : ℕ) : List Slot :=
  if free p w t then [(t, 2 - t % 2)] else [(t, 1), (t, 2)]
private def slots (p w : ℕ) := (List.range (horizon p w)).flatMap (reserved p w)
private def item (d : ℕ) : Job := ((List.range d).map fun k => (1, k % 2 + 1), 0)
private def filler (x : Slot) : Job := ([(1, x.2)], x.1)
private def baseline (fs : List Slot) := (fs.map fun x => x.1 + 1).sum
private def make (ds : List ℕ) (fs : List Slot) (S : ℕ) : Shop :=
  (ds.map item ++ fs.map filler, baseline fs + S)
private def calendar (p B : ℕ) (as : List ℕ) :=
  make (as.map (size p B)) (slots p (width p B)) (slack p (width p B))

private theorem scale_pos (p : ℕ) : 0 < scale p := by unfold scale; positivity
private theorem scale_le (p B : ℕ) : scale p ≤ width p B :=
  Nat.le_mul_of_pos_right _ (by omega)
private theorem scale_size (p B a : ℕ) : scale p ≤ size p B a :=
  Nat.le_mul_of_pos_right _ (by omega)
private theorem slack_lt {p w : ℕ} (hw : 0 < w) : slack p w < w * scale p := by
  unfold slack span scale
  nlinarith [Nat.zero_le (p * p * w), Nat.zero_le (p * w)]

private theorem reserved_mem {p w t : ℕ} {x : Slot} (h : x ∈ reserved p w t) :
    x.1 = t ∧ 1 ≤ x.2 ∧ x.2 ≤ 2 ∧ (free p w t → x.2 = 2 - t % 2) := by
  unfold reserved at h
  split at h
  · simp only [List.mem_singleton] at h
    subst x; dsimp; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp_all

private theorem slots_nodup (p w : ℕ) : (slots p w).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun t _ => by unfold reserved; split <;> simp, List.pairwise_lt_range.imp ?_⟩
  intro t u htu x hx hy
  exact htu.ne ((reserved_mem hx).1.symm.trans (reserved_mem hy).1)

private theorem slot_spec {p w : ℕ} {x : Slot} (hx : x ∈ slots p w) :
    1 ≤ x.2 ∧ x.2 ≤ 2 ∧ (free p w x.1 → x.2 = 2 - x.1 % 2) := by
  obtain ⟨t, -, hm⟩ := List.mem_flatMap.mp hx
  rw [(reserved_mem hm).1]; exact (reserved_mem hm).2

private theorem well {ds : List ℕ} (hd : ∀ d ∈ ds, 0 < d) (p w S : ℕ) :
    WellFormed (make ds (slots p w) S) := by
  have h : ∀ j ∈ (make ds (slots p w) S).1,
      j.1 ≠ [] ∧ (∀ t ∈ j.1, 1 ≤ t.2 ∧ t.2 ≤ 2 ∧ t.1 = 1) ∧
        j.1.IsChain (fun t u => t.2 ≠ u.2) := by
    intro j hj
    rcases List.mem_append.mp hj with hi | hf
    · obtain ⟨d, hm, rfl⟩ := List.mem_map.mp hi
      refine ⟨List.length_pos_iff.mp (by simpa [item] using hd d hm), ?_, ?_⟩
      · intro t ht
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
        dsimp; omega
      · rw [List.isChain_iff_getElem]
        intro i hi
        simp [item]; omega
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
      simp [filler, (slot_spec hx).1, (slot_spec hx).2.1]
  refine ⟨⟨Nat.zero_lt_succ _, ?_, ?_, ?_, Nat.zero_lt_succ _⟩,
    fun j hj t ht => ((h j hj).2.1 t ht).2.2⟩
  · intro l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    exact (h j hj).1
  · intro l hl t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    exact ⟨((h j hj).2.1 t ht).1, ((h j hj).2.1 t ht).2.1⟩
  · intro l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    exact (h j hj).2.2

private theorem sum_get {α : Type} (l : List α) (f : α → ℕ) :
    (∑ i, f (l.get i)) = (l.map f).sum := by
  rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

private abbrev Label (ds : List ℕ) (fs : List Slot) := Fin ds.length ⊕ Fin fs.length
private def jobs (ds : List ℕ) (fs : List Slot) : Label ds fs → Job :=
  Sum.elim (fun i => item (ds.get i)) (fun j => filler (fs.get j))

private theorem indexed {ds : List ℕ} {fs : List Slot} {S : ℕ} (hw : WellFormed (make ds fs S)) :
    Feasible (make ds fs S) ↔ ∃ s, Plan (jobs ds fs) (baseline fs + S) s := by
  let e : Label ds fs ≃ Idx (make ds fs S) :=
    finSumFinEquiv.trans (finCongr (by simp [make]))
  apply plan_iff hw e
  rintro (i | j)
  · change (ds.map item ++ fs.map filler)[i.val]'(by simp; omega) = item (ds.get i)
    rw [List.getElem_append_left (by simp), List.getElem_map]; rfl
  · change (ds.map item ++ fs.map filler)[ds.length + j.val]'(by simp) = filler (fs.get j)
    rw [List.getElem_append_right (by simp)]
    simp

@[simp] private theorem item_length (d : ℕ) : (item d).1.length = d := by simp [item]
private theorem item_mac {k d : ℕ} (h : k < d) : machine (item d) k = k % 2 + 1 := by
  simp [machine, item, List.getD_eq_getElem?_getD, h]
@[simp] private theorem filler_mac (x : Slot) : machine (filler x) 0 = x.2 := rfl

private theorem cost {ds : List ℕ} {fs : List Slot} (s : Label ds fs → ℕ)
    (hr : ∀ j, (jobs ds fs j).2 ≤ s j) :
    (∑ j, (s j + (jobs ds fs j).1.length)) = baseline fs +
      ((∑ i, (s (.inl i) + ds.get i)) + ∑ j, (s (.inr j) - (fs.get j).1)) := by
  rw [Fintype.sum_sum_type, baseline, ← sum_get, add_left_comm, ← sum_add_distrib]
  congr 1
  · simp [jobs]
  · apply sum_congr rfl
    intro j _
    have h : (fs.get j).1 ≤ s (.inr j) := hr (.inr j)
    change s (.inr j) + 1 = _
    omega

/-! ### Delay and interval capacity -/

private def work {α : Type} [Fintype α] (d u : α → ℕ) (t : ℕ) :=
  ∑ i, if u i ≤ t ∧ t < u i + d i then 1 else 0

private def backlog (fs : List Slot) (v : Fin fs.length → ℕ) (b : ℕ) :=
  ∑ j, if (fs.get j).1 < b ∧ b ≤ v j then 1 else 0

-- A filler released at r and served at v contributes once to every cut in (r,v].
private theorem light_cut {p w : ℕ} (hw : 0 < w) {fs : List Slot} (v : Fin fs.length → ℕ)
    (hv : (∑ j, (v j - (fs.get j).1)) ≤ slack p w) (b : ℕ) :
    ∃ c ∈ Ico b (b + w), backlog fs v c < scale p := by
  have h : (∑ c ∈ Ico b (b + w), backlog fs v c) ≤ ∑ j, (v j - (fs.get j).1) := by
    unfold backlog
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    rw [sum_boole, Nat.cast_id, ← Nat.card_Ioc]
    exact card_le_card (fun _ ht => mem_Ioc.mpr (mem_filter.mp ht).2)
  by_contra! hbad
  have hle := (sum_le_sum hbad).trans (h.trans hv)
  simp only [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, smul_eq_mul] at hle
  exact (slack_lt hw).not_ge hle

private theorem releases {p w t : ℕ} (ht : t < horizon p w) :
    (∑ j, if ((slots p w).get j).1 = t then 1 else 0) + (if free p w t then 1 else 0) = 2 := by
  let F (x : Slot) : ℕ := if x.1 = t then 1 else 0
  have h (u : ℕ) : ((reserved p w u).map F).sum =
      if u = t then (if free p w u then 1 else 2) else 0 := by
    unfold reserved; split <;> split <;> simp_all [F]
  rw [sum_get (slots p w) F]
  rw [slots, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  simp only [Function.comp_def, h]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, sum_ite_eq', ite_eq_left
    (mem_range.mpr ht)]
  split <;> rfl

private theorem capacity {p w : ℕ} {ds : List ℕ} {K : ℕ}
    {s : Label ds (slots p w) → ℕ} (hs : Plan (jobs ds (slots p w)) K s) (t : ℕ) :
    work ds.get (fun i => s (.inl i)) t + (∑ j, if s (.inr j) = t then 1 else 0) ≤ 2 := by
  let J := jobs ds (slots p w)
  let A := univ.filter fun i => s i ≤ t ∧ t < s i + (J i).1.length
  have h : A.card ≤ (Icc 1 2).card := by
    apply card_le_card_of_injOn fun i => machine (J i) (t - s i)
    · intro i hi
      obtain ⟨h1, h2⟩ := (mem_filter.mp hi).2
      rw [SetLike.mem_coe, mem_Icc]
      dsimp only
      cases i with
      | inl i =>
        change t < s (.inl i) + (item (ds.get i)).1.length at h2
        rw [item_length] at h2
        rw [show J (.inl i) = item (ds.get i) from rfl, item_mac (by omega)]
        omega
      | inr j =>
        change t < s (.inr j) + 1 at h2
        rw [show t - s (.inr j) = 0 by omega]
        have hm := slot_spec (List.get_mem (slots p w) j)
        exact ⟨hm.1, hm.2.1⟩
    · intro i hi j hj he
      obtain ⟨h1, h2⟩ := (mem_filter.mp hi).2
      obtain ⟨h3, h4⟩ := (mem_filter.mp hj).2
      exact hs.2.1 i j _ _ (by change _ < (J i).1.length; omega)
        (by change _ < (J j).1.length; omega) (by omega) he
  have he : (∑ i, if s i ≤ t ∧ t < s i + (J i).1.length then 1 else 0) ≤ 2 := by
    rw [sum_boole, Nat.cast_id]; exact h
  rw [Fintype.sum_sum_type] at he
  have hf (j) : (s (.inr j) ≤ t ∧ t < s (.inr j) + 1) ↔ s (.inr j) = t := by omega
  simpa only [work, J, jobs, Sum.elim_inl, Sum.elim_inr, item_length,
    show ∀ x, (filler x).1.length = 1 from fun _ => rfl, hf] using he

-- This inequality does not require priority or a service order among fillers.
private theorem volume_bound {p w K : ℕ} {ds : List ℕ} {s : Label ds (slots p w) → ℕ}
    (hs : Plan (jobs ds (slots p w)) K s) {a b : ℕ} (hb : b ≤ horizon p w) :
    (∑ t ∈ Ico a b, work ds.get (fun i => s (.inl i)) t) ≤
      (∑ t ∈ Ico a b, if free p w t then 1 else 0) +
        backlog (slots p w) (fun j => s (.inr j)) b := by
  let fs := slots p w
  let v := fun j : Fin fs.length => s (.inr j)
  have h : (∑ t ∈ Ico a b, ∑ j, if (fs.get j).1 = t then 1 else 0) ≤
      (∑ t ∈ Ico a b, ∑ j, if v j = t then 1 else 0) + backlog fs v b := by
    unfold backlog
    rw [sum_comm, sum_comm (s := Ico a b), ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hr : (fs.get j).1 ≤ v j := hs.1 (.inr j)
    rw [sum_ite_eq, sum_ite_eq]
    simp only [mem_Ico]
    split_ifs <;> omega
  have hcap := sum_le_sum (s := Ico a b) fun t _ => capacity hs t
  have hrel := sum_congr (s₁ := Ico a b) rfl fun t ht =>
    releases (p := p) (w := w) ((mem_Ico.mp ht).2.trans_le hb)
  rw [sum_add_distrib] at hcap hrel
  dsimp only [fs, v] at h
  omega

/-! ### Separating the windows -/

private def cut (p w j : ℕ) := if j = p then slack p w + span p w else j * (5 * w) - 3 * w

private theorem free_iff {p w t : ℕ} (hw : 0 < w) :
    free p w t ↔ ∃ i < p, i * (5 * w) ≤ t ∧ t < i * (5 * w) + w := by
  have hd : 0 < 5 * w := by omega
  constructor
  · intro h
    have hq := Nat.div_add_mod t (5 * w)
    refine ⟨t / (5 * w), (Nat.div_lt_iff_lt_mul hd).mpr h.1, Nat.div_mul_le_self .., ?_⟩
    rw [Nat.mul_comm] at hq
    have := h.2
    omega
  · rintro ⟨i, hi, hl, hr⟩
    have hm := Nat.mul_le_mul_right (5 * w) hi
    rw [Nat.succ_mul] at hm
    refine ⟨by unfold span; omega, ?_⟩
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hl
    rw [hu, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem free_between {p w j b t : ℕ} (hw : 0 < w) (hj : j < p)
    (hb : b ≤ cut p w (j + 1) + 2 * w) (ht : cut p w j ≤ t) (ht' : t < b)
    (hf : free p w t) : t ∈ Ico (j * (5 * w)) (j * (5 * w) + w) := by
  obtain ⟨i, hi, hl, hr⟩ := (free_iff hw).mp hf
  have he : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have hm := Nat.mul_le_mul_right (5 * w) h
      rw [Nat.succ_mul] at hm
      rw [cut, ite_eq_right hj.ne] at ht
      omega
    · exact h
    · have hm := Nat.mul_le_mul_right (5 * w) h
      rw [cut, ite_eq_right (by omega)] at hb
      rw [Nat.succ_mul] at hm hb
      omega
  subst i; exact mem_Ico.mpr ⟨hl, hr⟩

private theorem work_ge {α : Type} [Fintype α] (d u : α → ℕ) {a b : ℕ} (A : Finset α)
    (h : ∀ i ∈ A, a ≤ u i ∧ u i + d i ≤ b) :
    ∑ i ∈ A, d i ≤ ∑ t ∈ Ico a b, work d u t := by
  unfold work
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset (subset_univ A))
  apply sum_le_sum
  intro i hi
  rw [sum_boole, Nat.cast_id]
  conv_lhs => rw [← Nat.add_sub_cancel_left (u i) (d i), ← Nat.card_Ico]
  apply card_le_card
  intro t ht
  exact mem_filter.mpr ⟨Ico_subset_Ico (h i hi).1 (h i hi).2 ht, mem_Ico.mp ht⟩

private theorem no_cross {α : Type} [Fintype α] {d u : α → ℕ} {D q a b : ℕ}
    (h : (∑ t ∈ Ico a b, work d u t) < D) (ha : a + D ≤ q) (hb : q + D ≤ b)
    (hd : ∀ i, D ≤ d i) (i : α) (hi : u i < q) : u i + d i ≤ q := by
  by_contra! hn
  have hle : D ≤ ∑ t ∈ Ico a b, work d u t := by
    unfold work
    rw [sum_comm]
    refine le_trans ?_ (single_le_sum (f := fun j => ∑ t ∈ Ico a b,
      if u j ≤ t ∧ t < u j + d j then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ i))
    rw [sum_boole, Nat.cast_id]
    let z := max a (u i)
    have hz : D = (Ico z (z + D)).card := by simp
    rw [hz]
    apply card_le_card
    intro t ht
    have := hd i
    simp only [mem_Ico, z, mem_filter] at ht ⊢
    omega
  exact h.not_ge hle

private theorem assign {p w : ℕ} (hp : 0 < p) {x y : ℕ} (hxy : x < y) (hy : y ≤ slack p w)
    (hc : ∀ j, j + 1 < p → x < cut p w (j + 1) → y ≤ cut p w (j + 1)) :
    ∃ j : Fin p, cut p w j.val ≤ x ∧ y ≤ cut p w (j.val + 1) := by
  have h : ∃ k, k ≤ p ∧ x < cut p w k := ⟨p, le_rfl, by simp [cut]; omega⟩
  obtain ⟨hk, ht⟩ := Nat.find_spec h
  have hmin {m : ℕ} (hl : m < Nat.find h) := Nat.find_min h hl
  cases e : Nat.find h with
  | zero => rw [e, cut, ite_eq_right hp.ne] at ht; simp at ht
  | succ j =>
    rw [e] at hk ht hmin
    refine ⟨⟨j, hk⟩, le_of_not_gt (fun hx => hmin (Nat.lt_succ_self j) ⟨by omega, hx⟩), ?_⟩
    change y ≤ cut p w (j + 1)
    rcases hk.eq_or_lt with he | hl
    · rw [he, cut, ite_eq_left rfl]; omega
    exact hc j hl ht

/-! ### Scheduling a packing -/

-- Put items in index order in each window. The offsets and window starts are even.
private theorem lay_out {p w : ℕ} (hw : 0 < w) (hew : 2 ∣ w) (ds : List ℕ)
    (hd : ∀ i, 2 ∣ ds.get i) (bin : Fin ds.length → Fin p)
    (hsum : ∀ j, (∑ i ∈ univ.filter (fun i => bin i = j), ds.get i) = w) :
    ∃ u : Fin ds.length → ℕ, (∀ i, u i + ds.get i ≤ span p w) ∧
      (∀ i k, k < ds.get i → free p w (u i + k) ∧ (u i + k) % 2 = k % 2) ∧
      ∀ i j k l, k < ds.get i → l < ds.get j → u i + k = u j + l → i = j := by
  let A i := univ.filter fun r => bin r = bin i ∧ r < i
  let u i := (bin i).val * (5 * w) + ∑ r ∈ A i, ds.get r
  have lo (i) : (bin i).val * (5 * w) ≤ u i := Nat.le_add_right ..
  have hstep (i) : u i + ds.get i = (bin i).val * (5 * w) + ∑ r ∈ insert i (A i), ds.get r := by
    rw [sum_insert (by simp [A])]; unfold u; omega
  have hi (i) : u i + ds.get i ≤ (bin i).val * (5 * w) + w := by
    rw [hstep]
    apply Nat.add_le_add_left
    rw [← hsum (bin i)]
    apply sum_le_sum_of_subset
    intro r hr
    simp only [mem_insert, A, mem_filter, mem_univ, true_and] at hr ⊢
    rcases hr with rfl | hr
    · rfl
    · exact hr.1
  have sep {i j} (h : (bin i).val < (bin j).val) : u i + ds.get i ≤ u j := by
    have hm := Nat.mul_le_mul_right (5 * w) h
    rw [Nat.succ_mul] at hm
    have := hi i; have := lo j; omega
  have same {i j} (he : bin i = bin j) (hlt : i < j) : u i + ds.get i ≤ u j := by
    rw [hstep, he]
    apply Nat.add_le_add_left
    apply sum_le_sum_of_subset
    intro r hr
    simp only [mem_insert, A, mem_filter, mem_univ, true_and] at hr ⊢
    rcases hr with rfl | hr
    · exact ⟨he, hlt⟩
    · exact ⟨hr.1.trans he, hr.2.trans hlt⟩
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i
    have hm := Nat.mul_le_mul_right (5 * w) (bin i).isLt
    rw [Nat.succ_mul] at hm
    unfold span; have := hi i; omega
  · intro i k hk
    have := hi i
    have he : 2 ∣ u i := dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hew _) _)
      (Finset.dvd_sum (fun r _ => hd r))
    exact ⟨(free_iff hw).mpr ⟨_, (bin i).isLt, (lo i).trans (Nat.le_add_right ..), by omega⟩,
      by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd he, zero_add, Nat.mod_mod]⟩
  · intro i j k l hk hl ht
    rcases lt_trichotomy (bin i) (bin j) with h | h | h
    · have := sep h; omega
    · rcases lt_trichotomy i j with h' | h' | h'
      · have := same h h'; omega
      · exact h'
      · have := same h.symm h'; omega
    · have := sep h; omega

private theorem fill_windows {p w : ℕ} {ds : List ℕ} (hn : ds.length = 4 * p)
    (hw : WellFormed (make ds (slots p w) (slack p w))) (u : Fin ds.length → ℕ)
    (hu : ∀ i, u i + ds.get i ≤ span p w)
    (hf : ∀ i k, k < ds.get i → free p w (u i + k) ∧ (u i + k) % 2 = k % 2)
    (hi : ∀ i j k l, k < ds.get i → l < ds.get j → u i + k = u j + l → i = j) :
    Feasible (make ds (slots p w) (slack p w)) := by
  let fs := slots p w
  let s : Label ds fs → ℕ := Sum.elim u (fun j => (fs.get j).1)
  have hr (j) : (jobs ds fs j).2 ≤ s j := by
    cases j with | inl => exact Nat.zero_le _ | inr => exact le_rfl
  have diff (i : Fin ds.length) (j : Fin fs.length) (k l : ℕ) (hk : k < (ds.get i))
      (hl : l < 1) (ht : u i + k = (fs.get j).1 + l) :
      machine (item (ds.get i)) k ≠ machine (filler (fs.get j)) l := by
    obtain rfl : l = 0 := by omega
    rw [item_mac hk, filler_mac]
    rw [Nat.add_zero] at ht
    obtain ⟨ho, he⟩ := hf i k hk
    rw [ht] at ho he
    rw [(slot_spec (List.get_mem fs j)).2.2 ho]
    omega
  apply (indexed hw).mpr
  refine ⟨s, hr, ?_, ?_⟩
  · rintro (i | i) (j | j) k l hk hl ht hm
    · change k < (item (ds.get i)).1.length at hk
      change l < (item (ds.get j)).1.length at hl
      rw [item_length] at hk hl
      exact congrArg Sum.inl (hi i j k l hk hl ht)
    · change k < (item (ds.get i)).1.length at hk
      rw [item_length] at hk
      exact (diff i j k l hk hl ht hm).elim
    · change l < (item (ds.get j)).1.length at hl
      rw [item_length] at hl
      exact (diff j i l k hl hk ht.symm hm.symm).elim
    · change k < 1 at hk
      change l < 1 at hl
      obtain rfl : k = 0 := by omega
      obtain rfl : l = 0 := by omega
      exact congrArg Sum.inr ((List.nodup_iff_injective_get.mp (slots_nodup p w))
        (Prod.ext ht hm))
  · rw [cost s hr]
    have h := sum_le_sum (s := univ) fun i _ => hu i
    simpa [s, fs, slack, hn] using h

private theorem bin_to_schedule {p B : ℕ} {as : List ℕ} (hn : as.length = 4 * p)
    (hw : WellFormed (calendar p B as)) (hb : ExactFourBin p B as) :
    Feasible (calendar p B as) := by
  obtain ⟨bin, hc, ht⟩ := hb
  let ds := as.map (size p B)
  let e : Fin ds.length ≃ Fin as.length := finCongr (by simp [ds])
  have hg (i) : ds.get i = size p B (as.get (e i)) := by simp [e, ds]
  have hsum (j : Fin p) : (∑ i ∈ univ.filter (fun i => bin (e i) = j), ds.get i) = width p B := by
    have h : (∑ i ∈ univ.filter (fun i => bin i = j), size p B (as.get i)) = width p B := by
      unfold size width
      rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hc, ht, Nat.add_comm B]
    rw [sum_filter, ← e.sum_comp] at h
    rw [sum_filter]; simpa only [hg] using h
  have he : 2 ∣ scale p := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have hd (i) : 2 ∣ ds.get i := by rw [hg]; exact dvd_mul_of_dvd_left he _
  obtain ⟨u, hu, hf, hi⟩ := lay_out ((scale_pos p).trans_le (scale_le p B))
    (dvd_mul_of_dvd_left he _) ds hd (bin ∘ e) hsum
  exact fill_windows (by simp [hn]) hw u hu hf hi

-- Each window has an averaging interval of length w in the following fully reserved gap.
-- The last such interval starts after every item must have finished.
private theorem extract {p w : ℕ} (hp : 0 < p) (hw : scale p ≤ w) {ds : List ℕ}
    (hd : ∀ i, scale p ≤ ds.get i)
    {s : Label ds (slots p w) → ℕ}
    (hs : Plan (jobs ds (slots p w)) (baseline (slots p w) + slack p w) s) :
    ∃ bin : Fin ds.length → Fin p, ∀ j,
      (∑ i ∈ univ.filter (fun i => bin i = j), ds.get i) < w + scale p := by
  let u := fun i : Fin ds.length => s (.inl i)
  let v := fun j : Fin (slots p w).length => s (.inr j)
  have hpw := (scale_pos p).trans_le hw
  have hK := hs.2.2
  rw [cost s hs.1, Nat.add_le_add_iff_left] at hK
  have hv : (∑ j, (v j - ((slots p w).get j).1)) ≤ slack p w :=
    (Nat.le_add_left ..).trans hK
  have hu (i) : u i + ds.get i ≤ slack p w :=
    (single_le_sum (f := fun i => u i + ds.get i) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      ((Nat.le_add_right ..).trans hK)
  have light (j : ℕ) (hj : j < p) : ∃ b, cut p w (j + 1) + w ≤ b ∧
      b ≤ cut p w (j + 1) + 2 * w ∧ ∀ a,
      (∑ t ∈ Ico a b, work ds.get u t) <
        (∑ t ∈ Ico a b, if free p w t then 1 else 0) + scale p := by
    obtain ⟨b, hb, hl⟩ := light_cut hpw v hv (cut p w (j + 1) + w)
    rw [mem_Ico] at hb
    have hcut : cut p w (j + 1) ≤ slack p w + span p w := by
      have hm : (j + 1) * (5 * w) ≤ span p w := Nat.mul_le_mul_right _ hj
      unfold cut; split <;> omega
    exact ⟨b, hb.1, by omega, fun a => (volume_bound hs (a := a) (b := b)
      (by unfold horizon; omega)).trans_lt (Nat.add_lt_add_left hl _)⟩
  have place (i) : ∃ j : Fin p, cut p w j.val ≤ u i ∧ u i + ds.get i ≤ cut p w (j.val + 1) := by
    apply assign hp (Nat.lt_add_of_pos_right ((scale_pos _).trans_le (hd i))) (hu i)
    intro j hj
    have hj' : j < p := by omega
    obtain ⟨b, hl, hr, h⟩ := light j hj'
    let a := j * (5 * w) + w
    have ha : a + scale p ≤ cut p w (j + 1) := by
      rw [cut, ite_eq_right hj.ne, Nat.succ_mul]; unfold a; omega
    have hx : (∑ t ∈ Ico a b, if free p w t then 1 else 0) = 0 := by
      apply sum_eq_zero
      intro t ht
      obtain ⟨hl', hr'⟩ := mem_Ico.mp ht
      refine ite_eq_right (fun hf => ?_)
      have hc : cut p w j ≤ a := by rw [cut, ite_eq_right hj'.ne]; unfold a; omega
      exact (mem_Ico.mp (free_between hpw hj' hr (hc.trans hl') hr' hf)).2.not_ge hl'
    specialize h a
    rw [hx, zero_add] at h
    exact no_cross h ha (by omega) hd i
  choose bin hbin using place
  refine ⟨bin, fun j => ?_⟩
  obtain ⟨b, hl, hr, h⟩ := light j.val j.isLt
  have hopen : (∑ t ∈ Ico (cut p w j.val) b, if free p w t then 1 else 0) ≤ w := by
    rw [sum_boole, Nat.cast_id]
    have he : (Ico (j.val * (5 * w)) (j.val * (5 * w) + w)).card = w := by simp
    refine le_trans (card_le_card ?_) he.le
    intro t ht
    obtain ⟨ht, hf⟩ := mem_filter.mp ht
    exact free_between hpw j.isLt hr (mem_Ico.mp ht).1 (mem_Ico.mp ht).2 hf
  refine (work_ge ds.get u _ ?_).trans_lt ((h _).trans_le (Nat.add_le_add_right hopen _))
  intro i hi
  have hm := hbin i
  rw [(mem_filter.mp hi).2] at hm
  exact ⟨hm.1, hm.2.trans (by omega)⟩

-- The scale rounds strict excess below one unit down to zero. The offset B+1
-- prevents a fifth item from fitting; the total length forces equality throughout.
private theorem unpack {p B : ℕ} {as : List ℕ} (hn : as.length = 4 * p) (ht : as.sum = p * B)
    (bin : Fin as.length → Fin p)
    (h : ∀ j, (∑ i ∈ univ.filter (fun i => bin i = j), size p B (as.get i)) <
      width p B + scale p) : ExactFourBin p B as := by
  let A (j) := univ.filter fun i => bin i = j
  have cap (j) : (∑ i ∈ A j, as.get i) + (A j).card * (B + 1) ≤ 4 * (B + 1) + B := by
    have hh := h j
    unfold size width at hh
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← Nat.mul_succ] at hh
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hh)
  have hc (j) : (A j).card ≤ 4 := by
    by_contra! hgt
    have := Nat.mul_le_mul_right (B + 1) hgt
    have := cap j
    omega
  have he : ∀ j, (A j).card = 4 := by
    have ha := sum_fiberwise (univ : Finset (Fin as.length)) bin (fun _ => (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin, hn] at ha
    intro j
    refine (sum_eq_sum_iff_of_le (s := univ) (fun q _ => hc q)).mp ?_ j (mem_univ j)
    simpa [A, Nat.mul_comm] using ha
  refine ⟨bin, he, ?_⟩
  have hl (j) : (∑ i ∈ A j, as.get i) ≤ B := by
    have hh := cap j; rw [he] at hh; omega
  have ha := sum_fiberwise (univ : Finset (Fin as.length)) bin as.get
  have hu : (∑ i, as.get i) = p * B := by rw [← List.sum_ofFn, List.ofFn_get, ht]
  rw [hu] at ha
  intro j
  exact (sum_eq_sum_iff_of_le (s := univ) (fun q _ => hl q)).mp
    (by simpa [A] using ha) j (mem_univ j)

private theorem schedule_to_bin {p B : ℕ} {as : List ℕ} (hp : 0 < p) (hn : as.length = 4 * p)
    (ht : as.sum = p * B) (hw : WellFormed (calendar p B as))
    (hf : Feasible (calendar p B as)) : ExactFourBin p B as := by
  obtain ⟨s, hs⟩ := (indexed hw).mp hf
  have hd (i : Fin (as.map (size p B)).length) : scale p ≤ (as.map (size p B)).get i := by
    simp only [List.get_eq_getElem, List.getElem_map]; apply scale_size
  obtain ⟨bin, h⟩ := extract hp (scale_le p B) hd hs
  let e : Fin as.length ≃ Fin (as.map (size p B)).length := finCongr (by simp)
  apply unpack hn ht (bin ∘ e)
  intro j
  have h' := h j
  rw [sum_filter, ← e.sum_comp] at h'
  rw [sum_filter]
  simpa [e] using h'

/-! ### From unary four-item packing to scheduling -/

open HPFolding.Strips (Data Valid Prepared Unary Bits ofGraph input
  input_spec preparedGraph unpackGraph stream stream_graph ones)
open HPFolding.Strips.Unary (C)

private def shop (d : Data) : Shop := calendar d.p d.target d.items

private theorem shop_correct {d : Data} (h : Valid d) :
    ExactFourBin d.p d.target d.items ↔ WellFormed (shop d) ∧ Feasible (shop d) := by
  have hw : WellFormed (shop d) := by
    apply well
    intro t ht
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
    exact (scale_pos _).trans_le (scale_size _ _ _)
  rw [and_iff_right hw]
  exact ⟨bin_to_schedule h.count hw, schedule_to_bin h.pos h.count h.total hw⟩

-- A unary bound already encodes a list of the required length.
private theorem rawRange {α : Type} [BitstringEncoding α] {f : α → ℕ} (hf : Unary f) :
    PolyRaw (fun x => List.range (f x)) := by
  simpa only [ones, List.length_replicate] using
    (PolyRaw.range_length_comp (l := fun x => ones (f x)) hf)

private theorem rawItem {α : Type} [BitstringEncoding α] {f : α → ℕ} (hf : Unary f) :
    PolyRaw (fun x => item (f x)) := by
  have op : PolyRaw (fun z : α × ℕ => ((1 : ℕ), z.2 % 2 + 1)) :=
    (PolyRaw.const 1).pair ((BinaryNatGcd.mod2 PolyRaw.snd (.const 2)).natAdd (.const 1))
  exact (PolyRaw.listMap (f := fun _ k => (1, k % 2 + 1)) (rawRange hf) op).pair (.const 0)

private theorem rawOperations {α : Type} [BitstringEncoding α] {d : α → Data} (h : Prepared d)
    (hs : Unary (fun x => scale (d x).p)) :
    PolyRaw (fun x => ((d x).items.map (size (d x).p (d x).target)).map item) := by
  have len : Unary (fun z : α × Bits => size (d z.1).p (d z.1).target z.2.length) :=
    (hs.lift PolyRaw.fst).mul ((HPFolding.Strips.Unary.length PolyRaw.snd).add
      ((h.target.lift PolyRaw.fst).add (.C 1)))
  have encoded : PolyRaw (fun x => ((d x).items.map ones).map
      (fun a => item (size (d x).p (d x).target a.length))) :=
    PolyRaw.listMap (h := fun x => (d x).items.map ones)
      (f := fun x a => item (size (d x).p (d x).target a.length)) h.items (rawItem len)
  simpa only [List.map_map, Function.comp_def, ones, List.length_replicate] using encoded

private theorem rawShop {α : Type} [BitstringEncoding α] {d : α → Data} (h : Prepared d) :
    PolyRaw (fun x => shop (d x)) := by
  have hp := h.p
  have hb := h.target
  have hs : Unary (fun x => scale (d x).p) := by
    unfold scale
    exact ((C 32).mul (hp.add (.C 1))).mul (hp.add (.C 1))
  have hw : Unary (fun x => width (d x).p (d x).target) :=
    hs.mul (((C 4).mul (hb.add (.C 1))).add hb)
  have spanSize := hp.mul ((C 5).mul hw)
  have delay := ((C 4).mul hp).mul spanSize
  have total := (delay.add spanSize).add ((C 2).mul hw)
  have operations := rawOperations h hs
  have windows : PolyRaw (fun x => slots (d x).p (width (d x).p (d x).target)) := by
    have t : PolyRaw (fun a : α × ℕ => a.2) := PolyRaw.snd
    have w := (PolyRaw.fst (α := α) (β := ℕ)).comp hw.num
    have test := PolyRaw.and_comp (PolyRaw.decide_lt t (PolyRaw.fst.comp spanSize.num))
      (PolyRaw.decide_lt (BinaryNatGcd.mod2 t ((PolyRaw.const 5).natMul w)) w)
    have emit := PolyRaw.ite test
      (t.pair ((PolyRaw.const 2).natSub (BinaryNatGcd.mod2 t (.const 2)))).singleton
      ((t.pair (.const 1)).cons (t.pair (.const 2)).singleton)
    exact PolyRaw.listFlatMap (f := fun x => reserved (d x).p (width (d x).p (d x).target))
      (rawRange total) (emit.congr fun a => by simp [reserved, free, span]; rfl)
  have hfill : PolyRaw (fun x : α × Slot => filler x.2) :=
    (((PolyRaw.const 1).pair (PolyRaw.snd.comp .snd)).singleton).pair (PolyRaw.snd.comp .fst)
  have hf : PolyRaw (fun x : α × Slot => x.2.1 + 1) :=
    (PolyRaw.snd.comp .fst).natAdd (.const 1)
  have hbase := (PolyRaw.listMap (f := fun _ x => x.1 + 1) windows hf).comp PolyRaw.listSumNat
  exact (operations.append (PolyRaw.listMap (f := fun _ => filler) windows hfill)).pair
    (hbase.natAdd delay.num)

private theorem encode_shop : IsPolyTime (fun x : List Bool => bitEncode (shop (input x))) := by
  have unpack : PolyRaw unpackGraph := by
    unfold unpackGraph
    fun_prop
  obtain ⟨F, hF, he⟩ := unpack.comp (rawShop preparedGraph)
  have time : IsPolyTime (stream 0) := StreamScan.polyScan _ _ _
  convert isPolyTime_reduceCol.comp (time.comp hF) using 1
  funext x
  symm
  have eq (n : ℕ) (es : List (ℕ × ℕ)) :
      F (stream 0 (encodeE n es)) = bitEncode (shop (ofGraph n es)) := by
    rw [stream_graph, he]
    simp [unpackGraph, ones, Function.comp_def]
  simp only [Function.comp_apply, input, reduceCol]
  split <;> simp only [toCol, noCol, decodeE_encodeE, Option.getD_some, eq]

/-- **SAT reduces to `J2|p_ij = 1; r_i; no-wait|ΣC_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (1998); Brucker and Knust, *Complexity results
for scheduling problems* (strongly NP-hard). -/
public theorem satDec_polyManyOneRed_twoMachineUnitNoWaitJobShopReleaseTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec := by
  classical
  refine ⟨_, encode_shop, fun x => ?_⟩
  obtain ⟨h, hsat⟩ := input_spec x
  rw [Bool.eq_iff_iff, hsat, shop_correct h, twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec,
    bitDecode_bitEncode, decide_eq_true_eq]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseTotalCompletion
