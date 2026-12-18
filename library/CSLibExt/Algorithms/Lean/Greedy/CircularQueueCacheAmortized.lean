/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Greedy.CircularQueueCache

import Mathlib.Tactic.Ring

/-!
# Amortized cache misses of a circular queue

Proves that `r` legal enqueue and dequeue operations on a contiguous circular queue incur
at most `K * (1 + r / L)` cold misses under optimal offline caching whenever at least two
cache lines of `L` words fit (`K = 14`).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CircularQueueCache

open Cslib.Algorithms.Lean.OfflineCaching

private lemma mtr_trans {α : Type*} [DecidableEq α] {k : ℕ} {a b c : List α}
    {e₁ e₂ : List (CacheEvent α)}
    (h₁ : (cacheLTS k).MTr a e₁ b) (h₂ : (cacheLTS k).MTr b e₂ c) :
    (cacheLTS k).MTr a (e₁ ++ e₂) c := by
  induction h₁ with
  | refl => simpa using h₂
  | stepL hab _ ih => exact .stepL hab (ih h₂)

private lemma misses_append {α : Type*} (e₁ e₂ : List (CacheEvent α)) :
    misses (e₁ ++ e₂) = misses e₁ + misses e₂ := by
  simp [misses, List.countP_append]

private lemma servePair (k : ℕ) (hk : 2 ≤ k) (b₁ b₂ : ℕ) :
    ∀ (reqs : List ℕ) (c : List ℕ),
      c.Nodup → c.length ≤ k → (∀ r ∈ reqs, r = b₁ ∨ r = b₂) →
      ∃ (ev : List (CacheEvent ℕ)) (c' : List ℕ),
        (cacheLTS k).MTr c ev c' ∧ ev.map CacheEvent.request = reqs ∧
          c'.Nodup ∧ c'.length ≤ k ∧
          misses ev ≤ 2 - ({b₁, b₂} ∩ c.toFinset : Finset ℕ).card := by
  intro reqs
  induction reqs with
  | nil =>
    intro c hc_nd hc_len _
    exact ⟨[], c, .refl, rfl, hc_nd, hc_len, Nat.zero_le _⟩
  | cons r rs ih =>
    intro c hc_nd hc_len hreqs
    have hr_pair : r = b₁ ∨ r = b₂ := hreqs r (by simp)
    have hrs : ∀ x ∈ rs, x = b₁ ∨ x = b₂ := fun x hx => hreqs x (by simp [hx])
    by_cases hmem : r ∈ c
    · obtain ⟨ev, c', htr, hmap, hnd, hlen, hmiss⟩ := ih c hc_nd hc_len hrs
      have hstep : (cacheLTS k).Tr c (.hit r) c := ⟨hmem, List.Perm.refl c⟩
      refine ⟨.hit r :: ev, c', .stepL hstep htr, ?_, hnd, hlen, ?_⟩
      · simpa [CacheEvent.request] using hmap
      · simpa [misses, List.countP_cons] using hmiss
    · have hr_in : r ∈ ({b₁, b₂} : Finset ℕ) := by
        rcases hr_pair with rfl | rfl <;> simp
      have hr_not : r ∉ ({b₁, b₂} ∩ c.toFinset : Finset ℕ) := by
        simp [hmem]
      by_cases hlt : c.length < k
      · let c₁ := r :: c
        have hc₁_nd : c₁.Nodup := List.nodup_cons.mpr ⟨hmem, hc_nd⟩
        have hc₁_len : c₁.length ≤ k := by simp only [c₁, List.length_cons]; omega
        obtain ⟨ev, c', htr, hmap, hnd, hlen, hmiss⟩ := ih c₁ hc₁_nd hc₁_len hrs
        have hstep : (cacheLTS k).Tr c (.miss r none) c₁ :=
          ⟨hmem, Or.inr ⟨hlt, List.Perm.refl c₁⟩⟩
        have hsub : insert r ({b₁, b₂} ∩ c.toFinset : Finset ℕ) ⊆
            ({b₁, b₂} ∩ c₁.toFinset : Finset ℕ) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_inter.mpr ⟨hr_in, by simp [c₁]⟩
          · rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
            exact Finset.mem_inter.mpr ⟨hx1, by simp [c₁, List.mem_toFinset.mp hx2]⟩
        have hcard_lt : ({b₁, b₂} ∩ c.toFinset : Finset ℕ).card + 1 ≤
            ({b₁, b₂} ∩ c₁.toFinset : Finset ℕ).card := by
          simpa [Finset.card_insert_of_notMem hr_not] using Finset.card_le_card hsub
        have hcard_le : ({b₁, b₂} ∩ c₁.toFinset : Finset ℕ).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_le_two
        refine ⟨.miss r none :: ev, c', .stepL hstep htr, ?_, hnd, hlen, ?_⟩
        · simpa [CacheEvent.request] using hmap
        · have hmiss_cons : misses (CacheEvent.miss r none :: ev) = misses ev + 1 := by
            simp [misses, List.countP_cons]
          omega
      · have hlen_eq : c.length = k := Nat.le_antisymm hc_len (Nat.le_of_not_lt hlt)
        have hv_ex : ∃ v ∈ c, v ≠ b₁ ∧ v ≠ b₂ := by
          by_contra hnone
          push Not at hnone
          have hsub : insert r c.toFinset ⊆ ({b₁, b₂} : Finset ℕ) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hr_in
            · by_cases hx1 : x = b₁
              · simp [hx1]
              · simp [hnone x (List.mem_toFinset.mp hx) hx1]
          have hcard1 : (insert r c.toFinset).card ≤ 2 :=
            (Finset.card_le_card hsub).trans Finset.card_le_two
          have hr_c : r ∉ c.toFinset := by simp [hmem]
          rw [Finset.card_insert_of_notMem hr_c, List.toFinset_card_of_nodup hc_nd, hlen_eq]
            at hcard1
          omega
        rcases hv_ex with ⟨v, hv_mem, hv1, hv2⟩
        let c₁ := r :: c.erase v
        have hr_erase : r ∉ c.erase v := fun h => hmem (List.mem_of_mem_erase h)
        have hc₁_nd : c₁.Nodup := List.nodup_cons.mpr ⟨hr_erase, hc_nd.erase v⟩
        have hc₁_len : c₁.length ≤ k := by
          simp only [c₁, List.length_cons, List.length_erase_of_mem hv_mem, hlen_eq]
          omega
        obtain ⟨ev, c', htr, hmap, hnd, hlen, hmiss⟩ := ih c₁ hc₁_nd hc₁_len hrs
        have hstep : (cacheLTS k).Tr c (.miss r (some v)) c₁ :=
          ⟨by omega, hmem, hlen_eq, hv_mem, List.Perm.refl c₁⟩
        have hsub : insert r ({b₁, b₂} ∩ c.toFinset : Finset ℕ) ⊆
            ({b₁, b₂} ∩ c₁.toFinset : Finset ℕ) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_inter.mpr ⟨hr_in, by simp [c₁]⟩
          · rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
            have hxv : x ≠ v := by
              rcases Finset.mem_insert.mp hx1 with rfl | hx1'
              · exact hv1.symm
              · rw [Finset.mem_singleton.mp hx1']; exact hv2.symm
            have hx_er : x ∈ c.erase v :=
              (List.mem_erase_of_ne hxv).mpr (List.mem_toFinset.mp hx2)
            exact Finset.mem_inter.mpr ⟨hx1, by simp [c₁, hx_er]⟩
        have hcard_lt : ({b₁, b₂} ∩ c.toFinset : Finset ℕ).card + 1 ≤
            ({b₁, b₂} ∩ c₁.toFinset : Finset ℕ).card := by
          simpa [Finset.card_insert_of_notMem hr_not] using Finset.card_le_card hsub
        have hcard_le : ({b₁, b₂} ∩ c₁.toFinset : Finset ℕ).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_le_two
        refine ⟨.miss r (some v) :: ev, c', .stepL hstep htr, ?_, hnd, hlen, ?_⟩
        · simpa [CacheEvent.request] using hmap
        · have hmiss_cons : misses (CacheEvent.miss r (some v) :: ev) = misses ev + 1 := by
            simp [misses, List.countP_cons]
          omega

private def tailOff {slots : ℕ} (s : State slots) : ℕ :=
  (s.head.val + s.used.val) % slots

private def headOff {slots : ℕ} (s : State slots) : ℕ :=
  s.head.val

private def tailLine (C : IdealCache.Config) (base : ℕ) {slots : ℕ} (s : State slots) : ℕ :=
  C.lineOf (base + tailOff s)

private def headLine (C : IdealCache.Config) (base : ℕ) {slots : ℕ} (s : State slots) : ℕ :=
  C.lineOf (base + headOff s)

private lemma step_tailOff_dequeue {slots : ℕ} (s t : State slots) (off : Fin slots)
    (h : step s .dequeue = some (off, t)) : tailOff t = tailOff s := by
  simp only [step] at h
  split_ifs at h with hpos
  · cases h
    simp only [tailOff]
    rw [Nat.mod_add_mod]
    have : s.head.val + 1 + (s.used.val - 1) = s.head.val + s.used.val := by omega
    rw [this]

private lemma step_headOff_enqueue {slots : ℕ} (s t : State slots) (off : Fin slots)
    (h : step s .enqueue = some (off, t)) : headOff t = headOff s := by
  simp only [step] at h
  split_ifs at h with hlt
  · cases h
    rfl

private lemma step_tailOff_enqueue {slots : ℕ} (s t : State slots) (off : Fin slots)
    (h : step s .enqueue = some (off, t)) :
    off.val = tailOff s ∧ tailOff t = (tailOff s + 1) % slots := by
  simp only [step] at h
  split_ifs at h with hlt
  · cases h
    refine ⟨rfl, ?_⟩
    simp only [tailOff]
    rw [← Nat.add_assoc, Nat.mod_add_mod]

private lemma step_headOff_dequeue {slots : ℕ} (s t : State slots) (off : Fin slots)
    (h : step s .dequeue = some (off, t)) :
    off.val = headOff s ∧ headOff t = (headOff s + 1) % slots := by
  simp only [step] at h
  split_ifs at h with hpos
  · cases h
    exact ⟨rfl, rfl⟩

private lemma lineOf_monotone (C : IdealCache.Config) : Monotone C.lineOf := by
  intro a b hab
  exact Nat.div_le_div_right hab

private lemma lineOf_add_lt_le (C : IdealCache.Config) (a i : ℕ) (hi : i < C.lineWords) :
    C.lineOf (a + i) ≤ C.lineOf a + 1 := by
  unfold IdealCache.Config.lineOf
  have hL : 0 < C.lineWords := C.lineWords_pos
  have hdam := Nat.div_add_mod a C.lineWords
  have hmlt := Nat.mod_lt a hL
  have hmul : a < (a / C.lineWords + 1) * C.lineWords := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / C.lineWords) C.lineWords]
    omega
  have hlt : a + i < (a / C.lineWords + 2) * C.lineWords := by
    rw [show a / C.lineWords + 2 = (a / C.lineWords + 1) + 1 by ring, Nat.add_mul, Nat.one_mul]
    omega
  have hdiv : (a + i) / C.lineWords < a / C.lineWords + 2 :=
    (Nat.div_lt_iff_lt_mul hL).mpr hlt
  omega

private lemma count_mod_line_changes (C : IdealCache.Config) (base slots : ℕ)
    (hL : C.lineWords < slots) (x₀ m : ℕ) (hm : m ≤ C.lineWords) (hx₀ : x₀ < slots) :
    ((List.range m).countP (fun i =>
      decide (C.lineOf (base + (x₀ + i) % slots) ≠
        C.lineOf (base + (x₀ + (i + 1)) % slots)))) ≤ 3 := by
  let f : ℕ → ℕ := fun i => C.lineOf (base + (x₀ + i) % slots)
  have hmono_low : ∀ a b, a ≤ b → x₀ + b < slots → f a ≤ f b := by
    intro a b hab hb
    simp only [f]
    have ha : (x₀ + a) % slots = x₀ + a := Nat.mod_eq_of_lt (by omega)
    have hbmod : (x₀ + b) % slots = x₀ + b := Nat.mod_eq_of_lt hb
    rw [ha, hbmod]
    exact lineOf_monotone C (by omega)
  have hmono_high : ∀ a b, a ≤ b → slots ≤ x₀ + a → b ≤ m → f a ≤ f b := by
    intro a b hab ha hb
    simp only [f]
    have hamod : (x₀ + a) % slots = x₀ + a - slots := by
      rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega)]
    have hbmod : (x₀ + b) % slots = x₀ + b - slots := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hamod, hbmod]
    exact lineOf_monotone C (by omega)
  have hbound_low : ∀ b, b ≤ m → x₀ + b < slots → f b ≤ C.lineOf (base + x₀) + 1 := by
    intro b hb hlt
    simp only [f]
    rw [Nat.mod_eq_of_lt hlt, show base + (x₀ + b) = (base + x₀) + b by omega]
    by_cases hblt : b < C.lineWords
    · exact lineOf_add_lt_le C (base + x₀) b hblt
    · have hbeq : b = C.lineWords := by omega
      rw [hbeq]
      unfold IdealCache.Config.lineOf
      rw [Nat.add_div_right _ C.lineWords_pos]
  have hbound_high : ∀ b, b ≤ m → slots ≤ x₀ + b → f b ≤ C.lineOf base + 1 := by
    intro b hb hge
    simp only [f]
    have hbmod : (x₀ + b) % slots = x₀ + b - slots := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [hbmod]
    by_cases hblt : x₀ + b - slots < C.lineWords
    · exact lineOf_add_lt_le C base (x₀ + b - slots) hblt
    · have hbeq : x₀ + b - slots = C.lineWords := by omega
      rw [hbeq]
      unfold IdealCache.Config.lineOf
      rw [Nat.add_div_right _ C.lineWords_pos]
  have hcard_low : ∀ s : Finset ℕ, (∀ i ∈ s, i < m) →
      (∀ i ∈ s, x₀ + i + 1 < slots) → (∀ i ∈ s, f i ≠ f (i + 1)) → s.card ≤ 1 := by
    intro s hs_m hs_low hs_ne
    by_contra hgt
    obtain ⟨i, hi, j, hj, hij_ne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hgt)
    wlog hij : i < j generalizing i j
    · exact this j hj i hi hij_ne.symm (lt_of_le_of_ne (le_of_not_gt hij) hij_ne.symm)
    have hi1 : f i < f (i + 1) :=
      lt_of_le_of_ne (hmono_low i (i + 1) (by omega) (hs_low i hi)) (hs_ne i hi)
    have hj1 : f j < f (j + 1) :=
      lt_of_le_of_ne (hmono_low j (j + 1) (by omega) (hs_low j hj)) (hs_ne j hj)
    have hij_le : f (i + 1) ≤ f j := hmono_low (i + 1) j hij (by have := hs_low j hj; omega)
    have h0 : C.lineOf (base + x₀) ≤ f i := by
      simp only [f]
      rw [Nat.mod_eq_of_lt (by have := hs_low i hi; omega)]
      exact lineOf_monotone C (by omega)
    have h1 := hbound_low (j + 1) (by have := hs_m j hj; omega) (hs_low j hj)
    omega
  have hcard_high : ∀ s : Finset ℕ, (∀ i ∈ s, i < m) →
      (∀ i ∈ s, slots ≤ x₀ + i) → (∀ i ∈ s, f i ≠ f (i + 1)) → s.card ≤ 1 := by
    intro s hs_m hs_high hs_ne
    by_contra hgt
    obtain ⟨i, hi, j, hj, hij_ne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hgt)
    wlog hij : i < j generalizing i j
    · exact this j hj i hi hij_ne.symm (lt_of_le_of_ne (le_of_not_gt hij) hij_ne.symm)
    have hi1 : f i < f (i + 1) :=
      lt_of_le_of_ne (hmono_high i (i + 1) (by omega) (hs_high i hi) (hs_m i hi)) (hs_ne i hi)
    have hj1 : f j < f (j + 1) :=
      lt_of_le_of_ne (hmono_high j (j + 1) (by omega) (hs_high j hj) (hs_m j hj)) (hs_ne j hj)
    have hij_le : f (i + 1) ≤ f j :=
      hmono_high (i + 1) j hij (by have := hs_high i hi; omega) (le_of_lt (hs_m j hj))
    have h0 : C.lineOf base ≤ f i := by
      simp only [f]
      exact lineOf_monotone C (by omega)
    have h1 := hbound_high (j + 1) (by have := hs_m j hj; omega) (by have := hs_high j hj; omega)
    omega
  let S := (Finset.range m).filter (fun i => f i ≠ f (i + 1))
  have hcount : ((List.range m).countP (fun i => decide (f i ≠ f (i + 1)))) = S.card := by
    rw [List.countP_eq_length_filter]
    have hndf := (List.nodup_range (n := m)).filter (fun i => decide (f i ≠ f (i + 1)))
    rw [← List.toFinset_card_of_nodup hndf]
    congr 1
    ext i
    simp [S]
  rw [hcount]
  let S₁ := S.filter (fun i => x₀ + i + 1 < slots)
  let S₂ := S.filter (fun i => x₀ + i + 1 = slots)
  let S₃ := S.filter (fun i => slots ≤ x₀ + i)
  have hsub : S ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂, S₃]
    rcases lt_trichotomy (x₀ + i + 1) slots with h | h | h
    · exact Or.inl (Or.inl ⟨hi, h⟩)
    · exact Or.inl (Or.inr ⟨hi, h⟩)
    · exact Or.inr ⟨hi, by omega⟩
  have hc1 : S₁.card ≤ 1 := hcard_low S₁
    (fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
    (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
  have hc2 : S₂.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    omega
  have hc3 : S₃.card ≤ 1 := hcard_high S₃
    (fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
    (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
  have htot := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) hc3))
  omega

private def lineChanges (C : IdealCache.Config) (base : ℕ) {slots : ℕ}
    (s : State slots) : List Op → ℕ
  | [] => 0
  | op :: ops =>
    match step s op with
    | none => 0
    | some (_, t) =>
      let d := if tailLine C base s ≠ tailLine C base t ∨ headLine C base s ≠ headLine C base t
        then 1 else 0
      d + lineChanges C base t ops

private lemma countP_range_succ (p : ℕ → Bool) (n : ℕ) :
    (List.range (n + 1)).countP p =
      (if p 0 then 1 else 0) + (List.range n).countP (p ∘ Nat.succ) := by
  rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
  split_ifs <;> omega

private lemma lineChanges_le_six (C : IdealCache.Config) (base slots : ℕ)
    (hL : C.lineWords < slots) (s : State slots) (ops : List Op) (xs : List ℕ)
    (h : addresses base s ops = some xs) (hlen : ops.length ≤ C.lineWords) :
    lineChanges C base s ops ≤ 6 := by
  have hcount : ∀ (s₀ : State slots) (ops₀ : List Op) (xs₀ : List ℕ),
      addresses base s₀ ops₀ = some xs₀ →
      lineChanges C base s₀ ops₀ ≤
        ((List.range (ops₀.count .enqueue)).countP (fun i =>
          decide (C.lineOf (base + (tailOff s₀ + i) % slots) ≠
            C.lineOf (base + (tailOff s₀ + (i + 1)) % slots)))) +
        ((List.range (ops₀.count .dequeue)).countP (fun i =>
          decide (C.lineOf (base + (headOff s₀ + i) % slots) ≠
            C.lineOf (base + (headOff s₀ + (i + 1)) % slots)))) := by
    intro s₀ ops₀
    induction ops₀ generalizing s₀ with
    | nil =>
      intro xs₀ _
      simp [lineChanges]
    | cons op rest ih =>
      intro xs₀ haddr
      cases hst : step s₀ op with
      | none => simp [addresses, hst] at haddr
      | some res =>
        rcases res with ⟨off, t⟩
        cases hrest : addresses base t rest with
        | none => simp [addresses, hst, hrest] at haddr
        | some ys =>
          have hih := ih t ys hrest
          simp only [lineChanges, hst]
          cases op with
          | enqueue =>
            have hhead : headLine C base t = headLine C base s₀ := by
              simp [headLine, step_headOff_enqueue s₀ t off hst]
            have htail := (step_tailOff_enqueue s₀ t off hst).2
            have hcnt_e : (Op.enqueue :: rest).count .enqueue = rest.count .enqueue + 1 := by
              simp
            have hcnt_d : (Op.enqueue :: rest).count .dequeue = rest.count .dequeue := by
              simp
            rw [hcnt_e, hcnt_d, countP_range_succ]
            have hhead_t : headOff t = headOff s₀ := step_headOff_enqueue s₀ t off hst
            have hmap_e : (fun i => decide (C.lineOf (base + (tailOff s₀ + Nat.succ i) % slots) ≠
                C.lineOf (base + (tailOff s₀ + (Nat.succ i + 1)) % slots))) =
                (fun i => decide (C.lineOf (base + (tailOff t + i) % slots) ≠
                C.lineOf (base + (tailOff t + (i + 1)) % slots))) := by
              funext i
              rw [htail]
              have he1 : (tailOff s₀ + Nat.succ i) % slots =
                  ((tailOff s₀ + 1) % slots + i) % slots := by
                rw [Nat.mod_add_mod, show tailOff s₀ + 1 + i = tailOff s₀ + Nat.succ i by omega]
              have he2 : (tailOff s₀ + (Nat.succ i + 1)) % slots =
                  ((tailOff s₀ + 1) % slots + (i + 1)) % slots := by
                rw [Nat.mod_add_mod,
                  show tailOff s₀ + 1 + (i + 1) = tailOff s₀ + (Nat.succ i + 1) by omega]
              rw [he1, he2]
            rw [show ((fun i => decide (C.lineOf (base + (tailOff s₀ + i) % slots) ≠
              C.lineOf (base + (tailOff s₀ + (i + 1)) % slots))) ∘ Nat.succ) =
              (fun i => decide (C.lineOf (base + (tailOff t + i) % slots) ≠
                C.lineOf (base + (tailOff t + (i + 1)) % slots))) from hmap_e]
            rw [hhead_t] at hih
            have ht_lt : tailOff s₀ < slots := Nat.mod_lt _ (Nat.zero_lt_of_lt s₀.head.isLt)
            have h0 : (tailOff s₀ + 0) % slots = tailOff s₀ := by
              simpa using Nat.mod_eq_of_lt ht_lt
            have htail_line : tailLine C base t = C.lineOf (base + (tailOff s₀ + 1) % slots) := by
              simp [tailLine, htail]
            rw [hhead, htail_line]
            simp only [h0, tailLine, Nat.zero_add, decide_eq_true_eq, ne_self_iff_false, or_false]
            split_ifs <;> omega
          | dequeue =>
            have htail : tailLine C base t = tailLine C base s₀ := by
              simp [tailLine, step_tailOff_dequeue s₀ t off hst]
            have hhead := (step_headOff_dequeue s₀ t off hst).2
            have hcnt_e : (Op.dequeue :: rest).count .enqueue = rest.count .enqueue := by
              simp
            have hcnt_d : (Op.dequeue :: rest).count .dequeue = rest.count .dequeue + 1 := by
              simp
            rw [hcnt_e, hcnt_d, countP_range_succ]
            have htail_t : tailOff t = tailOff s₀ := step_tailOff_dequeue s₀ t off hst
            have hmap_d : (fun i => decide (C.lineOf (base + (headOff s₀ + Nat.succ i) % slots) ≠
                C.lineOf (base + (headOff s₀ + (Nat.succ i + 1)) % slots))) =
                (fun i => decide (C.lineOf (base + (headOff t + i) % slots) ≠
                C.lineOf (base + (headOff t + (i + 1)) % slots))) := by
              funext i
              rw [hhead]
              have hd1 : (headOff s₀ + Nat.succ i) % slots =
                  ((headOff s₀ + 1) % slots + i) % slots := by
                rw [Nat.mod_add_mod, show headOff s₀ + 1 + i = headOff s₀ + Nat.succ i by omega]
              have hd2 : (headOff s₀ + (Nat.succ i + 1)) % slots =
                  ((headOff s₀ + 1) % slots + (i + 1)) % slots := by
                rw [Nat.mod_add_mod,
                  show headOff s₀ + 1 + (i + 1) = headOff s₀ + (Nat.succ i + 1) by omega]
              rw [hd1, hd2]
            rw [show ((fun i => decide (C.lineOf (base + (headOff s₀ + i) % slots) ≠
              C.lineOf (base + (headOff s₀ + (i + 1)) % slots))) ∘ Nat.succ) =
              (fun i => decide (C.lineOf (base + (headOff t + i) % slots) ≠
                C.lineOf (base + (headOff t + (i + 1)) % slots))) from hmap_d]
            rw [htail_t] at hih
            have hh_lt : headOff s₀ < slots := s₀.head.isLt
            have h0 : (headOff s₀ + 0) % slots = headOff s₀ := by
              simpa using Nat.mod_eq_of_lt hh_lt
            have hhead_line : headLine C base t = C.lineOf (base + (headOff s₀ + 1) % slots) := by
              simp [headLine, hhead]
            rw [htail, hhead_line]
            simp only [h0, headLine, Nat.zero_add, decide_eq_true_eq, ne_self_iff_false, false_or]
            split_ifs <;> omega
  have h1 := hcount s ops xs h
  have he_len : ops.count .enqueue ≤ C.lineWords := (List.count_le_length).trans hlen
  have hd_len : ops.count .dequeue ≤ C.lineWords := (List.count_le_length).trans hlen
  have hs_pos : 0 < slots := Nat.zero_lt_of_lt s.head.isLt
  have hb1 := count_mod_line_changes C base slots hL (tailOff s) (ops.count .enqueue)
    he_len (Nat.mod_lt _ hs_pos)
  have hb2 := count_mod_line_changes C base slots hL (headOff s) (ops.count .dequeue)
    hd_len s.head.isLt
  omega

private lemma addresses_append {base slots : ℕ} {s : State slots} {p q : List Op} {xs : List ℕ}
    (h : addresses base s (p ++ q) = some xs) :
    ∃ (sp : State slots) (xp xq : List ℕ),
      addresses base s p = some xp ∧ addresses base sp q = some xq ∧ xs = xp ++ xq := by
  induction p generalizing s xs with
  | nil => exact ⟨s, [], xs, rfl, h, rfl⟩
  | cons op rest ih =>
    cases hst : step s op with
    | none => simp [addresses, hst] at h
    | some res =>
      rcases res with ⟨off, t⟩
      cases hrest : addresses base t (rest ++ q) with
      | none => simp [addresses, hst, hrest] at h
      | some ys =>
        have hxs : (base + off.val) :: ys = xs := by simpa [addresses, hst, hrest] using h
        obtain ⟨sp, xp, xq, hp, hq, hys⟩ := ih hrest
        refine ⟨sp, (base + off.val) :: xp, xq, ?_, hq, ?_⟩
        · simp [addresses, hst, hp]
        · rw [← hxs, hys, List.cons_append]

private lemma split_constant_lines (C : IdealCache.Config) (base slots : ℕ) :
    ∀ (ops : List Op) (s : State slots) (xs : List ℕ),
      addresses base s ops = some xs →
      (∀ r ∈ C.lineRequests xs, r = tailLine C base s ∨ r = headLine C base s) ∨
      ∃ (p q : List Op) (sp : State slots) (xp xq : List ℕ),
        ops = p ++ q ∧ xs = xp ++ xq ∧ p ≠ [] ∧ q.length < ops.length ∧
        addresses base s p = some xp ∧ addresses base sp q = some xq ∧
        (∀ r ∈ C.lineRequests xp, r = tailLine C base s ∨ r = headLine C base s) ∧
        lineChanges C base sp q + 1 ≤ lineChanges C base s ops := by
  intro ops
  induction ops with
  | nil =>
    intro s xs haddr
    left
    simp only [addresses] at haddr
    cases haddr
    simp [IdealCache.Config.lineRequests]
  | cons op rest ih =>
    intro s xs haddr
    cases hst : step s op with
    | none => simp [addresses, hst] at haddr
    | some res =>
      rcases res with ⟨off, t⟩
      cases hrest : addresses base t rest with
      | none => simp [addresses, hst, hrest] at haddr
      | some ys =>
        have hxs : (base + off.val) :: ys = xs := by simpa [addresses, hst, hrest] using haddr
        have hoff_in : C.lineOf (base + off.val) = tailLine C base s ∨
            C.lineOf (base + off.val) = headLine C base s := by
          cases op with
          | enqueue => left; simp [tailLine, (step_tailOff_enqueue s t off hst).1]
          | dequeue => right; simp [headLine, (step_headOff_dequeue s t off hst).1]
        by_cases hsame : tailLine C base t = tailLine C base s ∧
            headLine C base t = headLine C base s
        · rcases ih t ys hrest with hconst | ⟨p', q, sp, xp', xq, h1, h2, _, hqlen, h3, h4, h5, h6⟩
          · left
            intro r hr
            rw [← hxs] at hr
            simp only [IdealCache.Config.lineRequests, List.map_cons, List.mem_cons] at hr
            rcases hr with rfl | hr
            · exact hoff_in
            · rcases hconst r hr with h | h
              · left; exact h.trans hsame.1
              · right; exact h.trans hsame.2
          · right
            refine ⟨op :: p', q, sp, (base + off.val) :: xp', xq, ?_, ?_, ?_, ?_, ?_, h4, ?_, ?_⟩
            · simp [h1]
            · rw [← hxs, h2, List.cons_append]
            · simp
            · simp only [List.length_cons]; omega
            · simp [addresses, hst, h3]
            · intro r hr
              simp only [IdealCache.Config.lineRequests, List.map_cons, List.mem_cons] at hr
              rcases hr with rfl | hr
              · exact hoff_in
              · rcases h5 r hr with h | h
                · left; exact h.trans hsame.1
                · right; exact h.trans hsame.2
            · simp only [lineChanges, hst]
              omega
        · right
          refine ⟨[op], rest, t, [base + off.val], ys, rfl, hxs.symm, by simp, by simp, ?_,
            hrest, ?_, ?_⟩
          · simp [addresses, hst]
          · intro r hr
            simp only [IdealCache.Config.lineRequests, List.map_singleton, List.mem_singleton] at hr
            exact hr ▸ hoff_in
          · have hne : tailLine C base s ≠ tailLine C base t ∨
                headLine C base s ≠ headLine C base t := by
              by_contra heq
              push Not at heq
              exact hsame ⟨heq.1.symm, heq.2.symm⟩
            simp only [lineChanges, hst]
            split_ifs
            omega

private lemma serveOps_of_lineChanges (C : IdealCache.Config) (hk : 2 ≤ C.lineCapacity)
    (base slots : ℕ) :
    ∀ (n : ℕ) (ops : List Op) (s : State slots) (xs : List ℕ) (c : List ℕ),
      ops.length = n → addresses base s ops = some xs → c.Nodup → c.length ≤ C.lineCapacity →
      ∃ (ev : List (CacheEvent ℕ)) (c' : List ℕ),
        (cacheLTS C.lineCapacity).MTr c ev c' ∧
          ev.map CacheEvent.request = C.lineRequests xs ∧
          c'.Nodup ∧ c'.length ≤ C.lineCapacity ∧
          misses ev ≤ 2 * (1 + lineChanges C base s ops) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ops s xs c hn haddr hc_nd hc_len
    rcases split_constant_lines C base slots ops s xs haddr with
      hconst | ⟨p, q, sp, xp, xq, _, hxs, _, hqlen, _, hq, hp_const, hchg⟩
    · obtain ⟨ev, c', htr, hmap, hnd, hlen, hmiss⟩ :=
        servePair C.lineCapacity hk (tailLine C base s) (headLine C base s)
          (C.lineRequests xs) c hc_nd hc_len hconst
      exact ⟨ev, c', htr, hmap, hnd, hlen, by omega⟩
    · obtain ⟨ev₁, c₁, htr₁, hmap₁, hnd₁, hlen₁, hmiss₁⟩ :=
        servePair C.lineCapacity hk (tailLine C base s) (headLine C base s)
          (C.lineRequests xp) c hc_nd hc_len hp_const
      obtain ⟨ev₂, c₂, htr₂, hmap₂, hnd₂, hlen₂, hmiss₂⟩ :=
        ih q.length (hn ▸ hqlen) q sp xq c₁ rfl hq hnd₁ hlen₁
      refine ⟨ev₁ ++ ev₂, c₂, mtr_trans htr₁ htr₂, ?_, hnd₂, hlen₂, ?_⟩
      · simp only [List.map_append, hmap₁, hmap₂, hxs, IdealCache.Config.lineRequests]
      · rw [misses_append]
        omega

private lemma serveOps_amortized (C : IdealCache.Config) (hk : 2 ≤ C.lineCapacity)
    (base slots : ℕ) (hL : C.lineWords < slots) :
    ∀ (n : ℕ) (ops : List Op) (s : State slots) (xs : List ℕ) (c : List ℕ),
      ops.length = n → addresses base s ops = some xs → c.Nodup → c.length ≤ C.lineCapacity →
      ∃ (ev : List (CacheEvent ℕ)) (c' : List ℕ),
        (cacheLTS C.lineCapacity).MTr c ev c' ∧
          ev.map CacheEvent.request = C.lineRequests xs ∧
          c'.Nodup ∧ c'.length ≤ C.lineCapacity ∧
          misses ev ≤ 14 * (1 + ops.length / C.lineWords) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ops s xs c hn haddr hc_nd hc_len
    by_cases hshort : ops.length ≤ C.lineWords
    · obtain ⟨ev, c', htr, hmap, hnd, hlen, hmiss⟩ :=
        serveOps_of_lineChanges C hk base slots ops.length ops s xs c rfl haddr hc_nd hc_len
      have hchg := lineChanges_le_six C base slots hL s ops xs haddr hshort
      have h14 : misses ev ≤ 14 := by omega
      exact ⟨ev, c', htr, hmap, hnd, hlen,
        h14.trans (Nat.le_mul_of_pos_right 14 (Nat.add_pos_left (by decide) _))⟩
    · have hgt : C.lineWords < ops.length := Nat.lt_of_not_le hshort
      let p := ops.take C.lineWords
      let q := ops.drop C.lineWords
      have hpq : p ++ q = ops := List.take_append_drop C.lineWords ops
      have haddr' : addresses base s (p ++ q) = some xs := hpq.symm ▸ haddr
      obtain ⟨sp, xp, xq, hp, hq, hxs⟩ := addresses_append haddr'
      have hp_len : p.length ≤ C.lineWords := List.length_take_le C.lineWords ops
      have hq_len : q.length < n := by
        simp only [q, List.length_drop]
        have := C.lineWords_pos
        omega
      obtain ⟨ev₁, c₁, htr₁, hmap₁, hnd₁, hlen₁, hmiss₁⟩ :=
        serveOps_of_lineChanges C hk base slots p.length p s xp c rfl hp hc_nd hc_len
      have hchg := lineChanges_le_six C base slots hL s p xp hp hp_len
      obtain ⟨ev₂, c₂, htr₂, hmap₂, hnd₂, hlen₂, hmiss₂⟩ :=
        ih q.length hq_len q sp xq c₁ rfl hq hnd₁ hlen₁
      have hdiv : 1 + q.length / C.lineWords = ops.length / C.lineWords := by
        simp only [q, List.length_drop]
        have hpos : 0 < C.lineWords := C.lineWords_pos
        have := Nat.div_eq_sub_div hpos (le_of_lt hgt)
        omega
      refine ⟨ev₁ ++ ev₂, c₂, mtr_trans htr₁ htr₂, ?_, hnd₂, hlen₂, ?_⟩
      · simp only [List.map_append, hmap₁, hmap₂, hxs, IdealCache.Config.lineRequests]
      · rw [misses_append, ← hdiv]
        have h14 : misses ev₁ ≤ 14 := by omega
        calc misses ev₁ + misses ev₂
            ≤ 14 + 14 * (1 + q.length / C.lineWords) := Nat.add_le_add h14 hmiss₂
          _ = 14 * (1 + (1 + q.length / C.lineWords)) := by ring

/-- **Circular queues cost one miss per line, amortized.** There is a uniform natural constant
`K` such that `r` legal enqueue and dequeue operations on a contiguous circular buffer cost at
most `K * (1 + r / L)` misses with cold optimal replacement, whenever at least two lines of
`L` words fit. The division is natural-number division. A trace can have consecutive misses
at a wrap; this is a bound on the total, not a minimum spacing between misses.

Source: Frigo, Leiserson, Prokop and Ramachandran, *Cache-Oblivious Algorithms*, FOCS 1999,
§4, Lemma 5. -/
theorem cacheMisses_amortized : ∃ K : ℕ, ∀ (cache : IdealCache.Config),
    2 ≤ cache.lineCapacity → ∀ (base slots : ℕ) (start : State slots) (ops : List Op)
    (xs : List ℕ), addresses base start ops = some xs →
      cache.cacheMisses xs ≤ K * (1 + ops.length / cache.lineWords) := by
  refine ⟨14, fun cache hcap base slots start ops xs haddr => ?_⟩
  by_cases hsmall : slots ≤ cache.lineWords
  · let blocks : Finset ℕ := {cache.lineOf base, cache.lineOf base + 1}
    have hfit : blocks.card ≤ cache.lineCapacity := Finset.card_le_two.trans hcap
    have hbuf : ∀ x, base ≤ x → x < base + slots → cache.lineOf x ∈ blocks := by
      intro x hx1 hx2
      have hlo : cache.lineOf base ≤ cache.lineOf x := lineOf_monotone cache hx1
      have hhi : cache.lineOf x ≤ cache.lineOf base + 1 := by
        have hlt : x - base < cache.lineWords := by omega
        have hadd : base + (x - base) = x := by omega
        rw [← hadd]
        exact lineOf_add_lt_le cache base (x - base) hlt
      have hcases : cache.lineOf x = cache.lineOf base ∨
          cache.lineOf x = cache.lineOf base + 1 := by omega
      rcases hcases with h | h <;> simp [blocks, h]
    have hmiss := cacheMisses_le_of_buffer_fits cache blocks hfit haddr hbuf
    have hle2 : cache.cacheMisses xs ≤ 2 := hmiss.trans Finset.card_le_two
    have h2 : 2 ≤ 14 * (1 + ops.length / cache.lineWords) := by
      have hpos : 1 ≤ 1 + ops.length / cache.lineWords := Nat.le_add_right 1 _
      calc 2 ≤ 14 := by decide
        _ ≤ 14 * (1 + ops.length / cache.lineWords) := Nat.le_mul_of_pos_right 14 hpos
    exact hle2.trans h2
  · have hL : cache.lineWords < slots := Nat.lt_of_not_le hsmall
    obtain ⟨ev, c', htr, hmap, _, _, hmiss⟩ :=
      serveOps_amortized cache hcap base slots hL ops.length ops start xs [] rfl haddr
        (by simp) (by simp)
    exact (cache.cacheMisses_le xs ev c' htr hmap).trans hmiss

end Cslib.Algorithms.Lean.CircularQueueCache
