/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitions
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete classification and enumeration of double-perfect partitions

This module proves Lee's structural form and count for order-1 double-perfect partitions,
the shapes and enumeration of Type-A and Type-B double-perfect partitions of arbitrary order
$r \ge 1$, the total count of double-perfect partitions of higher order, the halved-perfect
construction of Type-B partitions, and preservation under adding a copy of the largest part.

## References

* Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
  Article A109, pp. 1–16.
-/

namespace MetaMathlibExt

@[expose] public section

private def subparts (l : Multiset ℕ) (k : ℕ) : Finset (Multiset ℕ) :=
  l.powerset.toFinset.filter fun s => s.sum = k

private theorem mem_subparts {l s : Multiset ℕ} {k : ℕ} :
    s ∈ subparts l k ↔ s ≤ l ∧ s.sum = k := by
  simp [subparts]

private theorem sum_le_of_le {s l : Multiset ℕ} (h : s ≤ l) : s.sum ≤ l.sum := by
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.mp h
  simp

private theorem list_prod_pos {as : List ℕ} (has : ∀ a ∈ as, 1 ≤ a) : 1 ≤ as.prod := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have ha := has a (by simp)
    have htail := ih fun x hx => has x (by simp [hx])
    simp only [List.prod_cons]
    nlinarith

private theorem exists_append_singleton {α : Type*} {l : List α} (hl : l ≠ []) :
    ∃ (b : List α) (a : α), l = b ++ [a] := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨[], x, rfl⟩
    | cons y ys =>
      obtain ⟨b, a, h⟩ := ih (List.cons_ne_nil y ys)
      exact ⟨x :: b, a, by simp [h]⟩

private theorem filter_notMem_of_disjoint {l₁ l₂ a b : Multiset ℕ}
    (hdisj : ∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y) (ha : a ≤ l₁) (hb : b ≤ l₂) :
    (a + b).filter (· ∉ l₁) = b := by
  rw [Multiset.filter_add]
  have h1 : a.filter (· ∉ l₁) = 0 :=
    Multiset.filter_eq_nil.mpr fun y hy h => h (Multiset.mem_of_le ha hy)
  have h2 : b.filter (· ∉ l₁) = b :=
    Multiset.filter_eq_self.mpr fun y hy h => hdisj y h y (Multiset.mem_of_le hb hy) rfl
  rw [h1, h2, zero_add]

private theorem count_at {r n : ℕ} {l : Multiset ℕ} (h : IsDoublePerfectOfOrder r n l) (k : ℕ) :
    subpartitionCount l k =
      if k ≤ n then (if r + 1 ≤ k ∧ k + r + 1 ≤ n then 2 else 1) else 0 := by
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn]
    obtain rfl | hk := Nat.eq_zero_or_pos k
    · rw [ite_eq_right (by omega)]
      change (subparts l 0).card = 1
      apply Finset.card_eq_one.mpr
      refine ⟨0, Finset.ext fun s => ?_⟩
      rw [mem_subparts, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, hsum⟩
        by_contra hne
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpos := h.1 a (Multiset.mem_of_le hs ha)
        have hle := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) a ha
        omega
      · rintro rfl
        simp
    · exact h.2.2 k (Finset.mem_Icc.mpr ⟨hk, hkn⟩)
  · rw [ite_eq_right hkn]
    change (subparts l k).card = 0
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hs, hsum⟩ := mem_subparts.mp hs
    exact hkn (hsum ▸ h.2.1 ▸ sum_le_of_le hs)

private theorem perfect_count {n : ℕ} {β : Multiset ℕ} (hβ : IsPerfectPartition n β) (k : ℕ) :
    subpartitionCount β k = if k ≤ n then 1 else 0 := by
  have h : IsDoublePerfectOfOrder n n β := ⟨hβ.1, hβ.2.1, fun m hm => by
    have hmN := (Finset.mem_Icc.mp hm).2
    rw [ite_eq_right (by omega)]
    exact hβ.2.2 m hm⟩
  rw [count_at h]
  split_ifs <;> omega

private theorem replicate_ones_sum (q : ℕ) : (Multiset.replicate q (1 : ℕ)).sum = q := by
  simp [Multiset.sum_replicate]

private theorem multiset_map_mul_inj {a : ℕ} (ha : 0 < a) :
    Function.Injective (Multiset.map (a * ·)) := by
  intro s t h
  have hinj : Function.Injective (a * ·) := fun x y hxy => Nat.eq_of_mul_eq_mul_left ha hxy
  exact Multiset.map_injective hinj h

private theorem multiset_map_mul_le_iff {a : ℕ} (ha : 0 < a) {s t : Multiset ℕ} :
    s.map (a * ·) ≤ t.map (a * ·) ↔ s ≤ t := by
  constructor
  · intro h
    rw [Multiset.le_iff_count]
    intro x
    have hx := Multiset.le_iff_count.mp h (a * x)
    have hinj : Function.Injective (a * ·) := fun u v huv => Nat.eq_of_mul_eq_mul_left ha huv
    rwa [Multiset.count_map_eq_count' _ _ hinj, Multiset.count_map_eq_count' _ _ hinj] at hx
  · exact Multiset.map_le_map

private theorem exists_map_mul_of_dvd {a : ℕ} {s : Multiset ℕ}
    (hdvd : ∀ x ∈ s, a ∣ x) : ∃ t : Multiset ℕ, s = t.map (a * ·) := by
  refine ⟨s.map (· / a), ?_⟩
  rw [Multiset.map_map]
  conv_lhs => rw [← Multiset.map_id' s]
  refine Multiset.map_congr rfl fun x hx => ?_
  simp only [Function.comp_apply]
  exact (Nat.mul_div_cancel' (hdvd x hx)).symm

private theorem le_add_split_of_disjoint {l₁ l₂ s : Multiset ℕ}
    (hdisj : ∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y) (hs : s ≤ l₁ + l₂) :
    ∃! p : Multiset ℕ × Multiset ℕ, p.1 ≤ l₁ ∧ p.2 ≤ l₂ ∧ p.1 + p.2 = s := by
  refine ⟨(s.filter (· ∈ l₁), s.filter (· ∉ l₁)), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ l₁
    · rw [Multiset.count_filter_of_pos hx]
      have hx₂ : x ∉ l₂ := fun h => hdisj x hx x h rfl
      have := Multiset.le_iff_count.mp hs x
      rwa [Multiset.count_add, Multiset.count_eq_zero_of_notMem hx₂, add_zero] at this
    · rw [Multiset.count_filter_of_neg hx]
      exact Nat.zero_le _
  · rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ l₁
    · rw [Multiset.count_filter_of_neg (by simp [hx])]
      exact Nat.zero_le _
    · rw [Multiset.count_filter_of_pos (p := (· ∉ l₁)) hx]
      have := Multiset.le_iff_count.mp hs x
      rwa [Multiset.count_add, Multiset.count_eq_zero_of_notMem hx, zero_add] at this
  · exact Multiset.filter_add_not (· ∈ l₁) s
  · rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    apply Prod.ext
    · rw [← huv, Multiset.filter_add]
      have h1 : u.filter (· ∈ l₁) = u :=
        Multiset.filter_eq_self.mpr fun y hy => Multiset.mem_of_le hu hy
      have h2 : v.filter (· ∈ l₁) = 0 :=
        Multiset.filter_eq_nil.mpr fun y hy hyl =>
          hdisj y hyl y (Multiset.mem_of_le hv hy) rfl
      rw [h1, h2, add_zero]
    · dsimp only
      rw [← huv]
      exact (filter_notMem_of_disjoint hdisj hu hv).symm

/-! ### MacMahon's bijection and ordered factorizations -/

private theorem perfectPartitionOfFactorization_pos (as : List ℕ) (has : ∀ a ∈ as, 2 ≤ a) :
    ∀ x ∈ perfectPartitionOfFactorization as, 0 < x := by
  induction as with
  | nil => simp [perfectPartitionOfFactorization]
  | cons a as ih =>
    intro x hx
    simp only [perfectPartitionOfFactorization, Multiset.mem_add, Multiset.mem_replicate,
      Multiset.mem_map] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Nat.zero_lt_one
    · have ha : 2 ≤ a := has a (by simp)
      have hypos : 0 < y := ih (fun b hb => has b (by simp [hb])) y hy
      exact Nat.mul_pos (by omega) hypos

private theorem perfectPartitionOfFactorization_append (b c : List ℕ) :
    perfectPartitionOfFactorization (b ++ c) =
      perfectPartitionOfFactorization b +
        (perfectPartitionOfFactorization c).map (b.prod * ·) := by
  induction b with
  | nil => simp [perfectPartitionOfFactorization]
  | cons a bs ih =>
    simp only [List.cons_append, perfectPartitionOfFactorization, ih, Multiset.map_add,
      Multiset.map_map, List.prod_cons, add_assoc]
    congr 2
    ext x
    simp [mul_assoc]

private theorem perfectPartitionOfFactorization_count_one (a : ℕ) (as : List ℕ)
    (ha : 2 ≤ a) (has : ∀ x ∈ as, 2 ≤ x) :
    (perfectPartitionOfFactorization (a :: as)).count 1 = a - 1 := by
  simp only [perfectPartitionOfFactorization, Multiset.count_add, Multiset.count_replicate_self]
  have h0 : ((perfectPartitionOfFactorization as).map (a * ·)).count 1 = 0 := by
    rw [Multiset.count_eq_zero, Multiset.mem_map]
    rintro ⟨y, hy, hxy⟩
    have hypos := perfectPartitionOfFactorization_pos as has y hy
    have : a * y ≥ 2 := by nlinarith
    omega
  rw [h0, add_zero]

private theorem perfectPartitionOfFactorization_isPerfect (as : List ℕ)
    (has : ∀ a ∈ as, 2 ≤ a) :
    IsPerfectPartition (as.prod - 1) (perfectPartitionOfFactorization as) := by
  induction as with
  | nil =>
    rw [isPerfectPartition_iff_existsUnique]
    refine ⟨by simp [perfectPartitionOfFactorization], fun k hk => ?_⟩
    simp only [List.prod_nil, Nat.sub_self, Nat.le_zero] at hk
    subst hk
    exact ⟨0, by simp [perfectPartitionOfFactorization], fun s hs => by
      simpa [perfectPartitionOfFactorization] using hs.1⟩
  | cons a as ih =>
    have ha : 2 ≤ a := has a (by simp)
    have has' : ∀ x ∈ as, 2 ≤ x := fun x hx => has x (by simp [hx])
    have hih := ih has'
    have hprod_pos : 1 ≤ as.prod := list_prod_pos fun x hx => by have := has' x hx; omega
    rw [isPerfectPartition_iff_existsUnique] at hih ⊢
    obtain ⟨hih_sum, hih_uniq⟩ := hih
    refine ⟨?_, ?_⟩
    · have hsum := perfectPartitionOfFactorization_sum_add_one (a :: as)
        (fun x hx => by have := has x hx; omega)
      omega
    · intro k hk
      have hdisj : ∀ x ∈ Multiset.replicate (a - 1) 1,
          ∀ y ∈ (perfectPartitionOfFactorization as).map (a * ·), x ≠ y := by
        intro x hx y hy
        rw [Multiset.mem_replicate] at hx
        rw [Multiset.mem_map] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        have hzpos := perfectPartitionOfFactorization_pos as has' z hz
        rw [hx.2]
        nlinarith
      have hq : k / a ≤ as.prod - 1 := by
        rw [List.prod_cons] at hk
        have hlt : k < as.prod * a := by
          have : 1 ≤ a * as.prod := by nlinarith
          rw [mul_comm]
          omega
        have : k / a < as.prod := (Nat.div_lt_iff_lt_mul (by omega : 0 < a)).mpr hlt
        omega
      obtain ⟨u, ⟨hu_le, hu_sum⟩, hu_uniq⟩ := hih_uniq (k / a) hq
      have hrem : k % a ≤ a - 1 := by
        have := Nat.mod_lt k (by omega : 0 < a)
        omega
      refine ⟨Multiset.replicate (k % a) 1 + u.map (a * ·), ⟨?_, ?_⟩, ?_⟩
      · exact add_le_add (Multiset.replicate_mono 1 hrem) (Multiset.map_le_map hu_le)
      · rw [Multiset.sum_add, replicate_ones_sum, Multiset.sum_map_mul_left, Multiset.map_id',
          hu_sum, Nat.mod_add_div]
      · rintro s ⟨hs_le, hs_sum⟩
        obtain ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂, hs_eq⟩, _⟩ := le_add_split_of_disjoint hdisj hs_le
        obtain ⟨r, hr_le, rfl⟩ := Multiset.le_replicate_iff.mp hs₁
        have hs₂_dvd : ∀ x ∈ s₂, a ∣ x := by
          intro x hx
          obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hs₂ hx)
          exact dvd_mul_right a y
        obtain ⟨v, rfl⟩ := exists_map_mul_of_dvd hs₂_dvd
        have hv_le : v ≤ perfectPartitionOfFactorization as :=
          (multiset_map_mul_le_iff (by omega : 0 < a)).mp hs₂
        have hsum_eq : r + a * v.sum = k := by
          rw [← hs_sum, ← hs_eq, Multiset.sum_add, replicate_ones_sum,
            Multiset.sum_map_mul_left, Multiset.map_id']
        have hr_eq : r = k % a := by
          rw [← hsum_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hv_sum : v.sum = k / a := by
          rw [← hsum_eq, Nat.add_mul_div_left _ _ (by omega : 0 < a),
            Nat.div_eq_of_lt (by omega), zero_add]
        have hv_eq : v = u := hu_uniq v ⟨hv_le, hv_sum⟩
        rw [← hs_eq, hr_eq, hv_eq]

private theorem isPerfectPartition_of_small_unique {r : ℕ} {l : Multiset ℕ}
    (hpos : ∀ a ∈ l, 0 < a) (hbound : ∀ a ∈ l, a ≤ r)
    (huniq : ∀ k ≤ r, subpartitionCount l k = 1) :
    IsPerfectPartition l.sum l := by
  induction r using Nat.strong_induction_on generalizing l with
  | ind r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      have hl0 : l = 0 := by
        by_contra hne
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have := hpos a ha
        have := hbound a ha
        omega
      subst hl0
      simpa [perfectPartitionOfFactorization] using
        perfectPartitionOfFactorization_isPerfect [] (by simp)
    · have h1_mem : 1 ∈ l := by
        have hc : 0 < (subparts l 1).card := by
          change 0 < subpartitionCount l 1
          rw [huniq 1 (by omega)]
          exact Nat.zero_lt_one
        obtain ⟨s, hs⟩ := Finset.card_pos.mp hc
        obtain ⟨hs, hsum⟩ := mem_subparts.mp hs
        have hne : s ≠ 0 := by rintro rfl; simp at hsum
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have ha1 : a = 1 := by
          have := hpos a (Multiset.mem_of_le hs ha)
          have := Multiset.le_sum_of_mem ha
          omega
        exact ha1 ▸ Multiset.mem_of_le hs ha
      set q := l.count 1 with hq_def
      have hq_pos : 1 ≤ q := Multiset.count_pos.mpr h1_mem
      set a := q + 1 with ha_def
      have ha2 : 2 ≤ a := by omega
      set l' := l.filter (· ≠ 1) with hl'_def
      have hl_split : l = Multiset.replicate q 1 + l' := by
        rw [← Multiset.filter_add_not (· = 1) l]
        congr 1
        exact Multiset.filter_eq' l 1
      have hl'_ge : ∀ x ∈ l', a ≤ x := by
        intro x hx
        have hxl : x ∈ l := (Multiset.mem_filter.mp hx).1
        have hx1 : x ≠ 1 := (Multiset.mem_filter.mp hx).2
        have hxr : x ≤ r := hbound x hxl
        by_contra hlt
        have hxle : x ≤ q := by omega
        have hcount : (subparts l x).card = 1 := huniq x hxr
        have hmem1 : ({x} : Multiset ℕ) ∈ subparts l x :=
          mem_subparts.mpr ⟨Multiset.singleton_le.mpr hxl, Multiset.sum_singleton x⟩
        have hmem2 : Multiset.replicate x 1 ∈ subparts l x :=
          mem_subparts.mpr
            ⟨Multiset.le_count_iff_replicate_le.mp hxle, replicate_ones_sum x⟩
        have heq := Finset.card_le_one.mp (le_of_eq hcount) _ hmem1 _ hmem2
        have : x ∈ Multiset.replicate x 1 := heq ▸ Multiset.mem_singleton_self x
        exact hx1 (Multiset.eq_of_mem_replicate this)
      by_cases har : r < a
      · have hl'0 : l' = 0 := by
          by_contra hne
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
          have := hl'_ge x hx
          have := hbound x (Multiset.mem_filter.mp hx).1
          omega
        rw [hl_split, hl'0, add_zero, replicate_ones_sum]
        have hperf := perfectPartitionOfFactorization_isPerfect [q + 1] (by simp; omega)
        simpa [perfectPartitionOfFactorization] using hperf
      · have hdvd_sub : ∀ m ≤ r,
            (a ∣ m → ∃ u ≤ l', u.sum = m) ∧ (∀ u ≤ l', u.sum = m → a ∣ m) := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ihm =>
            intro hmr
            constructor
            · intro hdiv
              have hc : 0 < (subparts l m).card := by
                change 0 < subpartitionCount l m
                rw [huniq m hmr]
                exact Nat.zero_lt_one
              obtain ⟨s, hs⟩ := Finset.card_pos.mp hc
              obtain ⟨hs, hsum⟩ := mem_subparts.mp hs
              have hdisj : ∀ x ∈ Multiset.replicate q 1, ∀ y ∈ l', x ≠ y := by
                intro x hx y hy
                rw [Multiset.mem_replicate] at hx
                exact (Multiset.mem_filter.mp hy).2.symm ∘ (hx.2.symm.trans)
              obtain ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂, hs_eq⟩, _⟩ :=
                le_add_split_of_disjoint hdisj (hl_split ▸ hs)
              obtain ⟨t, ht_le, rfl⟩ := Multiset.le_replicate_iff.mp hs₁
              have ht_sum : t + s₂.sum = m := by
                rw [← hsum, ← hs_eq, Multiset.sum_add, replicate_ones_sum]
              by_cases ht0 : t = 0
              · exact ⟨s₂, hs₂, by omega⟩
              · have hs₂_lt : s₂.sum < m := by omega
                have hs₂_dvd : a ∣ s₂.sum := (ihm s₂.sum hs₂_lt (by omega)).2 s₂ hs₂ rfl
                have htdvd : a ∣ t := by
                  obtain ⟨c₁, hc₁⟩ := hdiv
                  obtain ⟨c₂, hc₂⟩ := hs₂_dvd
                  refine ⟨c₁ - c₂, ?_⟩
                  rw [Nat.mul_sub_left_distrib]
                  omega
                have : a ≤ t := Nat.le_of_dvd (by omega) htdvd
                omega
            · intro u hu hsum
              by_contra hndvd
              set m₀ := a * (m / a) with hm₀_def
              have hm₀_lt : m₀ < m := by
                have hlt := Nat.mod_lt m (by omega : 0 < a)
                have hne : m % a ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
                have hdiv_eq := Nat.div_add_mod m a
                omega
              obtain ⟨u₀, hu₀_le, hu₀_sum⟩ :=
                (ihm m₀ hm₀_lt (by omega)).1 (dvd_mul_right a (m / a))
              have hrem : m - m₀ ≤ q := by
                have hdiv_eq := Nat.div_add_mod m a
                have hlt := Nat.mod_lt m (by omega : 0 < a)
                omega
              have hmem1 : u ∈ subparts l m :=
                mem_subparts.mpr ⟨hu.trans (hl_split ▸ Multiset.le_add_left _ _), hsum⟩
              have hmem2 : Multiset.replicate (m - m₀) 1 + u₀ ∈ subparts l m := by
                refine mem_subparts.mpr ⟨?_, ?_⟩
                · rw [hl_split]
                  exact add_le_add (Multiset.replicate_mono 1 hrem) hu₀_le
                · rw [Multiset.sum_add, replicate_ones_sum, hu₀_sum]
                  omega
              have hcount : (subparts l m).card = 1 := huniq m hmr
              have heq := Finset.card_le_one.mp (le_of_eq hcount) _ hmem1 _ hmem2
              have h1u : 1 ∈ u := by
                rw [heq]
                exact Multiset.mem_add.mpr
                  (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
              exact (Multiset.mem_filter.mp (Multiset.mem_of_le hu h1u)).2 rfl
        have hl'_dvd : ∀ x ∈ l', a ∣ x := fun x hx =>
          (hdvd_sub x (hbound x (Multiset.mem_filter.mp hx).1)).2 {x}
            (Multiset.singleton_le.mpr hx) (Multiset.sum_singleton x)
        obtain ⟨γ, hγ_eq⟩ := exists_map_mul_of_dvd hl'_dvd
        have hγ_pos : ∀ y ∈ γ, 0 < y := by
          intro y hy
          have hmem : a * y ∈ l' := hγ_eq ▸ Multiset.mem_map_of_mem _ hy
          have := hpos (a * y) (Multiset.mem_filter.mp hmem).1
          exact Nat.pos_of_mul_pos_left this
        have hγ_bound : ∀ y ∈ γ, y ≤ r / a := by
          intro y hy
          have hmem : a * y ∈ l' := hγ_eq ▸ Multiset.mem_map_of_mem _ hy
          have hle := hbound (a * y) (Multiset.mem_filter.mp hmem).1
          exact (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by rw [mul_comm]; exact hle)
        have hγ_uniq : ∀ k ≤ r / a, subpartitionCount γ k = 1 := by
          intro k hk
          have hak : a * k ≤ r := by
            have := Nat.mul_le_mul_left a hk
            exact this.trans (Nat.mul_div_le r a)
          have hcard : (subparts l (a * k)).card = 1 := huniq (a * k) hak
          change (subparts γ k).card = 1
          rw [Finset.card_eq_one_iff_existsUnique] at hcard ⊢
          obtain ⟨s, hs, hs_uniq⟩ := hcard
          obtain ⟨u, hu_le, hu_sum⟩ := (hdvd_sub (a * k) hak).1 (dvd_mul_right a k)
          have hu_dvd : ∀ x ∈ u, a ∣ x := fun x hx => hl'_dvd x (Multiset.mem_of_le hu_le hx)
          obtain ⟨v, rfl⟩ := exists_map_mul_of_dvd hu_dvd
          have hv_le : v ≤ γ := (multiset_map_mul_le_iff (by omega : 0 < a)).mp (hγ_eq ▸ hu_le)
          have hv_sum : v.sum = k := by
            rw [Multiset.sum_map_mul_left, Multiset.map_id'] at hu_sum
            exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) hu_sum
          refine ⟨v, mem_subparts.mpr ⟨hv_le, hv_sum⟩, fun w hw => ?_⟩
          obtain ⟨hw_le, hw_sum⟩ := mem_subparts.mp hw
          have hv_mem : v.map (a * ·) ∈ subparts l (a * k) :=
            mem_subparts.mpr ⟨(Multiset.map_le_map hv_le).trans
              (hγ_eq ▸ hl_split ▸ Multiset.le_add_left _ _), hu_sum⟩
          have hw_mem : w.map (a * ·) ∈ subparts l (a * k) :=
            mem_subparts.mpr ⟨(Multiset.map_le_map hw_le).trans
              (hγ_eq ▸ hl_split ▸ Multiset.le_add_left _ _),
              by rw [Multiset.sum_map_mul_left, Multiset.map_id', hw_sum]⟩
          have heq : w.map (a * ·) = v.map (a * ·) :=
            (hs_uniq _ hw_mem).trans (hs_uniq _ hv_mem).symm
          exact multiset_map_mul_inj (by omega : 0 < a) heq
        have hγ_perf := ih (r / a) (Nat.div_lt_self (by omega) ha2) hγ_pos hγ_bound hγ_uniq
        rw [isPerfectPartition_iff_existsUnique] at hγ_perf ⊢
        obtain ⟨_, hγ_ex⟩ := hγ_perf
        refine ⟨rfl, fun k hk => ?_⟩
        have hl_sum : l.sum = q + a * γ.sum := by
          rw [hl_split, hγ_eq, Multiset.sum_add, replicate_ones_sum,
            Multiset.sum_map_mul_left, Multiset.map_id']
        have hdisj : ∀ x ∈ Multiset.replicate q 1, ∀ y ∈ γ.map (a * ·), x ≠ y := by
          intro x hx y hy
          rw [Multiset.mem_replicate] at hx
          rw [Multiset.mem_map] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          have := hγ_pos z hz
          rw [hx.2]
          nlinarith
        have hq_le : k / a ≤ γ.sum := by
          have : k / a < γ.sum + 1 :=
            (Nat.div_lt_iff_lt_mul (by omega : 0 < a)).mpr (by nlinarith)
          omega
        obtain ⟨u, ⟨hu_le, hu_sum⟩, hu_uniq⟩ := hγ_ex (k / a) hq_le
        have hrem : k % a ≤ q := by
          have := Nat.mod_lt k (by omega : 0 < a)
          omega
        refine ⟨Multiset.replicate (k % a) 1 + u.map (a * ·), ⟨?_, ?_⟩, ?_⟩
        · rw [hl_split, hγ_eq]
          exact add_le_add (Multiset.replicate_mono 1 hrem) (Multiset.map_le_map hu_le)
        · rw [Multiset.sum_add, replicate_ones_sum, Multiset.sum_map_mul_left, Multiset.map_id',
            hu_sum, Nat.mod_add_div]
        · rintro s ⟨hs_le, hs_sum⟩
          obtain ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂, hs_eq⟩, _⟩ :=
            le_add_split_of_disjoint hdisj (hγ_eq ▸ hl_split ▸ hs_le)
          obtain ⟨t, ht_le, rfl⟩ := Multiset.le_replicate_iff.mp hs₁
          have hs₂_dvd : ∀ x ∈ s₂, a ∣ x := by
            intro x hx
            obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hs₂ hx)
            exact dvd_mul_right a y
          obtain ⟨v, rfl⟩ := exists_map_mul_of_dvd hs₂_dvd
          have hv_le : v ≤ γ := (multiset_map_mul_le_iff (by omega : 0 < a)).mp hs₂
          have hsum_eq : t + a * v.sum = k := by
            rw [← hs_sum, ← hs_eq, Multiset.sum_add, replicate_ones_sum,
              Multiset.sum_map_mul_left, Multiset.map_id']
          have ht_eq : t = k % a := by
            rw [← hsum_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hv_sum : v.sum = k / a := by
            rw [← hsum_eq, Nat.add_mul_div_left _ _ (by omega : 0 < a),
              Nat.div_eq_of_lt (by omega), zero_add]
          rw [← hs_eq, ht_eq, hu_uniq v ⟨hv_le, hv_sum⟩]

private theorem exists_factorization_of_isPerfectPartition {n : ℕ} {β : Multiset ℕ}
    (hβ : IsPerfectPartition n β) :
    ∃ as : List ℕ, (∀ a ∈ as, 2 ≤ a) ∧ as.prod = n + 1 ∧
      β = perfectPartitionOfFactorization as := by
  induction n using Nat.strong_induction_on generalizing β with
  | ind n ih =>
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · have hβ0 : β = 0 := by
        by_contra hne
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpos := hβ.1 a ha
        have hle := Multiset.le_sum_of_mem ha
        have hsum := hβ.2.1
        omega
      exact ⟨[], by simp, by simp, by simp [hβ0, perfectPartitionOfFactorization]⟩
    · have h1_mem : 1 ∈ β := by
        have hc : 0 < (subparts β 1).card := by
          change 0 < subpartitionCount β 1
          rw [perfect_count hβ, ite_eq_left (by omega : 1 ≤ n)]
          exact Nat.zero_lt_one
        obtain ⟨s, hs⟩ := Finset.card_pos.mp hc
        obtain ⟨hs, hsum⟩ := mem_subparts.mp hs
        have hne : s ≠ 0 := by rintro rfl; simp at hsum
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have ha1 : a = 1 := by
          have := hβ.1 a (Multiset.mem_of_le hs ha)
          have := Multiset.le_sum_of_mem ha
          omega
        exact ha1 ▸ Multiset.mem_of_le hs ha
      set q := β.count 1 with hq_def
      have hq_pos : 1 ≤ q := Multiset.count_pos.mpr h1_mem
      set a := q + 1 with ha_def
      have ha2 : 2 ≤ a := by omega
      set β' := β.filter (· ≠ 1) with hβ'_def
      have hβ_split : β = Multiset.replicate q 1 + β' := by
        rw [← Multiset.filter_add_not (· = 1) β]
        congr 1
        exact Multiset.filter_eq' β 1
      have hdisj : ∀ x ∈ Multiset.replicate q 1, ∀ y ∈ β', x ≠ y := by
        intro x hx y hy
        rw [Multiset.mem_replicate] at hx
        exact (Multiset.mem_filter.mp hy).2.symm ∘ (hx.2.symm.trans)
      have hdvd_sub : ∀ m ≤ n,
          (a ∣ m → ∃ u ≤ β', u.sum = m) ∧ (∀ u ≤ β', u.sum = m → a ∣ m) := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ihm =>
          intro hmn
          constructor
          · intro hdiv
            have hc : 0 < (subparts β m).card := by
              change 0 < subpartitionCount β m
              rw [perfect_count hβ, ite_eq_left hmn]
              exact Nat.zero_lt_one
            obtain ⟨s, hs⟩ := Finset.card_pos.mp hc
            obtain ⟨hs, hsum⟩ := mem_subparts.mp hs
            obtain ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂, hs_eq⟩, _⟩ :=
              le_add_split_of_disjoint hdisj (hβ_split ▸ hs)
            obtain ⟨t, ht_le, rfl⟩ := Multiset.le_replicate_iff.mp hs₁
            have ht_sum : t + s₂.sum = m := by
              rw [← hsum, ← hs_eq, Multiset.sum_add, replicate_ones_sum]
            by_cases ht0 : t = 0
            · exact ⟨s₂, hs₂, by omega⟩
            · have hs₂_dvd : a ∣ s₂.sum := (ihm s₂.sum (by omega) (by omega)).2 s₂ hs₂ rfl
              have htdvd : a ∣ t := by
                obtain ⟨c₁, hc₁⟩ := hdiv
                obtain ⟨c₂, hc₂⟩ := hs₂_dvd
                exact ⟨c₁ - c₂, by rw [Nat.mul_sub_left_distrib]; omega⟩
              have := Nat.le_of_dvd (by omega) htdvd
              omega
          · intro u hu hsum
            by_contra hndvd
            set m₀ := a * (m / a) with hm₀_def
            have hm₀_lt : m₀ < m := by
              have hlt := Nat.mod_lt m (by omega : 0 < a)
              have hne : m % a ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
              have := Nat.div_add_mod m a
              omega
            obtain ⟨u₀, hu₀_le, hu₀_sum⟩ :=
              (ihm m₀ hm₀_lt (by omega)).1 (dvd_mul_right a (m / a))
            have hrem : m - m₀ ≤ q := by
              have := Nat.div_add_mod m a
              have := Nat.mod_lt m (by omega : 0 < a)
              omega
            have hmem1 : u ∈ subparts β m :=
              mem_subparts.mpr ⟨hu.trans (hβ_split ▸ Multiset.le_add_left _ _), hsum⟩
            have hmem2 : Multiset.replicate (m - m₀) 1 + u₀ ∈ subparts β m := by
              refine mem_subparts.mpr ⟨?_, ?_⟩
              · rw [hβ_split]
                exact add_le_add (Multiset.replicate_mono 1 hrem) hu₀_le
              · rw [Multiset.sum_add, replicate_ones_sum, hu₀_sum]
                omega
            have hcount : (subparts β m).card = 1 := by
              change subpartitionCount β m = 1
              rw [perfect_count hβ, ite_eq_left hmn]
            have heq := Finset.card_le_one.mp (le_of_eq hcount) _ hmem1 _ hmem2
            have h1u : 1 ∈ u := by
              rw [heq]
              exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
            exact (Multiset.mem_filter.mp (Multiset.mem_of_le hu h1u)).2 rfl
      have hβ'_dvd : ∀ x ∈ β', a ∣ x := fun x hx =>
        (hdvd_sub x (hβ.2.1 ▸ Multiset.le_sum_of_mem (Multiset.mem_filter.mp hx).1)).2
          {x} (Multiset.singleton_le.mpr hx) (Multiset.sum_singleton x)
      obtain ⟨γ, hγ_eq⟩ := exists_map_mul_of_dvd hβ'_dvd
      have hsum_eq : q + a * γ.sum = n := by
        have := hβ.2.1
        rw [hβ_split, hγ_eq, Multiset.sum_add, replicate_ones_sum,
          Multiset.sum_map_mul_left, Multiset.map_id'] at this
        exact this
      have hγ_perf : IsPerfectPartition γ.sum γ := by
        rw [isPerfectPartition_iff_existsUnique]
        refine ⟨rfl, fun k hk => ?_⟩
        have hak : a * k ≤ n := by nlinarith
        have hcard : (subparts β (a * k)).card = 1 := by
          change subpartitionCount β (a * k) = 1
          rw [perfect_count hβ, ite_eq_left hak]
        rw [Finset.card_eq_one_iff_existsUnique] at hcard
        obtain ⟨_, _, hs_uniq⟩ := hcard
        obtain ⟨u, hu_le, hu_sum⟩ := (hdvd_sub (a * k) hak).1 (dvd_mul_right a k)
        have hu_dvd : ∀ x ∈ u, a ∣ x := fun x hx => hβ'_dvd x (Multiset.mem_of_le hu_le hx)
        obtain ⟨v, rfl⟩ := exists_map_mul_of_dvd hu_dvd
        have hv_le : v ≤ γ := (multiset_map_mul_le_iff (by omega : 0 < a)).mp (hγ_eq ▸ hu_le)
        have hv_sum : v.sum = k := by
          rw [Multiset.sum_map_mul_left, Multiset.map_id'] at hu_sum
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) hu_sum
        refine ⟨v, ⟨hv_le, hv_sum⟩, fun w ⟨hw_le, hw_sum⟩ => ?_⟩
        have hv_mem : v.map (a * ·) ∈ subparts β (a * k) :=
          mem_subparts.mpr ⟨(Multiset.map_le_map hv_le).trans
            (hγ_eq ▸ hβ_split ▸ Multiset.le_add_left _ _), hu_sum⟩
        have hw_mem : w.map (a * ·) ∈ subparts β (a * k) :=
          mem_subparts.mpr ⟨(Multiset.map_le_map hw_le).trans
            (hγ_eq ▸ hβ_split ▸ Multiset.le_add_left _ _),
            by rw [Multiset.sum_map_mul_left, Multiset.map_id', hw_sum]⟩
        exact multiset_map_mul_inj (by omega : 0 < a)
          ((hs_uniq _ hw_mem).trans (hs_uniq _ hv_mem).symm)
      have hγ_lt : γ.sum < n := by nlinarith
      obtain ⟨as, has, hprod, hγ_form⟩ := ih γ.sum hγ_lt hγ_perf
      refine ⟨a :: as, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha2
        · exact has x hx
      · rw [List.prod_cons, hprod]
        nlinarith
      · simp only [perfectPartitionOfFactorization, show a - 1 = q by omega]
        rw [hβ_split, hγ_eq, hγ_form]

private theorem perfectPartitionOfFactorization_inj {as bs : List ℕ}
    (has : ∀ a ∈ as, 2 ≤ a) (hbs : ∀ b ∈ bs, 2 ≤ b)
    (heq : perfectPartitionOfFactorization as = perfectPartitionOfFactorization bs) :
    as = bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have hb : 2 ≤ b := hbs b (by simp)
      have h1 : 1 ∈ perfectPartitionOfFactorization (b :: bs) := by
        simp only [perfectPartitionOfFactorization, Multiset.mem_add, Multiset.mem_replicate]
        exact Or.inl ⟨by omega, trivial⟩
      rw [← heq] at h1
      simp [perfectPartitionOfFactorization] at h1
  | cons a as ih =>
    cases bs with
    | nil =>
      have ha : 2 ≤ a := has a (by simp)
      have h1 : 1 ∈ perfectPartitionOfFactorization (a :: as) := by
        simp only [perfectPartitionOfFactorization, Multiset.mem_add, Multiset.mem_replicate]
        exact Or.inl ⟨by omega, trivial⟩
      rw [heq] at h1
      simp [perfectPartitionOfFactorization] at h1
    | cons b bs =>
      have ha : 2 ≤ a := has a (by simp)
      have hb : 2 ≤ b := hbs b (by simp)
      have has' : ∀ x ∈ as, 2 ≤ x := fun x hx => has x (by simp [hx])
      have hbs' : ∀ x ∈ bs, 2 ≤ x := fun x hx => hbs x (by simp [hx])
      have hc := congrArg (Multiset.count 1) heq
      rw [perfectPartitionOfFactorization_count_one a as ha has',
        perfectPartitionOfFactorization_count_one b bs hb hbs'] at hc
      have hab : a = b := by omega
      subst hab
      simp only [perfectPartitionOfFactorization] at heq
      have hmap := add_left_cancel heq
      have htail := multiset_map_mul_inj (by omega : 0 < a) hmap
      rw [ih has' hbs' htail]

private theorem perfectPartitionOfFactorization_mem_iff {as : List ℕ} (has : ∀ a ∈ as, 2 ≤ a)
    {x : ℕ} (hx : 2 ≤ x) :
    x ∈ perfectPartitionOfFactorization as ↔
      ∃ b c : List ℕ, as = b ++ c ∧ b.prod = x ∧ c ≠ [] := by
  induction as generalizing x with
  | nil =>
    simp only [perfectPartitionOfFactorization, Multiset.notMem_zero, false_iff, not_exists,
      not_and]
    intro b c hbc _ hc
    cases b <;> cases c <;> simp at hbc hc
  | cons a as ih =>
    have ha : 2 ≤ a := has a (by simp)
    have has' : ∀ y ∈ as, 2 ≤ y := fun y hy => has y (by simp [hy])
    simp only [perfectPartitionOfFactorization, Multiset.mem_add, Multiset.mem_replicate,
      Multiset.mem_map]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨y, hy, hxy⟩)
      · omega
      · have hypos := perfectPartitionOfFactorization_pos as has' y hy
        by_cases hy1 : y = 1
        · subst hy1
          have has_ne : as ≠ [] := by
            rintro rfl; simp [perfectPartitionOfFactorization] at hy
          exact ⟨[a], as, rfl, by simp [hxy], has_ne⟩
        · obtain ⟨b', c, hbc, hprod, hc⟩ := (ih has' (by omega : 2 ≤ y)).mp hy
          exact ⟨a :: b', c, by simp [hbc], by simp [hprod, hxy], hc⟩
    · rintro ⟨b, c, hbc, hprod, hc⟩
      cases b with
      | nil => simp at hprod; omega
      | cons a' b' =>
        simp only [List.cons_append, List.cons.injEq] at hbc
        obtain ⟨rfl, rfl⟩ := hbc
        right
        cases b' with
        | nil =>
          simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
          subst hprod
          refine ⟨1, ?_, by simp⟩
          cases c with
          | nil => exact absurd rfl hc
          | cons c₀ cs =>
            have hc₀ : 2 ≤ c₀ := has' c₀ (by simp)
            simp only [List.nil_append, perfectPartitionOfFactorization, Multiset.mem_add]
            exact Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
        | cons b₀ bs =>
          have hbprod : 2 ≤ (b₀ :: bs).prod := by
            have hb₀ : 2 ≤ b₀ := has' b₀ (by simp)
            have hbs : 1 ≤ bs.prod := list_prod_pos fun y hy => by
              have := has' y (List.mem_cons_of_mem b₀ (List.mem_append_left c hy)); omega
            simp only [List.prod_cons]
            nlinarith
          refine ⟨(b₀ :: bs).prod, ?_, by rw [← hprod]; simp only [List.prod_cons]⟩
          exact (ih has' hbprod).mpr ⟨b₀ :: bs, c, rfl, rfl, hc⟩

private def orderedFactorizationsAux : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => ∅
  | k + 1, n =>
    if n = 1 then {[]}
    else n.properDivisors.biUnion fun d =>
      (orderedFactorizationsAux k d).image ((n / d) :: ·)

private def orderedFactorizations (n : ℕ) : Finset (List ℕ) :=
  orderedFactorizationsAux n n

private theorem orderedFactorizationsAux_eq (n : ℕ) :
    ∀ k, n ≤ k → orderedFactorizationsAux k n = orderedFactorizations n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hk
    unfold orderedFactorizations
    rcases n with _ | n
    · cases k <;> simp [orderedFactorizationsAux]
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [orderedFactorizationsAux]
      split_ifs
      · rfl
      · refine Finset.biUnion_congr rfl fun d hd => ?_
        have hdn := Nat.mem_properDivisors.mp hd
        rw [ih d hdn.2 k (by omega), ih d hdn.2 n (by omega)]

private theorem mem_orderedFactorizationsAux {n k : ℕ} (hk : n ≤ k) {as : List ℕ} :
    as ∈ orderedFactorizationsAux k n ↔ (∀ a ∈ as, 2 ≤ a) ∧ as.prod = n := by
  induction n using Nat.strong_induction_on generalizing k as with
  | ind n ih =>
    rcases n with _ | n
    · cases k <;> simp only [orderedFactorizationsAux, Finset.notMem_empty, false_iff,
        not_and]
      · intro has hprod
        have : 1 ≤ as.prod := list_prod_pos fun x hx => by have := has x hx; omega
        omega
      · simp only [Nat.zero_ne_one, ↓reduceIte, Nat.properDivisors_zero, Finset.biUnion_empty,
          Finset.notMem_empty, false_iff, not_and]
        intro has hprod
        have : 1 ≤ as.prod := list_prod_pos fun x hx => by have := has x hx; omega
        omega
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [orderedFactorizationsAux]
      split_ifs with h1
      · have hn0 : n = 0 := by omega
        subst hn0
        simp only [Finset.mem_singleton]
        constructor
        · rintro rfl; simp
        · rintro ⟨has, hprod⟩
          cases as with
          | nil => rfl
          | cons a as =>
            have ha := has a (by simp)
            have has_p : 1 ≤ as.prod := list_prod_pos fun x hx => by
              have := has x (by simp [hx]); omega
            simp only [List.prod_cons] at hprod
            nlinarith
      · simp only [Finset.mem_biUnion, Finset.mem_image, Nat.mem_properDivisors]
        constructor
        · rintro ⟨d, ⟨hdvd, hlt⟩, bs, hbs, rfl⟩
          rw [ih d hlt (by omega)] at hbs
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · obtain ⟨q, hq⟩ := hdvd
              have hdpos : 0 < d := Nat.pos_of_dvd_of_pos ⟨q, hq⟩ (by omega)
              have hdiv : (n + 1) / d = q := by rw [hq, Nat.mul_div_cancel_left _ hdpos]
              have : 2 ≤ q := by nlinarith
              omega
            · exact hbs.1 x hx
          · rw [List.prod_cons, hbs.2, Nat.div_mul_cancel hdvd]
        · rintro ⟨has, hprod⟩
          cases as with
          | nil => simp at hprod; omega
          | cons a bs =>
            have ha : 2 ≤ a := has a (by simp)
            have hbs : ∀ x ∈ bs, 2 ≤ x := fun x hx => has x (by simp [hx])
            have hbs_pos : 1 ≤ bs.prod := list_prod_pos fun x hx => by have := hbs x hx; omega
            rw [List.prod_cons] at hprod
            refine ⟨bs.prod, ⟨⟨a, by rw [mul_comm, hprod]⟩, by nlinarith⟩, bs, ?_, ?_⟩
            · exact (ih bs.prod (by nlinarith) (by nlinarith)).mpr ⟨hbs, rfl⟩
            · simp [← hprod, Nat.mul_div_cancel _ (by omega : 0 < bs.prod)]

private theorem mem_orderedFactorizations {n : ℕ} {as : List ℕ} :
    as ∈ orderedFactorizations n ↔ (∀ a ∈ as, 2 ≤ a) ∧ as.prod = n :=
  mem_orderedFactorizationsAux (le_refl n)

private theorem card_orderedFactorizations (n : ℕ) :
    (orderedFactorizations n).card = orderedFactorizationCount n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · decide
    · decide
    · rw [orderedFactorizationCount_eq_sum (by omega : 2 ≤ n + 2)]
      change (orderedFactorizationsAux (n + 2) (n + 2)).card = _
      rw [orderedFactorizationsAux, ite_eq_right (by omega : n + 2 ≠ 1)]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hdn := Nat.mem_properDivisors.mp hd
        rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          orderedFactorizationsAux_eq d (n + 1) (by omega), ih d hdn.2]
      · intro d₁ hd₁ d₂ hd₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro l hl₁ hl₂
        obtain ⟨bs₁, _, rfl⟩ := Finset.mem_image.mp hl₁
        obtain ⟨bs₂, _, heq⟩ := Finset.mem_image.mp hl₂
        have hdn₁ := Nat.mem_properDivisors.mp hd₁
        have hdn₂ := Nat.mem_properDivisors.mp hd₂
        have hq : (n + 2) / d₁ = (n + 2) / d₂ := (List.cons.inj heq).1.symm
        have hmul₁ := Nat.div_mul_cancel hdn₁.1
        have hmul₂ := Nat.div_mul_cancel hdn₂.1
        have hqpos : 0 < (n + 2) / d₁ := Nat.div_pos (le_of_lt hdn₁.2)
          (Nat.pos_of_dvd_of_pos hdn₁.1 (by omega))
        rw [hq] at hmul₁
        exact hne (Nat.eq_of_mul_eq_mul_left (hq ▸ hqpos) (hmul₁.trans hmul₂.symm))

private theorem card_orderedFactorizations_head_eq (m d : ℕ) (hd : 2 ≤ d) :
    ((orderedFactorizations m).filter fun as => as.head? = some d).card =
      if d ∣ m then orderedFactorizationCount (m / d) else 0 := by
  split_ifs with hdvd
  · rw [← card_orderedFactorizations (m / d)]
    symm
    refine Finset.card_bij (fun bs _ => d :: bs) ?_ ?_ ?_
    · intro bs hbs
      rw [mem_orderedFactorizations] at hbs
      rw [Finset.mem_filter, mem_orderedFactorizations]
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hd
        · exact hbs.1 x hx
      · rw [List.prod_cons, hbs.2, Nat.mul_div_cancel' hdvd]
    · intro bs₁ _ bs₂ _ h
      exact (List.cons.inj h).2
    · intro as has
      rw [Finset.mem_filter, mem_orderedFactorizations] at has
      obtain ⟨⟨has_ge, has_prod⟩, hhead⟩ := has
      cases as with
      | nil => simp at hhead
      | cons a bs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        refine ⟨bs, mem_orderedFactorizations.mpr ⟨fun x hx => has_ge x (by simp [hx]), ?_⟩, rfl⟩
        rw [List.prod_cons] at has_prod
        rw [← has_prod, Nat.mul_div_cancel_left _ (by omega : 0 < a)]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro as has
    rw [Finset.mem_filter, mem_orderedFactorizations] at has
    cases as with
    | nil => simp at has
    | cons a bs =>
      simp only [List.head?_cons, Option.some.injEq] at has
      obtain ⟨⟨_, hprod⟩, rfl⟩ := has
      rw [List.prod_cons] at hprod
      exact hdvd ⟨bs.prod, hprod.symm⟩

private theorem card_orderedFactorizations_getLast_eq (m d : ℕ) (hd : 2 ≤ d) :
    ((orderedFactorizations m).filter fun as => as.getLast? = some d).card =
      if d ∣ m then orderedFactorizationCount (m / d) else 0 := by
  rw [← card_orderedFactorizations_head_eq m d hd]
  refine Finset.card_bij (fun as _ => as.reverse) ?_ ?_ ?_
  · intro as has
    rw [Finset.mem_filter, mem_orderedFactorizations] at has ⊢
    refine ⟨⟨fun x hx => has.1.1 x (List.mem_reverse.mp hx), by simp [has.1.2]⟩, ?_⟩
    rw [List.head?_reverse, has.2]
  · intro as₁ _ as₂ _ h
    exact List.reverse_injective h
  · intro as has
    rw [Finset.mem_filter, mem_orderedFactorizations] at has
    refine ⟨as.reverse, ?_, List.reverse_reverse as⟩
    rw [Finset.mem_filter, mem_orderedFactorizations]
    refine ⟨⟨fun x hx => has.1.1 x (List.mem_reverse.mp hx), by simp [has.1.2]⟩, ?_⟩
    rw [List.getLast?_reverse, has.2]

private theorem prefix_prod_unique {b₁ c₁ b₂ c₂ : List ℕ}
    (h1 : ∀ a ∈ b₁, 2 ≤ a) (h2 : ∀ a ∈ b₂, 2 ≤ a)
    (happ : b₁ ++ c₁ = b₂ ++ c₂) (hprod : b₁.prod = b₂.prod) :
    b₁ = b₂ ∧ c₁ = c₂ := by
  induction b₁ generalizing b₂ with
  | nil =>
    cases b₂ with
    | nil => exact ⟨rfl, happ⟩
    | cons x xs =>
      have hx := h2 x (by simp)
      have hxs : 1 ≤ xs.prod := list_prod_pos fun y hy => by
        have := h2 y (by simp [hy]); omega
      simp only [List.prod_nil, List.prod_cons] at hprod
      nlinarith
  | cons x xs ih =>
    cases b₂ with
    | nil =>
      have hx := h1 x (by simp)
      have hxs : 1 ≤ xs.prod := list_prod_pos fun y hy => by
        have := h1 y (by simp [hy]); omega
      simp only [List.prod_nil, List.prod_cons] at hprod
      nlinarith
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at happ
      obtain ⟨rfl, happ'⟩ := happ
      simp only [List.prod_cons] at hprod
      have hx : 2 ≤ x := h1 x (by simp)
      have hprod' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < x) hprod
      obtain ⟨rfl, rfl⟩ := ih (fun a ha => h1 a (by simp [ha])) (fun a ha => h2 a (by simp [ha]))
        happ' hprod'
      exact ⟨rfl, rfl⟩

private theorem card_orderedFactorizations_mem_part (m d : ℕ) (hd : 2 ≤ d) (hdm : d < m) :
    ((orderedFactorizations m).filter fun as =>
        d ∈ perfectPartitionOfFactorization as).card =
      if d ∣ m then orderedFactorizationCount d * orderedFactorizationCount (m / d) else 0 := by
  split_ifs with hdvd
  · rw [← card_orderedFactorizations d, ← card_orderedFactorizations (m / d), ← Finset.card_product]
    symm
    refine Finset.card_bij (fun p _ => p.1 ++ p.2) ?_ ?_ ?_
    · rintro ⟨b, c⟩ hbc
      rw [Finset.mem_product, mem_orderedFactorizations, mem_orderedFactorizations] at hbc
      rw [Finset.mem_filter, mem_orderedFactorizations]
      have hge : ∀ x ∈ b ++ c, 2 ≤ x := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hbc.1.1 x hx
        · exact hbc.2.1 x hx
      have hcne : c ≠ [] := by
        rintro rfl
        have hprod := hbc.2.2
        simp only [List.prod_nil] at hprod
        obtain ⟨k, hk⟩ := hdvd
        have hk2 : 2 ≤ k := by nlinarith
        have hdiv : m / d = k := by rw [hk, Nat.mul_div_cancel_left _ (by omega : 0 < d)]
        omega
      refine ⟨⟨hge, by rw [List.prod_append, hbc.1.2, hbc.2.2, Nat.mul_div_cancel' hdvd]⟩, ?_⟩
      exact (perfectPartitionOfFactorization_mem_iff hge hd).mpr ⟨b, c, rfl, hbc.1.2, hcne⟩
    · rintro ⟨b₁, c₁⟩ h₁ ⟨b₂, c₂⟩ h₂ heq
      rw [Finset.mem_product, mem_orderedFactorizations, mem_orderedFactorizations] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := prefix_prod_unique h₁.1.1 h₂.1.1 heq (h₁.1.2.trans h₂.1.2.symm)
      rfl
    · intro as has
      rw [Finset.mem_filter, mem_orderedFactorizations] at has
      obtain ⟨⟨hge, hprod⟩, hmem⟩ := has
      obtain ⟨b, c, rfl, hbprod, _⟩ := (perfectPartitionOfFactorization_mem_iff hge hd).mp hmem
      refine ⟨(b, c), ?_, rfl⟩
      rw [Finset.mem_product, mem_orderedFactorizations, mem_orderedFactorizations]
      refine ⟨⟨fun x hx => hge x (List.mem_append_left _ hx), hbprod⟩,
        ⟨fun x hx => hge x (List.mem_append_right _ hx), ?_⟩⟩
      rw [List.prod_append, hbprod] at hprod
      rw [← hprod, Nat.mul_div_cancel_left _ (by omega : 0 < d)]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro as has
    rw [Finset.mem_filter, mem_orderedFactorizations] at has
    obtain ⟨⟨hge, hprod⟩, hmem⟩ := has
    obtain ⟨b, c, rfl, hbprod, _⟩ := (perfectPartitionOfFactorization_mem_iff hge hd).mp hmem
    rw [List.prod_append, hbprod] at hprod
    exact hdvd ⟨c.prod, hprod.symm⟩

/-! ### Order-1 double-perfect partitions (Lee's theorems) -/

/-- **Lee's form of double-perfect partitions.** Let $N \ge 4$ and let $\lambda$ be a
double-perfect partition of $N$ of order $1$. Then there are integers $q_1 \ge 2$ and
$q_2 \ge 1$, with $q_2 = 1$ unless $q_1 = 3$, an integer $k \ge 2$ and integers
$q_3, \dots, q_k \ge 1$ such that, with $B = q_1 + 2q_2 - 1$,
$\lambda = (1^{q_1}, 2^{q_2}, B^{q_3}, (B(q_3+1))^{q_4}, \dots,
(B(q_3+1) \cdots (q_{k-1}+1))^{q_k})$ (for $k = 2$ the only parts are $1$ and $2$). That is, the
parts other than $1^{q_1}$ and $2^{q_2}$ are $B$ times the parts of the perfect partition
$(1^{q_3}, (q_3+1)^{q_4}, \dots, ((q_3+1) \cdots (q_{k-1}+1))^{q_k})$ attached to the ordered
factorization $(q_3+1)(q_4+1) \cdots (q_k+1)$.

The hypothesis $N \ge 4$ is needed: $(1^3)$ is a double-perfect partition of $3$ of order $1$
but has no part $2$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Proposition 1 (Lee), display (3) (`integers-2025-A109-prop-1`). -/
public theorem doublePerfect_form (N : ℕ) (hN : 4 ≤ N) (l : Multiset ℕ)
    (hl : IsDoublePerfectOfOrder 1 N l) :
    ∃ q₁ q₂ : ℕ, ∃ qs : List ℕ, 2 ≤ q₁ ∧ 1 ≤ q₂ ∧ (∀ q ∈ qs, 1 ≤ q) ∧ (q₁ ≠ 3 → q₂ = 1) ∧
      l = Multiset.replicate q₁ 1 + Multiset.replicate q₂ 2 +
        (perfectPartitionOfFactorization (qs.map (· + 1))).map ((q₁ + 2 * q₂ - 1) * ·) := by
  obtain ⟨β, hβ, ⟨hc, rfl⟩ | ⟨h2, rfl⟩⟩ := (isDoublePerfect_one_iff N (by omega) l).mp hl
  · obtain ⟨as, has, hprod, rfl⟩ := exists_factorization_of_isPerfectPartition hβ
    cases as with
    | nil => simp at hprod; omega
    | cons a₁ as' =>
      have ha₁ : 2 ≤ a₁ := has a₁ (by simp)
      have has' : ∀ x ∈ as', 2 ≤ x := fun x hx => has x (by simp [hx])
      rw [perfectPartitionOfFactorization_count_one a₁ as' ha₁ has'] at hc
      have ha₁_eq : a₁ = 2 := by omega
      subst ha₁_eq
      cases as' with
      | nil => simp at hprod; omega
      | cons a₂ as'' =>
        have ha₂ : 2 ≤ a₂ := has' a₂ (by simp)
        have has'' : ∀ x ∈ as'', 2 ≤ x := fun x hx => has' x (by simp [hx])
        refine ⟨3, a₂ - 1, as''.map (· - 1), by omega, by omega, ?_, by simp, ?_⟩
        · intro q hq
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
          have := has'' x hx; omega
        · have hmap' : (as''.map (· - 1)).map (· + 1) = as'' := by
            rw [List.map_map]
            conv_rhs => rw [← List.map_id' as'']
            exact List.map_congr_left fun x hx => by have := has'' x hx; simp; omega
          rw [hmap']
          simp only [perfectPartitionOfFactorization, show 2 - 1 = 1 by rfl,
            Multiset.replicate_one, Multiset.map_add, Multiset.map_replicate, mul_one,
            Multiset.map_map]
          have hB : 3 + 2 * (a₂ - 1) - 1 = 2 * a₂ := by omega
          rw [hB]
          have hones : ({1} : Multiset ℕ) + {1, 1} = Multiset.replicate 3 1 := by decide
          have hcomp : ((2 * ·) ∘ (a₂ * ·)) = ((2 * a₂) * ·) := by
            ext x; simp [mul_assoc]
          rw [hcomp]
          calc ({1} : Multiset ℕ) + (Multiset.replicate (a₂ - 1) 2 +
                (perfectPartitionOfFactorization as'').map ((2 * a₂) * ·)) + {1, 1}
              = ({1} + {1, 1}) + Multiset.replicate (a₂ - 1) 2 +
                (perfectPartitionOfFactorization as'').map ((2 * a₂) * ·) := by abel
            _ = Multiset.replicate 3 1 + Multiset.replicate (a₂ - 1) 2 +
                (perfectPartitionOfFactorization as'').map ((2 * a₂) * ·) := by rw [hones]
  · obtain ⟨as, has, hprod, rfl⟩ := exists_factorization_of_isPerfectPartition hβ
    cases as with
    | nil => simp at hprod; omega
    | cons a₁ as' =>
      have ha₁ : 2 ≤ a₁ := has a₁ (by simp)
      have has' : ∀ x ∈ as', 2 ≤ x := fun x hx => has x (by simp [hx])
      have ha₁_ge : 3 ≤ a₁ := by
        by_contra hlt
        have ha₁2 : a₁ = 2 := by omega
        subst ha₁2
        have has'_ne : as' ≠ [] := by
          rintro rfl; simp at hprod; omega
        exact h2 ((perfectPartitionOfFactorization_mem_iff has (by omega : 2 ≤ 2)).mpr
          ⟨[2], as', rfl, by simp, has'_ne⟩)
      refine ⟨a₁ - 1, 1, as'.map (· - 1), by omega, le_refl 1, ?_, fun _ => rfl, ?_⟩
      · intro q hq
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
        have := has' x hx; omega
      · have hmap' : (as'.map (· - 1)).map (· + 1) = as' := by
          rw [List.map_map]
          conv_rhs => rw [← List.map_id' as']
          exact List.map_congr_left fun x hx => by have := has' x hx; simp; omega
        rw [hmap', show a₁ - 1 + 2 * 1 - 1 = a₁ by omega, Multiset.replicate_one]
        simp only [perfectPartitionOfFactorization]
        abel

/-- **Lee's two forms of double-perfect partitions.** For an integer $B$, an integer $k \ge 2$ and
integers $q_3, \dots, q_k \ge 1$, write $T_B(q_3, \dots, q_k)$ for the parts
$B^{q_3}, (B(q_3+1))^{q_4}, \dots, (B(q_3+1) \cdots (q_{k-1}+1))^{q_k}$ (no parts when $k = 2$).
Let $N \ge 4$ and let $\lambda$ be a double-perfect partition of $N$ of order $1$. Then either
$\lambda = (1^3, 2^{q_2}, T_{2(q_2+1)}(q_3, \dots, q_k))$ for some $q_2 > 1$, some $k \ge 2$ and
some $q_3, \dots, q_k \ge 1$, or $\lambda = (1^{q_1}, 2, T_{q_1+1}(q_3, \dots, q_k))$ for some
$q_1 \ge 2$, some $k \ge 2$ and some $q_3, \dots, q_k \ge 1$.

The hypothesis $N \ge 4$ is needed, as for Lee's form of double-perfect partitions: $(1^3)$ is a
double-perfect partition of $3$ of order $1$ of neither form.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Corollary 1 with displays (5), (6) (`integers-2025-A109-cor-1`). -/
public theorem doublePerfect_lee_forms (N : ℕ) (hN : 4 ≤ N) (l : Multiset ℕ)
    (hl : IsDoublePerfectOfOrder 1 N l) :
    (∃ q₂ : ℕ, ∃ qs : List ℕ, 1 < q₂ ∧ (∀ q ∈ qs, 1 ≤ q) ∧
      l = Multiset.replicate 3 1 + Multiset.replicate q₂ 2 +
        (perfectPartitionOfFactorization (qs.map (· + 1))).map ((2 * (q₂ + 1)) * ·)) ∨
    (∃ q₁ : ℕ, ∃ qs : List ℕ, 2 ≤ q₁ ∧ (∀ q ∈ qs, 1 ≤ q) ∧
      l = Multiset.replicate q₁ 1 + {2} +
        (perfectPartitionOfFactorization (qs.map (· + 1))).map ((q₁ + 1) * ·)) := by
  obtain ⟨q₁, q₂, qs, hq₁, hq₂, hqs, himp, rfl⟩ := doublePerfect_form N hN l hl
  by_cases hq2 : q₂ = 1
  · subst hq2
    right
    refine ⟨q₁, qs, hq₁, hqs, ?_⟩
    rw [Multiset.replicate_one, show q₁ + 2 * 1 - 1 = q₁ + 1 by omega]
  · left
    have hq1_eq : q₁ = 3 := by
      by_contra hne
      exact hq2 (himp hne)
    subst hq1_eq
    refine ⟨q₂, qs, by omega, hqs, ?_⟩
    rw [show 3 + 2 * q₂ - 1 = 2 * (q₂ + 1) by omega]

/-- **Lee's count of double-perfect partitions.** Let $f(m)$ be the number of ordered
factorizations of $m$ into factors greater than $1$, with $f(0) = 0$ and $f(1) = 1$. For every
$n \ge 4$, the number $d(n)$ of double-perfect partitions of $n$ of order $1$ is $f(n-1)$ unless
$n \equiv 1 \pmod 4$, in which case $d(n) = f(n-1) - f((n-1)/4)$.

The hypothesis $n \ge 4$ is needed: for $n = 3$ both perfect partitions $(1^3)$ and $(1, 2)$ are
double-perfect of order $1$ while $f(2) = 1$, and for $n = 1$ the partition $(1)$ is
double-perfect of order $1$ while $f(0) = 0$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Theorem 1 (Lee), display (4) (`integers-2025-A109-thm-1`). -/
public theorem doublePerfect_ncard (n : ℕ) (hn : 4 ≤ n) :
    ({l | IsDoublePerfectOfOrder 1 n l}.ncard : ℤ) =
      if n % 4 = 1 then
        (orderedFactorizationCount (n - 1) : ℤ) - orderedFactorizationCount ((n - 1) / 4)
      else orderedFactorizationCount (n - 1) := by
  let F := orderedFactorizations (n - 1)
  let F₁ := F.filter fun as => as.head? = some 2
  let F₂ := F.filter fun as => as.head? ≠ some 2
  let S₁ := F₁.image fun as => perfectPartitionOfFactorization as + {1, 1}
  let S₂ := F₂.image fun as => perfectPartitionOfFactorization as + {2}
  have hset : {l | IsDoublePerfectOfOrder 1 n l} = ((S₁ ∪ S₂ : Finset (Multiset ℕ)) : Set _) := by
    ext l
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_union, Finset.mem_image, S₁, S₂, F₁,
      F₂, F, Finset.mem_filter, mem_orderedFactorizations]
    rw [isDoublePerfect_one_iff n (by omega) l]
    constructor
    · rintro ⟨β, hβ, ⟨hc, rfl⟩ | ⟨h2, rfl⟩⟩
      · obtain ⟨as, has, hprod, rfl⟩ := exists_factorization_of_isPerfectPartition hβ
        cases as with
        | nil => simp at hprod; omega
        | cons a as' =>
          have ha : 2 ≤ a := has a (by simp)
          have has' : ∀ x ∈ as', 2 ≤ x := fun x hx => has x (by simp [hx])
          rw [perfectPartitionOfFactorization_count_one a as' ha has'] at hc
          exact Or.inl ⟨a :: as', ⟨⟨has, by omega⟩, by simp; omega⟩, rfl⟩
      · obtain ⟨as, has, hprod, rfl⟩ := exists_factorization_of_isPerfectPartition hβ
        cases as with
        | nil => simp at hprod; omega
        | cons a as' =>
          have hne : a ≠ 2 := by
            rintro rfl
            have has'_ne : as' ≠ [] := by rintro rfl; simp at hprod; omega
            exact h2 ((perfectPartitionOfFactorization_mem_iff has (by omega : 2 ≤ 2)).mpr
              ⟨[2], as', rfl, by simp, has'_ne⟩)
          exact Or.inr ⟨a :: as', ⟨⟨has, by omega⟩, by simp [hne]⟩, rfl⟩
    · rintro (⟨as, ⟨⟨has, hprod⟩, hhead⟩, rfl⟩ | ⟨as, ⟨⟨has, hprod⟩, hhead⟩, rfl⟩)
      · cases as with
        | nil => simp at hhead
        | cons a as' =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          refine ⟨perfectPartitionOfFactorization (2 :: as'), ?_, Or.inl ⟨?_, rfl⟩⟩
          · have hperf := perfectPartitionOfFactorization_isPerfect (2 :: as') has
            rwa [hprod, show n - 1 - 1 = n - 2 by omega] at hperf
          · rw [perfectPartitionOfFactorization_count_one 2 as' (le_refl 2)
              (fun x hx => has x (by simp [hx]))]
      · cases as with
        | nil => simp at hprod; omega
        | cons a as' =>
          simp only [List.head?_cons, ne_eq, Option.some.injEq] at hhead
          refine ⟨perfectPartitionOfFactorization (a :: as'), ?_, Or.inr ⟨?_, rfl⟩⟩
          · have hperf := perfectPartitionOfFactorization_isPerfect (a :: as') has
            rwa [hprod, show n - 1 - 1 = n - 2 by omega] at hperf
          · rw [perfectPartitionOfFactorization_mem_iff has (by omega : 2 ≤ 2)]
            rintro ⟨b, c, hbc, hbprod, _⟩
            cases b with
            | nil => simp at hbprod
            | cons b₀ bs =>
              simp only [List.cons_append, List.cons.injEq] at hbc
              obtain ⟨rfl, has'_eq⟩ := hbc
              have ha : 2 ≤ a := has a (by simp)
              have hbs : 1 ≤ bs.prod := list_prod_pos fun x hx => by
                have := has x (by simp [has'_eq, hx]); omega
              simp only [List.prod_cons] at hbprod
              have : a ≤ 2 := by nlinarith
              omega
  have hS₁ : S₁.card = F₁.card := by
    apply Finset.card_image_of_injOn
    intro as has bs hbs heq
    rw [Finset.mem_coe, Finset.mem_filter, mem_orderedFactorizations] at has hbs
    exact perfectPartitionOfFactorization_inj has.1.1 hbs.1.1 (add_right_cancel heq)
  have hS₂ : S₂.card = F₂.card := by
    apply Finset.card_image_of_injOn
    intro as has bs hbs heq
    rw [Finset.mem_coe, Finset.mem_filter, mem_orderedFactorizations] at has hbs
    exact perfectPartitionOfFactorization_inj has.1.1 hbs.1.1 (add_right_cancel heq)
  have hF_sum : F₁.card + F₂.card = orderedFactorizationCount (n - 1) := by
    rw [← card_orderedFactorizations (n - 1)]
    exact Finset.card_filter_add_card_filter_not _
  have hinter : (S₁ ∩ S₂).card =
      if n % 4 = 1 then orderedFactorizationCount ((n - 1) / 4) else 0 := by
    have hdvd_iff : 4 ∣ n - 1 ↔ n % 4 = 1 := by omega
    trans (if 4 ∣ n - 1 then orderedFactorizationCount ((n - 1) / 4) else 0)
    swap
    · by_cases h : n % 4 = 1
      · rw [ite_eq_left h, ite_eq_left (hdvd_iff.mpr h)]
      · rw [ite_eq_right h, ite_eq_right (fun hd => h (hdvd_iff.mp hd))]
    rw [← card_orderedFactorizations_head_eq (n - 1) 4 (by decide)]
    symm
    refine Finset.card_bij (fun as _ => perfectPartitionOfFactorization as + {2}) ?_ ?_ ?_
    · intro as has
      rw [Finset.mem_filter, mem_orderedFactorizations] at has
      cases as with
      | nil => simp at has
      | cons a bs =>
        simp only [List.head?_cons, Option.some.injEq] at has
        obtain ⟨⟨hge, hprod⟩, rfl⟩ := has
        have hbs : ∀ x ∈ bs, 2 ≤ x := fun x hx => hge x (by simp [hx])
        rw [Finset.mem_inter]
        constructor
        · rw [Finset.mem_image]
          refine ⟨2 :: 2 :: bs, ?_, ?_⟩
          · rw [Finset.mem_filter, mem_orderedFactorizations]
            refine ⟨⟨?_, ?_⟩, rfl⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · rcases List.mem_cons.mp hx with rfl | hx
                · omega
                · exact hbs x hx
            · simp only [List.prod_cons] at hprod ⊢; linarith
          · simp only [perfectPartitionOfFactorization, show 4 - 1 = 3 by rfl,
              show 2 - 1 = 1 by rfl, Multiset.replicate_one, Multiset.map_add,
              Multiset.map_singleton, mul_one, Multiset.map_map]
            have hcomp : ((2 * ·) ∘ (2 * ·)) = (4 * ·) := by ext x; simp; ring
            rw [hcomp]
            have hones : ({1} : Multiset ℕ) + {1, 1} = Multiset.replicate 3 1 := by decide
            calc ({1} : Multiset ℕ) + ({2} + (perfectPartitionOfFactorization bs).map (4 * ·)) +
                  {1, 1}
                = ({1} + {1, 1}) + (perfectPartitionOfFactorization bs).map (4 * ·) + {2} := by
                  abel
              _ = Multiset.replicate 3 1 +
                  (perfectPartitionOfFactorization bs).map (4 * ·) + {2} := by rw [hones]
        · rw [Finset.mem_image]
          exact ⟨4 :: bs, Finset.mem_filter.mpr
            ⟨mem_orderedFactorizations.mpr ⟨hge, hprod⟩, by simp⟩, rfl⟩
    · intro as₁ h₁ as₂ h₂ heq
      rw [Finset.mem_filter, mem_orderedFactorizations] at h₁ h₂
      exact perfectPartitionOfFactorization_inj h₁.1.1 h₂.1.1 (add_right_cancel heq)
    · intro l hl
      rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hl
      obtain ⟨⟨as₁, has₁, hl₁⟩, ⟨as₂, has₂, hl₂⟩⟩ := hl
      rw [Finset.mem_filter, mem_orderedFactorizations] at has₁ has₂
      cases as₂ with
      | nil => simp at has₂; omega
      | cons a₂ bs₂ =>
        have ha₂ : 2 ≤ a₂ := has₂.1.1 a₂ (by simp)
        have hbs₂ : ∀ x ∈ bs₂, 2 ≤ x := fun x hx => has₂.1.1 x (by simp [hx])
        cases as₁ with
        | nil => simp at has₁
        | cons a₁ bs₁ =>
          simp only [List.head?_cons, Option.some.injEq] at has₁
          obtain ⟨⟨hge₁, hprod₁⟩, rfl⟩ := has₁
          have hbs₁ : ∀ x ∈ bs₁, 2 ≤ x := fun x hx => hge₁ x (by simp [hx])
          have hc1 : l.count 1 = 3 := by
            rw [← hl₁, Multiset.count_add,
              perfectPartitionOfFactorization_count_one 2 bs₁ (le_refl 2) hbs₁]
            decide
          have hc2 : l.count 1 = a₂ - 1 := by
            rw [← hl₂, Multiset.count_add,
              perfectPartitionOfFactorization_count_one a₂ bs₂ ha₂ hbs₂]
            simp
          have ha₂_eq : a₂ = 4 := by omega
          subst ha₂_eq
          refine ⟨4 :: bs₂, Finset.mem_filter.mpr
            ⟨mem_orderedFactorizations.mpr has₂.1, rfl⟩, hl₂⟩
  rw [hset, Set.ncard_coe_finset]
  have hcard := Finset.card_union_add_card_inter S₁ S₂
  by_cases hmod : n % 4 = 1
  · rw [ite_eq_left hmod] at hinter ⊢
    zify [hS₁, hS₂] at hcard hF_sum hinter ⊢
    linarith
  · rw [ite_eq_right hmod] at hinter ⊢
    zify [hS₁, hS₂] at hcard hF_sum hinter ⊢
    linarith

/-! ### Type-A double-perfect partitions -/

/-- **Shapes of Type-A double-perfect partitions.** Let $r \ge 1$ and $N \ge 2(r+1)$. For a
finite sequence $(a_1, \dots, a_k)$ write
$P(a_1, \dots, a_k) = (1^{a_1-1}, a_1^{a_2-1}, \dots, (a_1\cdots a_{k-1})^{a_k-1})$ for the
partition that MacMahon's bijection attaches to the ordered factorization $a_1 \cdots a_k$,
where $x^e$ denotes $e$ parts equal to $x$, and let $\cup$ join parts with multiplicity. Every
Type-A double-perfect partition $\lambda$ of $N$ of order $r$ has one of two shapes. Either
there are $k \ge 1$ and integers $a_2, \dots, a_k \ge 2$ with $(r+1) a_2 \cdots a_k = N - r$ and
$\lambda = (1^{r+1}) \cup P(r+1, a_2, \dots, a_k) =
(1^{2r+1}, (r+1)^{a_2-1}, ((r+1)a_2)^{a_3-1}, \dots)$; or there are $k \ge 0$ and integers
$a_1, \dots, a_k \ge 2$ with $a_1 \cdots a_k = N - r$, with $a_1 \ne r + 1$ if $k \ge 1$, and
$\lambda = P(a_1, \dots, a_k) \cup (r+1)$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Corollary 2 with displays (14)-(17) (`integers-2025-A109-cor-2`). -/
public theorem typeADoublePerfect_forms (r N : ℕ) (hr : 1 ≤ r) (hN : 2 * (r + 1) ≤ N)
    (l : Multiset ℕ) (hl : IsTypeADoublePerfect r N l) :
    (∃ as : List ℕ, (∀ a ∈ as, 2 ≤ a) ∧ (r + 1) * as.prod = N - r ∧
      l = Multiset.replicate (r + 1) 1 + perfectPartitionOfFactorization ((r + 1) :: as)) ∨
    (∃ as : List ℕ, (∀ a ∈ as, 2 ≤ a) ∧ as.prod = N - r ∧ as.head? ≠ some (r + 1) ∧
      l = perfectPartitionOfFactorization as + {r + 1}) := by
  obtain ⟨β, hβ, ⟨hc, rfl⟩ | ⟨hne, _, rfl⟩⟩ := (isTypeADoublePerfect_iff r N hr hN l).mp hl
  · obtain ⟨bs, hbs, hprod, rfl⟩ := exists_factorization_of_isPerfectPartition hβ
    cases bs with
    | nil => simp at hprod; omega
    | cons a as =>
      have ha : 2 ≤ a := hbs a (by simp)
      have has : ∀ x ∈ as, 2 ≤ x := fun x hx => hbs x (by simp [hx])
      rw [perfectPartitionOfFactorization_count_one a as ha has] at hc
      have ha_eq : a = r + 1 := by omega
      subst ha_eq
      rw [List.prod_cons] at hprod
      exact Or.inl ⟨as, has, by omega, add_comm _ _⟩
  · obtain ⟨bs, hbs, hprod, rfl⟩ := exists_factorization_of_isPerfectPartition hβ
    cases bs with
    | nil => simp at hprod; omega
    | cons a as =>
      have ha : 2 ≤ a := hbs a (by simp)
      have has : ∀ x ∈ as, 2 ≤ x := fun x hx => hbs x (by simp [hx])
      rw [perfectPartitionOfFactorization_count_one a as ha has] at hne
      exact Or.inr ⟨a :: as, hbs, by omega, by simp; omega, rfl⟩

/-- **Number of Type-A double-perfect partitions.** Let $f(n)$ be the number of ordered
factorizations of $n$ into factors greater than $1$. Let $r \ge 1$ and $N \ge 2(r+1)$, that is,
$1 \le r \le \lfloor (N-2)/2 \rfloor$, and put $M = 2(r+1)$. The number $d_r(N)$ of Type-A
double-perfect partitions of $N$ of order $r$ is
$f(N-r) - f((N-r)/M) - (f(r+1) - 1) f((N-r)/(r+1))$ if $N \equiv r \pmod M$,
$f(N-r) - (f(r+1) - 1) f((N-r)/(r+1))$ if $N \equiv -1 \pmod M$, and $f(N-r)$ otherwise.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Theorem 3, display (18) (`integers-2025-A109-thm-3`). -/
public theorem typeADoublePerfect_ncard (r N : ℕ) (hr : 1 ≤ r) (hN : 2 * (r + 1) ≤ N) :
    ({l | IsTypeADoublePerfect r N l}.ncard : ℤ) =
      if N % (2 * (r + 1)) = r then
        (orderedFactorizationCount (N - r) : ℤ) -
          orderedFactorizationCount ((N - r) / (2 * (r + 1))) -
          ((orderedFactorizationCount (r + 1) : ℤ) - 1) *
            orderedFactorizationCount ((N - r) / (r + 1))
      else if N % (2 * (r + 1)) = 2 * (r + 1) - 1 then
        (orderedFactorizationCount (N - r) : ℤ) -
          ((orderedFactorizationCount (r + 1) : ℤ) - 1) *
            orderedFactorizationCount ((N - r) / (r + 1))
      else orderedFactorizationCount (N - r) := by
  let F := orderedFactorizations (N - r)
  let F₁ := F.filter fun as => as.head? = some (r + 1)
  let F₂ := F.filter fun as =>
    as.head? ≠ some (r + 1) ∧ r + 1 ∉ perfectPartitionOfFactorization as
  let Fbad := F.filter fun as =>
    as.head? ≠ some (r + 1) ∧ r + 1 ∈ perfectPartitionOfFactorization as
  let S₁ := F₁.image fun as => perfectPartitionOfFactorization as + Multiset.replicate (r + 1) 1
  let S₂ := F₂.image fun as => perfectPartitionOfFactorization as + {r + 1}
  have hset : {l | IsTypeADoublePerfect r N l} = ((S₁ ∪ S₂ : Finset (Multiset ℕ)) : Set _) := by
    ext l
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_union, Finset.mem_image, S₁, S₂, F₁,
      F₂, F, Finset.mem_filter, mem_orderedFactorizations]
    rw [isTypeADoublePerfect_iff r N hr hN l]
    constructor
    · rintro ⟨β, hβ, ⟨hc, rfl⟩ | ⟨hne, hnot, rfl⟩⟩
      · obtain ⟨as, has, hprod, rfl⟩ := exists_factorization_of_isPerfectPartition hβ
        cases as with
        | nil => simp at hprod; omega
        | cons a as' =>
          have ha : 2 ≤ a := has a (by simp)
          have has' : ∀ x ∈ as', 2 ≤ x := fun x hx => has x (by simp [hx])
          rw [perfectPartitionOfFactorization_count_one a as' ha has'] at hc
          exact Or.inl ⟨a :: as', ⟨⟨has, by omega⟩, by simp; omega⟩, rfl⟩
      · obtain ⟨as, has, hprod, rfl⟩ := exists_factorization_of_isPerfectPartition hβ
        cases as with
        | nil => simp at hprod; omega
        | cons a as' =>
          have ha : 2 ≤ a := has a (by simp)
          have has' : ∀ x ∈ as', 2 ≤ x := fun x hx => has x (by simp [hx])
          rw [perfectPartitionOfFactorization_count_one a as' ha has'] at hne
          exact Or.inr ⟨a :: as', ⟨⟨has, by omega⟩, by simp; omega, hnot⟩, rfl⟩
    · rintro (⟨as, ⟨⟨has, hprod⟩, hhead⟩, rfl⟩ | ⟨as, ⟨⟨has, hprod⟩, hhead, hnot⟩, rfl⟩)
      · cases as with
        | nil => simp at hhead
        | cons a as' =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          refine ⟨perfectPartitionOfFactorization ((r + 1) :: as'), ?_, Or.inl ⟨?_, rfl⟩⟩
          · have hperf := perfectPartitionOfFactorization_isPerfect ((r + 1) :: as') has
            rwa [hprod] at hperf
          · rw [perfectPartitionOfFactorization_count_one (r + 1) as' (by omega)
              (fun x hx => has x (by simp [hx]))]
            omega
      · cases as with
        | nil => simp at hprod; omega
        | cons a as' =>
          have ha : 2 ≤ a := has a (by simp)
          have has' : ∀ x ∈ as', 2 ≤ x := fun x hx => has x (by simp [hx])
          simp only [List.head?_cons, ne_eq, Option.some.injEq] at hhead
          refine ⟨perfectPartitionOfFactorization (a :: as'), ?_, Or.inr ⟨?_, hnot, rfl⟩⟩
          · have hperf := perfectPartitionOfFactorization_isPerfect (a :: as') has
            rwa [hprod] at hperf
          · rw [perfectPartitionOfFactorization_count_one a as' ha has']
            omega
  have hS₁ : S₁.card = F₁.card := by
    apply Finset.card_image_of_injOn
    intro as has bs hbs heq
    rw [Finset.mem_coe, Finset.mem_filter, mem_orderedFactorizations] at has hbs
    exact perfectPartitionOfFactorization_inj has.1.1 hbs.1.1 (add_right_cancel heq)
  have hS₂ : S₂.card = F₂.card := by
    apply Finset.card_image_of_injOn
    intro as has bs hbs heq
    rw [Finset.mem_coe, Finset.mem_filter, mem_orderedFactorizations] at has hbs
    exact perfectPartitionOfFactorization_inj has.1.1 hbs.1.1 (add_right_cancel heq)
  have hF₁_card : F₁.card =
      if r + 1 ∣ N - r then orderedFactorizationCount ((N - r) / (r + 1)) else 0 :=
    card_orderedFactorizations_head_eq (N - r) (r + 1) (by omega)
  have hFmem_card : (F.filter fun as => r + 1 ∈ perfectPartitionOfFactorization as).card =
      if r + 1 ∣ N - r then
        orderedFactorizationCount (r + 1) * orderedFactorizationCount ((N - r) / (r + 1))
      else 0 :=
    card_orderedFactorizations_mem_part (N - r) (r + 1) (by omega) (by omega)
  have hF₁_sub : F₁ ⊆ F.filter fun as => r + 1 ∈ perfectPartitionOfFactorization as := by
    intro as has
    rw [Finset.mem_filter, mem_orderedFactorizations] at has ⊢
    refine ⟨has.1, ?_⟩
    cases as with
    | nil => simp at has
    | cons a bs =>
      simp only [List.head?_cons, Option.some.injEq] at has
      obtain ⟨⟨hge, hprod⟩, rfl⟩ := has
      have hbs_ne : bs ≠ [] := by rintro rfl; simp at hprod; omega
      exact (perfectPartitionOfFactorization_mem_iff hge (by omega)).mpr
        ⟨[r + 1], bs, rfl, by simp, hbs_ne⟩
  have hFbad_card : Fbad.card + F₁.card =
      (F.filter fun as => r + 1 ∈ perfectPartitionOfFactorization as).card := by
    have hunion : Fbad ∪ F₁ = F.filter fun as => r + 1 ∈ perfectPartitionOfFactorization as := by
      ext as
      simp only [Fbad, F₁, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hF, _, hmem⟩ | ⟨hF, hhead⟩)
        · exact ⟨hF, hmem⟩
        · exact ⟨hF, (Finset.mem_filter.mp (hF₁_sub (Finset.mem_filter.mpr ⟨hF, hhead⟩))).2⟩
      · rintro ⟨hF, hmem⟩
        by_cases h : as.head? = some (r + 1)
        · exact Or.inr ⟨hF, h⟩
        · exact Or.inl ⟨hF, h, hmem⟩
    have hdisj : Disjoint Fbad F₁ := by
      rw [Finset.disjoint_left]
      intro as h₁ h₂
      exact (Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₂).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hF_part : F₁.card + F₂.card + Fbad.card = orderedFactorizationCount (N - r) := by
    have hunion : F₁ ∪ (F₂ ∪ Fbad) = F := by
      ext as
      simp only [F₁, F₂, Fbad, Finset.mem_union, Finset.mem_filter]
      tauto
    have hd1 : Disjoint F₂ Fbad := by
      rw [Finset.disjoint_left]
      intro as h₁ h₂
      exact (Finset.mem_filter.mp h₁).2.2 (Finset.mem_filter.mp h₂).2.2
    have hd2 : Disjoint F₁ (F₂ ∪ Fbad) := by
      rw [Finset.disjoint_left]
      intro as h₁ h₂
      rw [Finset.mem_union] at h₂
      rcases h₂ with h₂ | h₂
      · exact (Finset.mem_filter.mp h₂).2.1 (Finset.mem_filter.mp h₁).2
      · exact (Finset.mem_filter.mp h₂).2.1 (Finset.mem_filter.mp h₁).2
    rw [← card_orderedFactorizations (N - r)]
    change F₁.card + F₂.card + Fbad.card = F.card
    rw [← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, add_assoc]
  have hinter : (S₁ ∩ S₂).card =
      if 2 * (r + 1) ∣ N - r then orderedFactorizationCount ((N - r) / (2 * (r + 1))) else 0 := by
    rw [← card_orderedFactorizations_head_eq (N - r) (2 * (r + 1)) (by omega)]
    symm
    refine Finset.card_bij (fun as _ => perfectPartitionOfFactorization as + {r + 1}) ?_ ?_ ?_
    · intro as has
      rw [Finset.mem_filter, mem_orderedFactorizations] at has
      cases as with
      | nil => simp at has
      | cons a bs =>
        simp only [List.head?_cons, Option.some.injEq] at has
        obtain ⟨⟨hge, hprod⟩, rfl⟩ := has
        have hbs : ∀ x ∈ bs, 2 ≤ x := fun x hx => hge x (by simp [hx])
        rw [Finset.mem_inter]
        constructor
        · rw [Finset.mem_image]
          refine ⟨(r + 1) :: 2 :: bs, ?_, ?_⟩
          · rw [Finset.mem_filter, mem_orderedFactorizations]
            refine ⟨⟨?_, ?_⟩, rfl⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · rcases List.mem_cons.mp hx with rfl | hx
                · omega
                · exact hbs x hx
            · simp only [List.prod_cons] at hprod ⊢; linarith
          · simp only [perfectPartitionOfFactorization, Nat.add_sub_cancel, show 2 - 1 = 1 by rfl,
              Multiset.replicate_one, Multiset.map_add, Multiset.map_singleton, mul_one,
              Multiset.map_map]
            have hcomp : (((r + 1) * ·) ∘ (2 * ·)) = ((2 * (r + 1)) * ·) := by
              ext x; simp; ring
            have hrep : Multiset.replicate r (1 : ℕ) + Multiset.replicate (r + 1) 1 =
                Multiset.replicate (2 * (r + 1) - 1) 1 := by
              rw [← Multiset.replicate_add]
              congr 1
              omega
            rw [hcomp]
            calc Multiset.replicate r 1 +
                  ({r + 1} + (perfectPartitionOfFactorization bs).map ((2 * (r + 1)) * ·)) +
                  Multiset.replicate (r + 1) 1
                = (Multiset.replicate r 1 + Multiset.replicate (r + 1) 1) +
                  (perfectPartitionOfFactorization bs).map ((2 * (r + 1)) * ·) + {r + 1} := by abel
              _ = Multiset.replicate (2 * (r + 1) - 1) 1 +
                  (perfectPartitionOfFactorization bs).map ((2 * (r + 1)) * ·) + {r + 1} := by
                  rw [hrep]
        · rw [Finset.mem_image]
          refine ⟨(2 * (r + 1)) :: bs, Finset.mem_filter.mpr
            ⟨mem_orderedFactorizations.mpr ⟨hge, hprod⟩, by simp, ?_⟩, rfl⟩
          rw [perfectPartitionOfFactorization_mem_iff hge (by omega)]
          rintro ⟨b, c, hbc, hbprod, _⟩
          cases b with
          | nil => simp at hbprod; omega
          | cons b₀ bs' =>
            simp only [List.cons_append, List.cons.injEq] at hbc
            obtain ⟨rfl, hbs_eq⟩ := hbc
            have hbs' : 1 ≤ bs'.prod := list_prod_pos fun x hx => by
              have := hbs x (by simp [hbs_eq, hx]); omega
            simp only [List.prod_cons] at hbprod
            nlinarith
    · intro as₁ h₁ as₂ h₂ heq
      rw [Finset.mem_filter, mem_orderedFactorizations] at h₁ h₂
      exact perfectPartitionOfFactorization_inj h₁.1.1 h₂.1.1 (add_right_cancel heq)
    · intro l hl
      rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hl
      obtain ⟨⟨as₁, has₁, hl₁⟩, ⟨as₂, has₂, hl₂⟩⟩ := hl
      rw [Finset.mem_filter, mem_orderedFactorizations] at has₁ has₂
      cases as₂ with
      | nil => simp at has₂; omega
      | cons a₂ bs₂ =>
        have ha₂ : 2 ≤ a₂ := has₂.1.1 a₂ (by simp)
        have hbs₂ : ∀ x ∈ bs₂, 2 ≤ x := fun x hx => has₂.1.1 x (by simp [hx])
        cases as₁ with
        | nil => simp at has₁
        | cons a₁ bs₁ =>
          simp only [List.head?_cons, Option.some.injEq] at has₁
          obtain ⟨⟨hge₁, hprod₁⟩, rfl⟩ := has₁
          have hbs₁ : ∀ x ∈ bs₁, 2 ≤ x := fun x hx => hge₁ x (by simp [hx])
          have hc1 : l.count 1 = 2 * r + 1 := by
            rw [← hl₁, Multiset.count_add, Multiset.count_replicate_self,
              perfectPartitionOfFactorization_count_one (r + 1) bs₁ (by omega) hbs₁]
            omega
          have hc2 : l.count 1 = a₂ - 1 := by
            rw [← hl₂, Multiset.count_add,
              perfectPartitionOfFactorization_count_one a₂ bs₂ ha₂ hbs₂,
              Multiset.count_singleton, ite_eq_right (by omega : 1 ≠ r + 1), add_zero]
          have ha₂_eq : a₂ = 2 * (r + 1) := by omega
          subst ha₂_eq
          refine ⟨(2 * (r + 1)) :: bs₂, Finset.mem_filter.mpr
            ⟨mem_orderedFactorizations.mpr has₂.1, rfl⟩, hl₂⟩
  have hdvd_M : 2 * (r + 1) ∣ N - r ↔ N % (2 * (r + 1)) = r := by
    constructor
    · rintro ⟨k, hk⟩
      have hN_eq : N = 2 * (r + 1) * k + r := by omega
      rw [hN_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · intro hmod
      refine ⟨N / (2 * (r + 1)), ?_⟩
      have := Nat.div_add_mod N (2 * (r + 1))
      omega
  have hdvd_r1 : r + 1 ∣ N - r ↔
      N % (2 * (r + 1)) = r ∨ N % (2 * (r + 1)) = 2 * (r + 1) - 1 := by
    constructor
    · rintro ⟨k, hk⟩
      have hN_eq : N = (r + 1) * k + r := by omega
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        have : N = 2 * (r + 1) * m + r := by linarith
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · right
        have : N = 2 * (r + 1) * m + (2 * (r + 1) - 1) := by
          have : (r + 1) * (2 * m + 1) + r = 2 * (r + 1) * m + (2 * r + 1) := by ring
          omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · rintro (hmod | hmod)
      · exact dvd_trans ⟨2, by ring⟩ (hdvd_M.mpr hmod)
      · refine ⟨2 * (N / (2 * (r + 1))) + 1, ?_⟩
        have hdiv := Nat.div_add_mod N (2 * (r + 1))
        have hmul : (r + 1) * (2 * (N / (2 * (r + 1))) + 1) =
            2 * (r + 1) * (N / (2 * (r + 1))) + (r + 1) := by ring
        omega
  rw [hset, Set.ncard_coe_finset]
  have hcard := Finset.card_union_add_card_inter S₁ S₂
  by_cases h1 : N % (2 * (r + 1)) = r
  · rw [ite_eq_left h1]
    have hM : 2 * (r + 1) ∣ N - r := hdvd_M.mpr h1
    have hr1 : r + 1 ∣ N - r := hdvd_r1.mpr (Or.inl h1)
    rw [ite_eq_left hM] at hinter
    rw [ite_eq_left hr1] at hF₁_card hFmem_card
    have hpos : (S₁ ∪ S₂).card + (S₁ ∩ S₂).card = S₁.card + S₂.card := hcard
    zify [hS₁, hS₂] at hpos hF₁_card hFmem_card hFbad_card hF_part hinter ⊢
    linarith
  · rw [ite_eq_right h1]
    have hM : ¬ 2 * (r + 1) ∣ N - r := fun h => h1 (hdvd_M.mp h)
    rw [ite_eq_right hM] at hinter
    by_cases h2 : N % (2 * (r + 1)) = 2 * (r + 1) - 1
    · rw [ite_eq_left h2]
      have hr1 : r + 1 ∣ N - r := hdvd_r1.mpr (Or.inr h2)
      rw [ite_eq_left hr1] at hF₁_card hFmem_card
      zify [hS₁, hS₂] at hcard hF₁_card hFmem_card hFbad_card hF_part hinter ⊢
      linarith
    · rw [ite_eq_right h2]
      have hr1 : ¬ r + 1 ∣ N - r := fun h => by
        rcases hdvd_r1.mp h with h' | h'
        · exact h1 h'
        · exact h2 h'
      rw [ite_eq_right hr1] at hF₁_card hFmem_card
      zify [hS₁, hS₂] at hcard hF₁_card hFmem_card hFbad_card hF_part hinter ⊢
      linarith

/-! ### Type-B double-perfect partitions and full classification -/

private theorem perfectPartitionOfFactorization_lt_of_getLast_gt {b : List ℕ}
    (hb : ∀ a ∈ b, 2 ≤ a) (hbj : ∀ x ∈ b.getLast?, 2 < x) (h4 : 4 ≤ b.prod) :
    ∀ x ∈ perfectPartitionOfFactorization b, x < b.prod / 2 := by
  intro x hx
  by_cases hx1 : x = 1
  · subst hx1; omega
  · have hxpos := perfectPartitionOfFactorization_pos b hb x hx
    obtain ⟨u, v, rfl, huprod, hvne⟩ :=
      (perfectPartitionOfFactorization_mem_iff hb (by omega : 2 ≤ x)).mp hx
    have hvlast : v.getLast? = (u ++ v).getLast? := by
      rw [List.getLast?_append_of_ne_nil _ hvne]
    obtain ⟨z, hz⟩ : ∃ z, v.getLast? = some z :=
      Option.ne_none_iff_exists'.mp (by simp [List.getLast?_eq_none_iff, hvne])
    have hzgt : 2 < z := hbj z (hvlast ▸ hz)
    have hzmem : z ∈ v := List.mem_of_getLast? hz
    have hvdvd : z ∣ v.prod := List.dvd_prod hzmem
    have hvpos : 1 ≤ v.prod := list_prod_pos fun y hy => by
      have := hb y (List.mem_append_right _ hy); omega
    have hvge : 3 ≤ v.prod := by
      have := Nat.le_of_dvd (by omega) hvdvd
      omega
    rw [List.prod_append, huprod]
    have hx2 : 2 ≤ x := by omega
    have hlt : 2 * x + 1 < x * v.prod := by nlinarith
    omega

/-- **Halved perfect partitions are double-perfect but not of Type A.** For integers
$a_1, \dots, a_k \ge 2$ write $P(a_1, \dots, a_k)$ for the perfect partition
$(1^{a_1-1}, a_1^{a_2-1}, (a_1a_2)^{a_3-1}, \dots, (a_1 \cdots a_{k-1})^{a_k-1})$. Let $N$ and
$r \ge 1$ be natural numbers, let $a_1, \dots, a_k \ge 2$ and $1 < j < k$ with
$a_1 \cdots a_j = 2(r+1)$, $a_1 \cdots a_k = 2(N - r)$, $a_j > 2$ and $a_{j+1} > 2$. Let
$\lambda$ consist of the parts of $P(a_1, \dots, a_j)$ together with $r + 1$ times each part of
$P(a_{j+1}, \dots, a_k)$, that is,
$\lambda = (1^{a_1-1}, a_1^{a_2-1}, \dots, (a_1 \cdots a_{j-1})^{a_j-1},
(a_1 \cdots a_j/2)^{a_{j+1}-1}, \dots, (a_1 \cdots a_{k-1}/2)^{a_k-1})$. Then $\lambda$ is a
double-perfect partition of $N$ of order $r$ and is not a Type-A double-perfect partition of $N$
of order $r$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Theorem 5 with conditions (23)-(25) and display (26)
(`integers-2025-A109-thm-5`). -/
public theorem halvedPerfect_isDoublePerfect_not_typeA (r N : ℕ) (hr : 1 ≤ r)
    (b c : List ℕ) (hb : ∀ a ∈ b, 2 ≤ a) (hc : ∀ a ∈ c, 2 ≤ a) (hblen : 2 ≤ b.length)
    (hc0 : c ≠ []) (hbprod : b.prod = 2 * (r + 1)) (hprod : (b ++ c).prod = 2 * (N - r))
    (hbj : ∀ x ∈ b.getLast?, 2 < x) (hcj : ∀ x ∈ c.head?, 2 < x) :
    IsDoublePerfectOfOrder r N
        (perfectPartitionOfFactorization b +
          (perfectPartitionOfFactorization c).map ((r + 1) * ·)) ∧
      ¬ IsTypeADoublePerfect r N
        (perfectPartitionOfFactorization b +
          (perfectPartitionOfFactorization c).map ((r + 1) * ·)) := by
  have hcprod : (r + 1) * c.prod = N - r := by
    rw [List.prod_append, hbprod] at hprod
    have : 2 * ((r + 1) * c.prod) = 2 * (N - r) := by linarith
    omega
  have hcge : 3 ≤ c.prod := by
    cases c with
    | nil => exact absurd rfl hc0
    | cons c₀ cs =>
      have hc₀ : 2 < c₀ := hcj c₀ (by simp)
      have hcs : 1 ≤ cs.prod := list_prod_pos fun x hx => by have := hc x (by simp [hx]); omega
      simp only [List.prod_cons]
      nlinarith
  have hN_ge : 2 * (r + 1) ≤ N := by
    have : 3 * (r + 1) ≤ N - r := by nlinarith
    omega
  have hPb_perf : IsPerfectPartition (2 * r + 1) (perfectPartitionOfFactorization b) := by
    have h := perfectPartitionOfFactorization_isPerfect b hb
    rwa [hbprod, show 2 * (r + 1) - 1 = 2 * r + 1 by omega] at h
  have hPc_perf : IsPerfectPartition (c.prod - 1) (perfectPartitionOfFactorization c) :=
    perfectPartitionOfFactorization_isPerfect c hc
  have hPb_lt : ∀ x ∈ perfectPartitionOfFactorization b, x < r + 1 := by
    intro x hx
    have := perfectPartitionOfFactorization_lt_of_getLast_gt hb hbj (by omega) x hx
    omega
  have hPc_ge : ∀ y ∈ (perfectPartitionOfFactorization c).map ((r + 1) * ·), r + 1 ≤ y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
    have hzpos := perfectPartitionOfFactorization_pos c hc z hz
    nlinarith
  have hdisj : ∀ x ∈ perfectPartitionOfFactorization b,
      ∀ y ∈ (perfectPartitionOfFactorization c).map ((r + 1) * ·), x ≠ y := by
    intro x hx y hy
    have := hPb_lt x hx
    have := hPc_ge y hy
    omega
  set l := perfectPartitionOfFactorization b +
    (perfectPartitionOfFactorization c).map ((r + 1) * ·) with hl_def
  have hdp : IsDoublePerfectOfOrder r N l := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · exact hPb_perf.1 a ha
      · have := hPc_ge a ha; omega
    · rw [hl_def, Multiset.sum_add, hPb_perf.2.1, Multiset.sum_map_mul_left, Multiset.map_id',
        hPc_perf.2.1]
      have : (r + 1) * (c.prod - 1) + (r + 1) = (r + 1) * c.prod := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    · intro m hm
      obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
      set q := m / (r + 1) with hq_def
      set rem := m % (r + 1) with hrem_def
      have hrem_lt : rem < r + 1 := Nat.mod_lt m (by omega)
      have hdiv_eq : (r + 1) * q + rem = m := Nat.div_add_mod m (r + 1)
      have hPb_ex := (isPerfectPartition_iff_existsUnique.mp hPb_perf).2
      have hPc_ex := (isPerfectPartition_iff_existsUnique.mp hPc_perf).2
      -- Any subpartition of l with sum m corresponds uniquely to a pair (u, v) with
      -- u ≤ 2r + 1, v ≤ c.prod - 1, u + (r + 1) * v = m.
      let solSet : Finset ℕ := (Finset.range (c.prod)).filter fun v =>
        (r + 1) * v ≤ m ∧ m ≤ (r + 1) * v + (2 * r + 1)
      have hcard_eq : (subparts l m).card = solSet.card := by
        refine Finset.card_bij
          (fun s _ => (s.filter (· ∉ perfectPartitionOfFactorization b)).sum / (r + 1)) ?_ ?_ ?_
        · intro s hs
          obtain ⟨hs_le, hs_sum⟩ := mem_subparts.mp hs
          obtain ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂, hs_eq⟩, _⟩ := le_add_split_of_disjoint hdisj hs_le
          dsimp only at hs₁ hs₂ hs_eq
          have hs₂_eq : s.filter (· ∉ perfectPartitionOfFactorization b) = s₂ :=
            hs_eq ▸ filter_notMem_of_disjoint hdisj hs₁ hs₂
          rw [hs₂_eq]
          have hs₂_dvd : ∀ x ∈ s₂, r + 1 ∣ x := by
            intro x hx
            obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hs₂ hx)
            exact dvd_mul_right (r + 1) y
          obtain ⟨t, rfl⟩ := exists_map_mul_of_dvd hs₂_dvd
          have ht_le : t ≤ perfectPartitionOfFactorization c :=
            (multiset_map_mul_le_iff (by omega : 0 < r + 1)).mp hs₂
          rw [Multiset.sum_map_mul_left, Multiset.map_id',
            Nat.mul_div_cancel_left _ (by omega : 0 < r + 1)]
          have ht_sum : t.sum ≤ c.prod - 1 := hPc_perf.2.1 ▸ sum_le_of_le ht_le
          have hs₁_sum : s₁.sum ≤ 2 * r + 1 := hPb_perf.2.1 ▸ sum_le_of_le hs₁
          have htot : s₁.sum + (r + 1) * t.sum = m := by
            rw [← hs_sum, ← hs_eq, Multiset.sum_add, Multiset.sum_map_mul_left, Multiset.map_id']
          rw [Finset.mem_filter, Finset.mem_range]
          omega
        · intro s₁ hs₁ s₂ hs₂ heq
          obtain ⟨hs₁_le, hs₁_sum⟩ := mem_subparts.mp hs₁
          obtain ⟨hs₂_le, hs₂_sum⟩ := mem_subparts.mp hs₂
          obtain ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁, h1_eq⟩, _⟩ := le_add_split_of_disjoint hdisj hs₁_le
          obtain ⟨⟨a₂, b₂⟩, ⟨ha₂, hb₂, h2_eq⟩, _⟩ := le_add_split_of_disjoint hdisj hs₂_le
          dsimp only at ha₁ hb₁ h1_eq ha₂ hb₂ h2_eq
          have hb₁_f : s₁.filter (· ∉ perfectPartitionOfFactorization b) = b₁ :=
            h1_eq ▸ filter_notMem_of_disjoint hdisj ha₁ hb₁
          have hb₂_f : s₂.filter (· ∉ perfectPartitionOfFactorization b) = b₂ :=
            h2_eq ▸ filter_notMem_of_disjoint hdisj ha₂ hb₂
          rw [hb₁_f, hb₂_f] at heq
          obtain ⟨t₁, rfl⟩ := exists_map_mul_of_dvd (a := r + 1) fun x hx => by
            obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hb₁ hx)
            exact dvd_mul_right _ _
          obtain ⟨t₂, rfl⟩ := exists_map_mul_of_dvd (a := r + 1) fun x hx => by
            obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hb₂ hx)
            exact dvd_mul_right _ _
          rw [Multiset.sum_map_mul_left, Multiset.map_id', Multiset.sum_map_mul_left,
            Multiset.map_id', Nat.mul_div_cancel_left _ (by omega : 0 < r + 1),
            Nat.mul_div_cancel_left _ (by omega : 0 < r + 1)] at heq
          have ht₁_le := (multiset_map_mul_le_iff (by omega : 0 < r + 1)).mp hb₁
          have ht₂_le := (multiset_map_mul_le_iff (by omega : 0 < r + 1)).mp hb₂
          have ht₁_sum : t₁.sum ≤ c.prod - 1 := hPc_perf.2.1 ▸ sum_le_of_le ht₁_le
          obtain ⟨_, _, htu⟩ := hPc_ex t₁.sum ht₁_sum
          have ht_eq : t₁ = t₂ := (htu t₁ ⟨ht₁_le, rfl⟩).trans (htu t₂ ⟨ht₂_le, heq.symm⟩).symm
          subst ht_eq
          have ha_sum : a₁.sum = a₂.sum := by
            have h1 := congrArg Multiset.sum h1_eq
            have h2 := congrArg Multiset.sum h2_eq
            rw [Multiset.sum_add, hs₁_sum] at h1
            rw [Multiset.sum_add, hs₂_sum] at h2
            omega
          have ha₁_sum : a₁.sum ≤ 2 * r + 1 := hPb_perf.2.1 ▸ sum_le_of_le ha₁
          obtain ⟨_, _, hau⟩ := hPb_ex a₁.sum ha₁_sum
          have ha_eq : a₁ = a₂ := (hau a₁ ⟨ha₁, rfl⟩).trans (hau a₂ ⟨ha₂, ha_sum.symm⟩).symm
          rw [← h1_eq, ← h2_eq, ha_eq]
        · intro v hv
          rw [Finset.mem_filter, Finset.mem_range] at hv
          obtain ⟨hv_lt, hv_lo, hv_hi⟩ := hv
          obtain ⟨s₁, ⟨hs₁_le, hs₁_sum⟩, _⟩ := hPb_ex (m - (r + 1) * v) (by omega)
          obtain ⟨t, ⟨ht_le, ht_sum⟩, _⟩ := hPc_ex v (by omega)
          refine ⟨s₁ + t.map ((r + 1) * ·), ?_, ?_⟩
          · refine mem_subparts.mpr ⟨add_le_add hs₁_le (Multiset.map_le_map ht_le), ?_⟩
            rw [Multiset.sum_add, hs₁_sum, Multiset.sum_map_mul_left, Multiset.map_id', ht_sum]
            omega
          · rw [filter_notMem_of_disjoint hdisj hs₁_le (Multiset.map_le_map ht_le),
              Multiset.sum_map_mul_left, Multiset.map_id', ht_sum,
              Nat.mul_div_cancel_left _ (by omega : 0 < r + 1)]
      change (subparts l m).card = _
      rw [hcard_eq]
      -- Compute solSet.card: v ∈ solSet iff v = q (when q < c.prod) or v = q - 1 (when q ≥ 1).
      by_cases hmid : r + 1 ≤ m ∧ m + r + 1 ≤ N
      · rw [ite_eq_left hmid]
        have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < r + 1)).mpr (by omega)
        have hq_lt : q < c.prod := (Nat.div_lt_iff_lt_mul (by omega : 0 < r + 1)).mpr (by
          rw [mul_comm]; omega)
        have hsol : solSet = {q - 1, q} := by
          ext v
          simp only [solSet, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨_, hlo, hhi⟩
            have hle : v ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < r + 1)).mpr
              (by rw [mul_comm]; exact hlo)
            have hge : q - 1 ≤ v := by
              by_contra hlt
              have hle2 : v + 2 ≤ q := by omega
              have : (r + 1) * (v + 2) ≤ (r + 1) * q := Nat.mul_le_mul_left _ hle2
              linarith
            omega
          · rintro (rfl | rfl)
            · refine ⟨by omega, ?_, ?_⟩
              · have : (r + 1) * (q - 1) + (r + 1) = (r + 1) * q := by
                  rw [← Nat.mul_add_one, Nat.sub_add_cancel hq_pos]
                omega
              · have : (r + 1) * (q - 1) + (r + 1) = (r + 1) * q := by
                  rw [← Nat.mul_add_one, Nat.sub_add_cancel hq_pos]
                omega
            · exact ⟨hq_lt, by omega, by omega⟩
        rw [hsol, Finset.card_pair (by omega)]
      · rw [ite_eq_right hmid]
        by_cases hlo : m < r + 1
        · have hq0 : q = 0 := Nat.div_eq_of_lt hlo
          have hsol : solSet = {0} := by
            ext v
            simp only [solSet, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hv_lo, _⟩
              by_contra hv0
              have hv1 : 1 ≤ v := by omega
              have : r + 1 ≤ (r + 1) * v := by nlinarith
              omega
            · rintro rfl; exact ⟨by omega, by omega, by omega⟩
          rw [hsol, Finset.card_singleton]
        · have hhi : N - r ≤ m := by omega
          have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < r + 1)).mpr (by omega)
          have hq_eq : q = c.prod := by
            have h1 : c.prod ≤ q :=
              (Nat.le_div_iff_mul_le (by omega : 0 < r + 1)).mpr (by rw [mul_comm]; omega)
            have h2 : q < c.prod + 1 :=
              (Nat.div_lt_iff_lt_mul (by omega : 0 < r + 1)).mpr (by
                have : (c.prod + 1) * (r + 1) = (r + 1) * c.prod + (r + 1) := by ring
                omega)
            omega
          have hsol : solSet = {c.prod - 1} := by
            ext v
            simp only [solSet, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨hv_lt, _, hv_hi⟩
              have hge : c.prod - 1 ≤ v := by
                by_contra hlt
                have hle2 : v + 2 ≤ c.prod := by omega
                have : (r + 1) * (v + 2) ≤ (r + 1) * c.prod := Nat.mul_le_mul_left _ hle2
                linarith
              omega
            · rintro rfl
              have hmul : (r + 1) * (c.prod - 1) + (r + 1) = (r + 1) * c.prod := by
                rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
              exact ⟨by omega, by omega, by omega⟩
          rw [hsol, Finset.card_singleton]
  refine ⟨hdp, fun htypeA => ?_⟩
  obtain ⟨β, hβ, ⟨hc1, heq⟩ | ⟨_, hnot, heq⟩⟩ := (isTypeADoublePerfect_iff r N hr hN_ge l).mp htypeA
  · have hl_cnt1 : l.count 1 = 2 * r + 1 := by
      rw [heq, Multiset.count_add, Multiset.count_replicate_self, hc1]; omega
    cases b with
    | nil => simp at hblen
    | cons b₁ bs =>
      have hb₁ : 2 ≤ b₁ := hb b₁ (by simp)
      have hbs : ∀ x ∈ bs, 2 ≤ x := fun x hx => hb x (by simp [hx])
      have hbs_ne : bs ≠ [] := by rintro rfl; simp at hblen
      have hbs_ge : 2 ≤ bs.prod := by
        cases bs with
        | nil => exact absurd rfl hbs_ne
        | cons b₂ bs' =>
          have hb₂ := hbs b₂ (by simp)
          have hbs' : 1 ≤ bs'.prod := list_prod_pos fun x hx => by
            have := hbs x (by simp [hx]); omega
          simp only [List.prod_cons]
          nlinarith
      have hb₁_le : b₁ ≤ r + 1 := by
        rw [List.prod_cons] at hbprod
        nlinarith
      have hcnt1_le : l.count 1 = b₁ - 1 := by
        rw [hl_def, Multiset.count_add, perfectPartitionOfFactorization_count_one b₁ bs hb₁ hbs]
        have h0 : ((perfectPartitionOfFactorization c).map ((r + 1) * ·)).count 1 = 0 := by
          rw [Multiset.count_eq_zero]
          intro hmem
          have := hPc_ge 1 hmem
          omega
        rw [h0, add_zero]
      omega
  · have hl_cntr : l.count (r + 1) = 1 := by
      rw [heq, Multiset.count_add, Multiset.count_eq_zero_of_notMem hnot,
        Multiset.count_singleton_self, zero_add]
    cases c with
    | nil => exact absurd rfl hc0
    | cons c₁ cs =>
      have hc₁ : 2 < c₁ := hcj c₁ (by simp)
      have hcs : ∀ x ∈ cs, 2 ≤ x := fun x hx => hc x (by simp [hx])
      have hl_cntr' : l.count (r + 1) = c₁ - 1 := by
        rw [hl_def, Multiset.count_add]
        have h0 : (perfectPartitionOfFactorization b).count (r + 1) = 0 := by
          rw [Multiset.count_eq_zero]
          intro hmem
          have := hPb_lt (r + 1) hmem
          omega
        rw [h0, zero_add]
        have hinj : Function.Injective ((r + 1) * ·) :=
          fun x y hxy => Nat.eq_of_mul_eq_mul_left (by omega : 0 < r + 1) hxy
        have hcnt := Multiset.count_map_eq_count' ((r + 1) * ·)
          (perfectPartitionOfFactorization (c₁ :: cs)) hinj 1
        rw [mul_one] at hcnt
        rw [hcnt, perfectPartitionOfFactorization_count_one c₁ cs (by omega) hcs]
      omega

private theorem le_of_count_le {s β : Multiset ℕ} {d q : ℕ}
    (hs : s ≤ β + Multiset.replicate q d) (hc : s.count d ≤ β.count d) : s ≤ β := by
  refine Multiset.le_iff_count.mpr fun a => ?_
  by_cases ha : d = a
  · simpa only [← ha] using hc
  · simpa only [Multiset.count_add, Multiset.count_replicate, ite_eq_right ha, Nat.add_zero] using
      Multiset.le_iff_count.mp hs a

private theorem count_add_singleton_notMem {β : Multiset ℕ} {d : ℕ} (hd : d ∉ β) (m : ℕ) :
    subpartitionCount (β + {d}) m =
      subpartitionCount β m + if d ≤ m then subpartitionCount β (m - d) else 0 := by
  let shift : Multiset ℕ ↪ Multiset ℕ :=
    ⟨fun s => s + {d}, fun _ _ h => add_right_cancel h⟩
  let shifted := β.powerset.toFinset.filter fun s => s.sum + d = m
  have hshift {s : Multiset ℕ} : s ∈ shifted ↔ s ≤ β ∧ s.sum + d = m := by simp [shifted]
  have hunion : subparts (β + {d}) m = subparts β m ∪ shifted.map shift := by
    ext s
    simp only [mem_subparts, Finset.mem_union, Finset.mem_map, hshift]
    constructor
    · rintro ⟨hs, hsum⟩
      by_cases h : d ∈ s
      · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem h
        rw [← Multiset.singleton_add, add_comm] at hs hsum ⊢
        exact Or.inr ⟨u, ⟨le_of_add_le_add_right hs, by simpa using hsum⟩, rfl⟩
      · rw [← Multiset.replicate_one] at hs
        have hc0 : s.count d = 0 := Multiset.count_eq_zero_of_notMem h
        exact Or.inl ⟨le_of_count_le hs (hc0 ▸ Nat.zero_le _), hsum⟩
    · rintro (⟨hs, hsum⟩ | ⟨u, ⟨hu, hsum⟩, rfl⟩)
      · exact ⟨hs.trans (Multiset.le_add_right _ _), hsum⟩
      · change u + {d} ≤ β + {d} ∧ (u + {d}).sum = m
        exact ⟨add_le_add_left hu {d}, by simpa [Multiset.sum_add] using hsum⟩
  have hdisj : Disjoint (subparts β m) (shifted.map shift) := by
    refine Finset.disjoint_left.mpr fun s hs ht => ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ht
    have hmem : d ∈ shift u := by change d ∈ u + {d}; simp
    exact hd (Multiset.mem_of_le (mem_subparts.mp hs).1 hmem)
  change (subparts (β + {d}) m).card = _
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  congr 1
  by_cases hm : d ≤ m
  · rw [ite_eq_left hm]
    change shifted.card = (subparts β (m - d)).card
    congr 1
    ext s
    rw [hshift, mem_subparts]
    exact and_congr_right fun _ => by omega
  · rw [ite_eq_right hm, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    have := (hshift.mp hs).2
    omega

private theorem subpartitionCount_disjoint_perfect {l₁ l₂ : Multiset ℕ} {S : ℕ}
    (hdisj : ∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y) (hperf : IsPerfectPartition S l₁) (m : ℕ) :
    subpartitionCount (l₁ + l₂) m =
      (l₂.powerset.toFinset.filter fun u => u.sum ≤ m ∧ m ≤ u.sum + S).card := by
  have hEx := (isPerfectPartition_iff_existsUnique.mp hperf).2
  change (subparts (l₁ + l₂) m).card = _
  refine Finset.card_bij (fun s _ => s.filter (· ∉ l₁)) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs_le, hs_sum⟩ := mem_subparts.mp hs
    obtain ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂, hs_eq⟩, _⟩ := le_add_split_of_disjoint hdisj hs_le
    dsimp only at hs₁ hs₂ hs_eq
    have hf : s.filter (· ∉ l₁) = s₂ := hs_eq ▸ filter_notMem_of_disjoint hdisj hs₁ hs₂
    rw [hf, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset]
    have hs₁_sum : s₁.sum ≤ S := hperf.2.1 ▸ sum_le_of_le hs₁
    have htot : s₁.sum + s₂.sum = m := by rw [← hs_sum, ← hs_eq, Multiset.sum_add]
    exact ⟨hs₂, by omega, by omega⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    obtain ⟨hs₁_le, hs₁_sum⟩ := mem_subparts.mp hs₁
    obtain ⟨hs₂_le, hs₂_sum⟩ := mem_subparts.mp hs₂
    obtain ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁, h1_eq⟩, _⟩ := le_add_split_of_disjoint hdisj hs₁_le
    obtain ⟨⟨a₂, b₂⟩, ⟨ha₂, hb₂, h2_eq⟩, _⟩ := le_add_split_of_disjoint hdisj hs₂_le
    dsimp only at ha₁ hb₁ h1_eq ha₂ hb₂ h2_eq
    have hf₁ : s₁.filter (· ∉ l₁) = b₁ := h1_eq ▸ filter_notMem_of_disjoint hdisj ha₁ hb₁
    have hf₂ : s₂.filter (· ∉ l₁) = b₂ := h2_eq ▸ filter_notMem_of_disjoint hdisj ha₂ hb₂
    rw [hf₁, hf₂] at heq
    subst heq
    have ha_sum : a₁.sum = a₂.sum := by
      have h1 := congrArg Multiset.sum h1_eq
      have h2 := congrArg Multiset.sum h2_eq
      rw [Multiset.sum_add, hs₁_sum] at h1
      rw [Multiset.sum_add, hs₂_sum] at h2
      omega
    obtain ⟨_, _, hau⟩ := hEx a₁.sum (hperf.2.1 ▸ sum_le_of_le ha₁)
    have ha_eq : a₁ = a₂ := (hau a₁ ⟨ha₁, rfl⟩).trans (hau a₂ ⟨ha₂, ha_sum.symm⟩).symm
    rw [← h1_eq, ← h2_eq, ha_eq]
  · intro u hu
    rw [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset] at hu
    obtain ⟨hu_le, hlo, hhi⟩ := hu
    obtain ⟨s₁, ⟨hs₁_le, hs₁_sum⟩, _⟩ := hEx (m - u.sum) (by omega)
    refine ⟨s₁ + u, mem_subparts.mpr
      ⟨add_le_add hs₁_le hu_le, by rw [Multiset.sum_add, hs₁_sum]; omega⟩, ?_⟩
    exact filter_notMem_of_disjoint hdisj hs₁_le hu_le

private theorem doublePerfect_typeA_or_typeB {r N : ℕ} (hr : 1 ≤ r) (hN : 2 * (r + 1) ≤ N)
    {l : Multiset ℕ} (hl : IsDoublePerfectOfOrder r N l) :
    IsTypeADoublePerfect r N l ∨
      ∃ b c : List ℕ, (∀ a ∈ b, 2 ≤ a) ∧ (∀ a ∈ c, 2 ≤ a) ∧ 2 ≤ b.length ∧ c ≠ [] ∧
        b.prod = 2 * (r + 1) ∧ (b ++ c).prod = 2 * (N - r) ∧
        (∀ x ∈ b.getLast?, 2 < x) ∧ (∀ x ∈ c.head?, 2 < x) ∧
        l = perfectPartitionOfFactorization b +
          (perfectPartitionOfFactorization c).map ((r + 1) * ·) := by
  set l_s := l.filter (· < r + 1) with hl_s_def
  set l_b := l.filter (r + 1 ≤ ·) with hl_b_def
  have hl_split : l = l_s + l_b := by
    have h := (Multiset.filter_add_not (· < r + 1) l).symm
    convert h using 2
    rw [hl_b_def]
    exact Multiset.filter_congr fun x _ => (not_lt (a := x) (b := r + 1)).symm
  have hdisj : ∀ x ∈ l_s, ∀ y ∈ l_b, x ≠ y := by
    intro x hx y hy
    have := (Multiset.mem_filter.mp hx).2
    have := (Multiset.mem_filter.mp hy).2
    omega
  have hl_s_perf : IsPerfectPartition l_s.sum l_s := by
    apply isPerfectPartition_of_small_unique (r := r)
    · exact fun a ha => hl.1 a (Multiset.mem_filter.mp ha).1
    · exact fun a ha => by have := (Multiset.mem_filter.mp ha).2; omega
    · intro k hk
      have hsub : subparts l_s k = subparts l k := by
        ext s
        simp only [mem_subparts]
        constructor
        · rintro ⟨hs, hsum⟩
          exact ⟨hs.trans (hl_split ▸ Multiset.le_add_right _ _), hsum⟩
        · rintro ⟨hs, hsum⟩
          refine ⟨?_, hsum⟩
          rw [Multiset.le_iff_count]
          intro x
          by_cases hxs : x ∈ s
          · have hlt : x < r + 1 := by
              have := Multiset.le_sum_of_mem hxs; omega
            rw [hl_s_def, Multiset.count_filter_of_pos (p := (· < r + 1)) hlt]
            exact Multiset.le_iff_count.mp hs x
          · rw [Multiset.count_eq_zero_of_notMem hxs]
            exact Nat.zero_le _
      change (subparts l_s k).card = 1
      rw [hsub]
      change subpartitionCount l k = 1
      rw [count_at hl, ite_eq_left (by omega), ite_eq_right (by omega)]
  have hr1_mem : r + 1 ∈ l := by
    have hc : (subparts l (r + 1)).card = 2 := by
      change subpartitionCount l (r + 1) = 2
      rw [count_at hl, ite_eq_left (by omega), ite_eq_left (by omega)]
    have hcs : (subparts l_s (r + 1)).card ≤ 1 := by
      change subpartitionCount l_s (r + 1) ≤ 1
      rw [perfect_count hl_s_perf]
      split_ifs <;> omega
    have hsub : subparts l_s (r + 1) ⊆ subparts l (r + 1) := by
      intro s hs
      obtain ⟨hs, hsum⟩ := mem_subparts.mp hs
      exact mem_subparts.mpr ⟨hs.trans (hl_split ▸ Multiset.le_add_right _ _), hsum⟩
    have hss : subparts l_s (r + 1) ⊂ subparts l (r + 1) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by rw [heq] at hcs; omega⟩
    obtain ⟨s, hs, hs_not⟩ := Finset.exists_of_ssubset hss
    obtain ⟨hs_le, hs_sum⟩ := mem_subparts.mp hs
    obtain ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂, hs_eq⟩, _⟩ := le_add_split_of_disjoint hdisj (hl_split ▸ hs_le)
    have hs₂_ne : s₂ ≠ 0 := by
      rintro rfl
      rw [add_zero] at hs_eq
      exact hs_not (mem_subparts.mpr ⟨hs_eq ▸ hs₁, hs_sum⟩)
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hs₂_ne
    have hxb := Multiset.mem_of_le hs₂ hx
    have hxge := (Multiset.mem_filter.mp hxb).2
    have hxle : x ≤ r + 1 := by
      have := Multiset.le_sum_of_mem (hs_eq ▸ Multiset.mem_add.mpr (Or.inr hx))
      omega
    have hx_eq : x = r + 1 := by omega
    exact hx_eq ▸ (Multiset.mem_filter.mp hxb).1
  by_cases hcnt1 : l.count (r + 1) = 1
  · left
    let β := l.erase (r + 1)
    have hnot : r + 1 ∉ β := by
      rw [← Multiset.count_eq_zero, Multiset.count_erase_self, hcnt1]
    have hle_eq : β + {r + 1} = l := by
      rw [add_comm, Multiset.singleton_add]
      exact Multiset.cons_erase hr1_mem
    have hβ_perf : IsPerfectPartition (N - r - 1) β := by
      have hsum : β.sum = N - r - 1 := by
        have := hl.2.1
        rw [← hle_eq, Multiset.sum_add, Multiset.sum_singleton] at this
        omega
      refine ⟨fun a ha => hl.1 a (hle_eq ▸ Multiset.mem_add.mpr (Or.inl ha)), hsum, ?_⟩
      have hcnt : ∀ k ≤ N - r - 1, subpartitionCount β k = 1 := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro hk
          have hc := count_at hl k
          rw [← hle_eq, count_add_singleton_notMem hnot] at hc
          by_cases hkr : r + 1 ≤ k
          · have prev := ih (k - (r + 1)) (by omega) (by omega)
            split_ifs at hc <;> omega
          · split_ifs at hc <;> omega
      exact fun m hm => hcnt m (Finset.mem_Icc.mp hm).2
    exact ⟨hl, β, hβ_perf, Or.inr hle_eq.symm⟩
  · -- l.count (r + 1) ≥ 2
    have hcnt2 : 2 ≤ l.count (r + 1) := by
      have := Multiset.count_pos.mpr hr1_mem
      omega
    have hlb_cnt2 : 2 ≤ l_b.count (r + 1) := by
      rw [hl_b_def, Multiset.count_filter_of_pos (le_refl _)]
      exact hcnt2
    have hlb_sum_ge : 2 * (r + 1) ≤ l_b.sum := by
      have hsub : Multiset.replicate 2 (r + 1) ≤ l_b :=
        Multiset.le_count_iff_replicate_le.mp hlb_cnt2
      have := sum_le_of_le hsub
      simp only [Multiset.sum_replicate, Nat.nsmul_eq_mul] at this
      exact this
    have hl_sum_split : l_s.sum + l_b.sum = N := by
      rw [← hl.2.1, hl_split, Multiset.sum_add]
    have hls_ge : r + 1 ≤ l_s.sum := by
      have hcnt : subpartitionCount l (r + 1) = 2 := by
        rw [count_at hl, ite_eq_left (by omega), ite_eq_left (by omega)]
      rw [hl_split, subpartitionCount_disjoint_perfect hdisj hl_s_perf (r + 1)] at hcnt
      by_contra hlt
      -- If l_s.sum < r + 1, then u = 0 does not cover r + 1, and only u = {r + 1} can cover r + 1.
      have hle1 : (l_b.powerset.toFinset.filter fun u =>
          u.sum ≤ r + 1 ∧ r + 1 ≤ u.sum + l_s.sum).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
        rw [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset] at hu₁ hu₂
        have h1 : u₁ = {r + 1} := by
          have hne : u₁ ≠ 0 := by rintro rfl; simp at hu₁; omega
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
          have hxge := (Multiset.mem_filter.mp (Multiset.mem_of_le hu₁.1 hx)).2
          obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
          have ht0 : t = 0 := by
            by_contra htne
            obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero htne
            have hyge := (Multiset.mem_filter.mp
              (Multiset.mem_of_le hu₁.1 (Multiset.mem_cons_of_mem hy))).2
            have hsum := hu₁.2.1
            rw [Multiset.sum_cons] at hsum
            have := Multiset.le_sum_of_mem hy
            omega
          subst ht0
          have hx_eq : x = r + 1 := by
            have hsum := hu₁.2.1
            simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hsum
            omega
          rw [hx_eq]; rfl
        have h2 : u₂ = {r + 1} := by
          have hne : u₂ ≠ 0 := by rintro rfl; simp at hu₂; omega
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
          have hxge := (Multiset.mem_filter.mp (Multiset.mem_of_le hu₂.1 hx)).2
          obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
          have ht0 : t = 0 := by
            by_contra htne
            obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero htne
            have hyge := (Multiset.mem_filter.mp
              (Multiset.mem_of_le hu₂.1 (Multiset.mem_cons_of_mem hy))).2
            have hsum := hu₂.2.1
            rw [Multiset.sum_cons] at hsum
            have := Multiset.le_sum_of_mem hy
            omega
          subst ht0
          have hx_eq : x = r + 1 := by
            have hsum := hu₂.2.1
            simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hsum
            omega
          rw [hx_eq]; rfl
        rw [h1, h2]
      omega
    -- Now prove l_s.sum = 2 * r + 1!
    have hls_eq : l_s.sum = 2 * r + 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- Case l_s.sum < 2 * r + 1: look at m = l_s.sum + 1.
        set S := l_s.sum with hS_def
        have hcntS : subpartitionCount l (S + 1) = 2 := by
          rw [count_at hl, ite_eq_left (by omega), ite_eq_left (by omega)]
        rw [hl_split, subpartitionCount_disjoint_perfect hdisj hl_s_perf (S + 1)] at hcntS
        set A := l_b.powerset.toFinset.filter fun u => u.sum ≤ S + 1 ∧ S + 1 ≤ u.sum + S
        have hr1_in : ({r + 1} : Multiset ℕ) ∈ A := by
          rw [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset]
          exact ⟨Multiset.singleton_le.mpr (Multiset.count_pos.mp (by omega)), by simp; omega⟩
        obtain ⟨u, hu_in, hu_ne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) {r + 1}
        rw [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset] at hu_in
        have hu_ne0 : u ≠ 0 := by rintro rfl; simp at hu_in
        obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hu_ne0
        obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hy
        have ht0 : t = 0 := by
          by_contra htne
          obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero htne
          have hyge := (Multiset.mem_filter.mp
            (Multiset.mem_of_le hu_in.1 (Multiset.mem_cons_self y t))).2
          have hzge := (Multiset.mem_filter.mp
            (Multiset.mem_of_le hu_in.1 (Multiset.mem_cons_of_mem hz))).2
          have hsum := hu_in.2.1
          rw [Multiset.sum_cons] at hsum
          have := Multiset.le_sum_of_mem hz
          omega
        subst ht0
        have hy_mem : y ∈ l_b := Multiset.mem_of_le hu_in.1 (Multiset.mem_cons_self y 0)
        have hy_ge : r + 1 ≤ y := (Multiset.mem_filter.mp hy_mem).2
        have hy_le : y ≤ S + 1 := by simpa using hu_in.2.1
        have hy_ne : y ≠ r + 1 := fun h => hu_ne (by rw [h]; rfl)
        have hy_eq : y = S + 1 := by
          by_contra hy_lt
          have hyS : y ≤ S := by omega
          have hcnty : subpartitionCount l y = 2 := by
            rw [count_at hl, ite_eq_left (by omega), ite_eq_left (by omega)]
          rw [hl_split, subpartitionCount_disjoint_perfect hdisj hl_s_perf y] at hcnty
          set B := l_b.powerset.toFinset.filter fun u => u.sum ≤ y ∧ y ≤ u.sum + S
          have hsub3 : ({0, {r + 1}, {y}} : Finset (Multiset ℕ)) ⊆ B := by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rw [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset]
            rcases hv with rfl | rfl | rfl
            · exact ⟨Multiset.zero_le _, by simp; omega⟩
            · exact ⟨Multiset.singleton_le.mpr (Multiset.count_pos.mp (by omega)), by simp; omega⟩
            · exact ⟨Multiset.singleton_le.mpr hy_mem, by simp⟩
          have hcard3 : ({0, {r + 1}, {y}} : Finset (Multiset ℕ)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair]
            · intro h; exact hy_ne (Multiset.singleton_inj.mp h.symm)
            · simp
          have := Finset.card_le_card hsub3
          omega
        subst hy_eq
        -- Now {r+1, r+1, S+1} ≤ l_b, so 2*(r+1) ≤ N - r - 1, giving 3 representations of 2*(r+1).
        have hlb3 : Multiset.replicate 2 (r + 1) + {S + 1} ≤ l_b := by
          rw [Multiset.le_iff_count]
          intro a
          by_cases ha : a = r + 1
          · subst ha
            rw [Multiset.count_add, Multiset.count_replicate_self,
              Multiset.count_singleton, ite_eq_right (by omega : r + 1 ≠ S + 1), add_zero]
            exact hlb_cnt2
          · by_cases ha2 : a = S + 1
            · subst ha2
              rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right (by omega),
                Multiset.count_singleton_self, zero_add]
              exact Multiset.count_pos.mpr hy_mem
            · rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right (Ne.symm ha),
                Multiset.count_singleton, ite_eq_right ha2, add_zero]
              exact Nat.zero_le _
        have hlb_sum3 : 2 * (r + 1) + (S + 1) ≤ l_b.sum := by
          have := sum_le_of_le hlb3
          simp only [Multiset.sum_add, Multiset.sum_replicate, Nat.nsmul_eq_mul,
            Multiset.sum_singleton] at this
          exact this
        have hcnt2r : subpartitionCount l (2 * (r + 1)) = 2 := by
          rw [count_at hl, ite_eq_left (by omega), ite_eq_left (by omega)]
        rw [hl_split, subpartitionCount_disjoint_perfect hdisj hl_s_perf (2 * (r + 1))]
          at hcnt2r
        set B := l_b.powerset.toFinset.filter fun u => u.sum ≤ 2 * (r + 1) ∧ 2 * (r + 1) ≤ u.sum + S
        have hsub3 :
            ({Multiset.replicate 2 (r + 1), {r + 1}, {S + 1}} : Finset (Multiset ℕ)) ⊆ B := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rw [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset]
          rcases hv with rfl | rfl | rfl
          · exact ⟨Multiset.le_count_iff_replicate_le.mp hlb_cnt2, by simp; omega⟩
          · exact ⟨Multiset.singleton_le.mpr (Multiset.count_pos.mp (by omega)), by simp; omega⟩
          · exact ⟨Multiset.singleton_le.mpr hy_mem, by simp; omega⟩
        have hcard3 :
            ({Multiset.replicate 2 (r + 1), {r + 1}, {S + 1}} : Finset (Multiset ℕ)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · intro h; exact hy_ne (Multiset.singleton_inj.mp h.symm)
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            constructor
            · intro h; have := congrArg Multiset.card h; simp at this
            · intro h; have := congrArg Multiset.card h; simp at this
        have := Finset.card_le_card hsub3
        omega
      · -- Case l_s.sum > 2 * r + 1: 0, {r+1}, {r+1, r+1} all cover 2*(r+1).
        have hcnt2r : subpartitionCount l (2 * (r + 1)) = 2 := by
          rw [count_at hl, ite_eq_left (by omega), ite_eq_left (by omega)]
        rw [hl_split, subpartitionCount_disjoint_perfect hdisj hl_s_perf (2 * (r + 1))]
          at hcnt2r
        set B := l_b.powerset.toFinset.filter fun u =>
          u.sum ≤ 2 * (r + 1) ∧ 2 * (r + 1) ≤ u.sum + l_s.sum
        have hsub3 : ({0, {r + 1}, Multiset.replicate 2 (r + 1)} : Finset (Multiset ℕ)) ⊆ B := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rw [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset]
          rcases hv with rfl | rfl | rfl
          · exact ⟨Multiset.zero_le _, by simp; omega⟩
          · exact ⟨Multiset.singleton_le.mpr (Multiset.count_pos.mp (by omega)), by simp; omega⟩
          · exact ⟨Multiset.le_count_iff_replicate_le.mp hlb_cnt2, by simp; omega⟩
        have hcard3 :
            ({0, {r + 1}, Multiset.replicate 2 (r + 1)} : Finset (Multiset ℕ)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · intro h; have := congrArg Multiset.card h; simp at this
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            constructor
            · intro h; have := congrArg Multiset.card h; simp at this
            · intro h; have := congrArg Multiset.card h; simp at this
        have := Finset.card_le_card hsub3
        omega
    -- Now l_s.sum = 2 * r + 1! Prove every u ≤ l_b has (r + 1) ∣ u.sum and unique rep.
    have hlb_struct : ∀ m ≤ l_b.sum,
        ((r + 1) ∣ m → ∃! u : Multiset ℕ, u ≤ l_b ∧ u.sum = m) ∧
        (∀ u ≤ l_b, u.sum = m → (r + 1) ∣ m) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro hm_le
        obtain rfl | hm_pos := Nat.eq_zero_or_pos m
        · refine ⟨fun _ => ⟨0, ⟨Multiset.zero_le _, rfl⟩, fun u ⟨hu_le, hu_sum⟩ => ?_⟩,
            fun _ _ _ => dvd_zero _⟩
          by_contra hne
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
          have hxge := (Multiset.mem_filter.mp (Multiset.mem_of_le hu_le hx)).2
          have := Multiset.le_sum_of_mem hx
          omega
        · by_cases hm_lt : m < r + 1
          · refine ⟨fun hdvd => absurd (Nat.le_of_dvd hm_pos hdvd) (not_le.mpr hm_lt),
              fun u hu_le hu_sum => ?_⟩
            have hne : u ≠ 0 := by rintro rfl; simp at hu_sum; omega
            obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
            have hxge := (Multiset.mem_filter.mp (Multiset.mem_of_le hu_le hx)).2
            have := Multiset.le_sum_of_mem hx
            omega
          · have hm_ge : r + 1 ≤ m := by omega
            have hcntm : subpartitionCount l m = 2 := by
              rw [count_at hl, ite_eq_left (by omega), ite_eq_left (by omega)]
            rw [hl_split, subpartitionCount_disjoint_perfect hdisj hl_s_perf m] at hcntm
            set Cm := l_b.powerset.toFinset.filter fun u => u.sum ≤ m ∧ m ≤ u.sum + l_s.sum
            set q := m / (r + 1) with hq_def
            have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < r + 1)).mpr (by omega)
            have hdiv_eq : (r + 1) * q + m % (r + 1) = m := Nat.div_add_mod m (r + 1)
            have hmod_lt : m % (r + 1) < r + 1 := Nat.mod_lt m (by omega)
            have hmul_prev : (r + 1) * (q - 1) + (r + 1) = (r + 1) * q := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel hq_pos]
            obtain ⟨u_prev, ⟨hu_prev_le, hu_prev_sum⟩, hu_prev_uniq⟩ :=
              (ihm ((r + 1) * (q - 1)) (by omega) (by omega)).1 (dvd_mul_right _ _)
            by_cases hdvd : (r + 1) ∣ m
            · refine ⟨fun _ => ?_, fun _ _ _ => hdvd⟩
              have hmod0 : m % (r + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
              have hmq : (r + 1) * q = m := by omega
              -- Every u ∈ Cm with u.sum < m must equal u_prev!
              have hlt_eq : ∀ u ∈ Cm, u.sum < m → u = u_prev := by
                intro u hu hult
                rw [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset] at hu
                have hudvd : (r + 1) ∣ u.sum := (ihm u.sum hult (by omega)).2 u hu.1 rfl
                obtain ⟨j, hj⟩ := hudvd
                have hj_eq : j = q - 1 := by nlinarith
                exact hu_prev_uniq u ⟨hu.1, by rw [hj, hj_eq]⟩
              have hprev_in : u_prev ∈ Cm := by
                rw [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset]
                exact ⟨hu_prev_le, by omega, by omega⟩
              have hCm_erase : (Cm.erase u_prev).card = 1 := by
                rw [Finset.card_erase_of_mem hprev_in, hcntm]
              obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hCm_erase
              have hu₀_in : u₀ ∈ Cm.erase u_prev := by rw [hu₀_eq]; simp
              obtain ⟨hu₀_ne, hu₀_Cm⟩ := Finset.mem_erase.mp hu₀_in
              rw [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset] at hu₀_Cm
              have hu₀_sum : u₀.sum = m := by
                by_contra hne
                exact hu₀_ne (hlt_eq u₀ (Finset.mem_filter.mpr
                  ⟨Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hu₀_Cm.1), hu₀_Cm.2⟩)
                  (by omega))
              refine ⟨u₀, ⟨hu₀_Cm.1, hu₀_sum⟩, fun v ⟨hv_le, hv_sum⟩ => ?_⟩
              have hv_in : v ∈ Cm.erase u_prev := by
                refine Finset.mem_erase.mpr ⟨fun h => by rw [h] at hv_sum; omega, ?_⟩
                rw [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset]
                exact ⟨hv_le, by omega, by omega⟩
              rw [hu₀_eq, Finset.mem_singleton] at hv_in
              exact hv_in
            · refine ⟨fun h => absurd h hdvd, fun u hu_le hu_sum => ?_⟩
              exfalso
              have hmod_pos : 0 < m % (r + 1) := by
                have : m % (r + 1) ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
                omega
              obtain ⟨u_q, ⟨hu_q_le, hu_q_sum⟩, _⟩ :=
                (ihm ((r + 1) * q) (by omega) (by omega)).1 (dvd_mul_right _ _)
              have hsub3 : ({u_prev, u_q, u} : Finset (Multiset ℕ)) ⊆ Cm := by
                intro v hv
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rw [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset]
                rcases hv with rfl | rfl | rfl
                · exact ⟨hu_prev_le, by omega, by omega⟩
                · exact ⟨hu_q_le, by omega, by omega⟩
                · exact ⟨hu_le, by omega, by omega⟩
              have hcard3 : ({u_prev, u_q, u} : Finset (Multiset ℕ)).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_pair]
                · intro h; rw [h] at hu_q_sum; omega
                · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h => by rw [h] at hu_prev_sum; omega,
                    fun h => by rw [h] at hu_prev_sum; omega⟩
              have := Finset.card_le_card hsub3
              omega
    have hlb_dvd : ∀ x ∈ l_b, r + 1 ∣ x := fun x hx =>
      (hlb_struct x (Multiset.le_sum_of_mem hx)).2 {x} (Multiset.singleton_le.mpr hx)
        (Multiset.sum_singleton x)
    obtain ⟨γ, hγ_eq⟩ := exists_map_mul_of_dvd hlb_dvd
    have hγ_perf : IsPerfectPartition γ.sum γ := by
      rw [isPerfectPartition_iff_existsUnique]
      refine ⟨rfl, fun k hk => ?_⟩
      have hlb_sum_eq : l_b.sum = (r + 1) * γ.sum := by
        rw [hγ_eq, Multiset.sum_map_mul_left, Multiset.map_id']
      have hkm : (r + 1) * k ≤ l_b.sum := by rw [hlb_sum_eq]; exact Nat.mul_le_mul_left _ hk
      obtain ⟨u, ⟨hu_le, hu_sum⟩, hu_uniq⟩ := (hlb_struct ((r + 1) * k) hkm).1 (dvd_mul_right _ _)
      have hu_dvd : ∀ x ∈ u, r + 1 ∣ x := fun x hx => hlb_dvd x (Multiset.mem_of_le hu_le hx)
      obtain ⟨v, rfl⟩ := exists_map_mul_of_dvd hu_dvd
      have hv_le : v ≤ γ := (multiset_map_mul_le_iff (by omega : 0 < r + 1)).mp (hγ_eq ▸ hu_le)
      have hv_sum : v.sum = k := by
        rw [Multiset.sum_map_mul_left, Multiset.map_id'] at hu_sum
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r + 1) hu_sum
      refine ⟨v, ⟨hv_le, hv_sum⟩, fun w ⟨hw_le, hw_sum⟩ => ?_⟩
      have hw_eq : w.map ((r + 1) * ·) = v.map ((r + 1) * ·) :=
        hu_uniq _ ⟨hγ_eq ▸ Multiset.map_le_map hw_le,
          by rw [Multiset.sum_map_mul_left, Multiset.map_id', hw_sum]⟩
      exact multiset_map_mul_inj (by omega : 0 < r + 1) hw_eq
    obtain ⟨b, hb, hbprod, hb_eq⟩ := exists_factorization_of_isPerfectPartition hl_s_perf
    obtain ⟨c, hc, hcprod, hc_eq⟩ := exists_factorization_of_isPerfectPartition hγ_perf
    have hbprod' : b.prod = 2 * (r + 1) := by omega
    have hγ_cnt1 : 2 ≤ γ.count 1 := by
      have hinj : Function.Injective ((r + 1) * ·) :=
        fun x y hxy => Nat.eq_of_mul_eq_mul_left (by omega : 0 < r + 1) hxy
      have hcnt := Multiset.count_map_eq_count' ((r + 1) * ·) γ hinj 1
      rw [mul_one, ← hγ_eq] at hcnt
      omega
    have hc0 : c ≠ [] := by
      rintro rfl
      simp only [perfectPartitionOfFactorization] at hc_eq
      rw [hc_eq, Multiset.count_zero] at hγ_cnt1
      omega
    have hcj : ∀ x ∈ c.head?, 2 < x := by
      cases c with
      | nil => exact absurd rfl hc0
      | cons c₁ cs =>
        intro x hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        have hc₁ : 2 ≤ c₁ := hc c₁ (by simp)
        have hcs : ∀ y ∈ cs, 2 ≤ y := fun y hy => hc y (by simp [hy])
        rw [hc_eq, perfectPartitionOfFactorization_count_one c₁ cs hc₁ hcs] at hγ_cnt1
        omega
    have hbj : ∀ x ∈ b.getLast?, 2 < x := by
      intro x hx
      have hxmem : x ∈ b := List.mem_of_getLast? hx
      have hx2 : 2 ≤ x := hb x hxmem
      by_contra hle
      have hx_eq : x = 2 := by omega
      subst hx_eq
      have hb_ne : b ≠ [] := by rintro rfl; simp at hx
      obtain ⟨b₀, z, hb₀⟩ := exists_append_singleton hb_ne
      have hb₀_last : b.getLast? = some 2 := hx
      rw [hb₀, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hb₀_last
      subst hb₀_last
      have hb₀_prod : b₀.prod = r + 1 := by
        rw [hb₀, List.prod_append, List.prod_singleton] at hbprod'
        omega
      have hr1_in_ls : r + 1 ∈ l_s := by
        rw [hb_eq, hb₀]
        exact (perfectPartitionOfFactorization_mem_iff (hb₀ ▸ hb) (by omega)).mpr
          ⟨b₀, [2], rfl, hb₀_prod, by simp⟩
      have := (Multiset.mem_filter.mp hr1_in_ls).2
      omega
    have hbc_prod : (b ++ c).prod = 2 * (N - r) := by
      rw [List.prod_append, hbprod', hcprod]
      have hlb_s : l_b.sum = (r + 1) * γ.sum := by
        rw [hγ_eq, Multiset.sum_map_mul_left, Multiset.map_id']
      have hmul : 2 * (r + 1) * (γ.sum + 1) = 2 * ((r + 1) * γ.sum + (r + 1)) := by ring
      omega
    by_cases hblen : 2 ≤ b.length
    · right
      exact ⟨b, c, hb, hc, hblen, hc0, hbprod', hbc_prod, hbj, hcj,
        by rw [hl_split, hb_eq, hγ_eq, hc_eq]⟩
    · left
      cases b with
      | nil => simp at hbprod'; omega
      | cons b₁ bs =>
        cases bs with
        | cons _ _ => simp at hblen
        | nil =>
          simp only [List.prod_cons, List.prod_nil, mul_one] at hbprod'
          subst hbprod'
          refine (isTypeADoublePerfect_iff r N hr hN l).mpr ?_
          refine ⟨perfectPartitionOfFactorization ((r + 1) :: c), ?_, Or.inl ⟨?_, ?_⟩⟩
          · have hperf := perfectPartitionOfFactorization_isPerfect ((r + 1) :: c) (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · exact hc x hx)
            have hpc : ((r + 1) :: c).prod = N - r := by
              rw [List.prod_cons]
              rw [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hbc_prod
              have : 2 * ((r + 1) * c.prod) = 2 * (N - r) := by linarith
              omega
            rwa [hpc] at hperf
          · rw [perfectPartitionOfFactorization_count_one (r + 1) c (by omega) hc]
            omega
          · rw [hl_split, hb_eq, hγ_eq, hc_eq]
            simp only [perfectPartitionOfFactorization, Multiset.map_zero, add_zero,
              Nat.add_sub_cancel, show 2 * (r + 1) - 1 = r + (r + 1) by omega,
              Multiset.replicate_add]
            abel

/-! ### Adding a copy of the largest part -/

private theorem perfectPartitionOfFactorization_concat_succ (b : List ℕ) (a : ℕ) (ha : 1 ≤ a) :
    perfectPartitionOfFactorization (b ++ [a + 1]) =
      perfectPartitionOfFactorization (b ++ [a]) + {b.prod} := by
  rw [perfectPartitionOfFactorization_append, perfectPartitionOfFactorization_append]
  simp only [perfectPartitionOfFactorization, Multiset.map_zero, add_zero, Nat.add_sub_cancel,
    Multiset.map_replicate, mul_one]
  have hrep : Multiset.replicate a b.prod = Multiset.replicate (a - 1) b.prod + {b.prod} := by
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    rw [Nat.add_sub_cancel, Multiset.replicate_succ, ← Multiset.singleton_add, add_comm]
  rw [hrep, add_assoc]

private theorem perfectPartitionOfFactorization_sup_concat {b : List ℕ} {a : ℕ}
    (hb : ∀ x ∈ b, 2 ≤ x) (ha : 2 ≤ a) :
    (perfectPartitionOfFactorization (b ++ [a])).sup = b.prod := by
  rw [perfectPartitionOfFactorization_append]
  simp only [perfectPartitionOfFactorization, Multiset.map_zero, add_zero, Multiset.map_replicate,
    mul_one, Multiset.sup_add]
  have hrep : (Multiset.replicate (a - 1) b.prod).sup = b.prod := by
    apply le_antisymm
    · rw [Multiset.sup_le]
      intro x hx
      rw [(Multiset.mem_replicate.mp hx).2]
    · exact Multiset.le_sup (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
  rw [hrep]
  apply max_eq_right
  rw [Multiset.sup_le]
  intro x hx
  have hsum := perfectPartitionOfFactorization_sum_add_one b (fun y hy => by have := hb y hy; omega)
  have hle := Multiset.le_sum_of_mem hx
  omega

/-- **Adding a copy of the largest part to a double-perfect partition.** Let $r \ge 1$,
$n \ge 2(r+1)$, and let $\lambda$ be a double-perfect partition of $n$ of order $r$ whose largest
part $\ell$ is not $r + 1$. Then $\lambda$ with one more part $\ell$ is a double-perfect partition
of $n + \ell$ of order $r$. The condition $\ell \ne r + 1$ cannot be dropped: $(1^2, 3^4, 6)$ is
a Type-A double-perfect partition of $20$ of order $5$, but $(1^2, 3^4, 6^2)$ is not a
double-perfect partition of $26$ of order $5$.

The hypothesis $n \ge 2(r+1)$ is needed: for $r = 1$, $(1^3)$ is a double-perfect partition of
$3$ of order $1$, but $(1^4)$ is not a double-perfect partition of $4$ of order $1$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Corollary 3 (`integers-2025-A109-cor-3`). -/
public theorem isDoublePerfectOfOrder_add_largest :
    (∀ (r n : ℕ), 1 ≤ r → 2 * (r + 1) ≤ n → ∀ l : Multiset ℕ, IsDoublePerfectOfOrder r n l →
      l.sup ≠ r + 1 → IsDoublePerfectOfOrder r (n + l.sup) (l + {l.sup})) ∧
    IsTypeADoublePerfect 5 20 {1, 1, 3, 3, 3, 3, 6} ∧
    ¬ IsDoublePerfectOfOrder 5 26 {1, 1, 3, 3, 3, 3, 6, 6} := by
  refine ⟨?_, ?_, ?_⟩
  · intro r n hr hn l hl hsup
    rcases doublePerfect_typeA_or_typeB hr hn hl with htypeA | htypeB
    · obtain ⟨β, hβ, ⟨hc1, rfl⟩ | ⟨hne1, hnot, rfl⟩⟩ :=
        (isTypeADoublePerfect_iff r n hr hn l).mp htypeA
      · obtain ⟨as, has, hprod, rfl⟩ := exists_factorization_of_isPerfectPartition hβ
        have has_ne : as ≠ [] := by rintro rfl; simp at hprod; omega
        obtain ⟨b, a, rfl⟩ := exists_append_singleton has_ne
        have hb : ∀ x ∈ b, 2 ≤ x := fun x hx => has x (by simp [hx])
        have ha : 2 ≤ a := has a (by simp)
        have hsup_eq : (perfectPartitionOfFactorization (b ++ [a]) +
            Multiset.replicate (r + 1) 1).sup = b.prod := by
          rw [Multiset.sup_add, perfectPartitionOfFactorization_sup_concat hb ha]
          have hrep : (Multiset.replicate (r + 1) 1).sup = 1 := by
            apply le_antisymm
            · rw [Multiset.sup_le]; intro x hx; rw [(Multiset.mem_replicate.mp hx).2]
            · exact Multiset.le_sup (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
          rw [hrep]
          have : 1 ≤ b.prod := list_prod_pos fun x hx => by have := hb x hx; omega
          exact max_eq_left this
        rw [hsup_eq] at hsup ⊢
        have hb_ne : b ≠ [] := by
          rintro rfl
          simp only [List.nil_append] at hc1 hprod
          rw [perfectPartitionOfFactorization_count_one a [] ha (by simp)] at hc1
          simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
          omega
        have hhead_eq : (b ++ [a + 1]).head? = (b ++ [a]).head? := by
          rw [List.head?_append_of_ne_nil _ hb_ne, List.head?_append_of_ne_nil _ hb_ne]
        have hnew_ge : ∀ x ∈ b ++ [a + 1], 2 ≤ x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hb x hx
          · simp only [List.mem_singleton] at hx; omega
        have hnew_prod : (b ++ [a + 1]).prod = n + b.prod - r := by
          rw [List.prod_append, List.prod_singleton, Nat.mul_add_one]
          rw [List.prod_append, List.prod_singleton] at hprod
          omega
        have hnew_perf : IsPerfectPartition (n + b.prod - r - 1)
            (perfectPartitionOfFactorization (b ++ [a + 1])) := by
          have h := perfectPartitionOfFactorization_isPerfect (b ++ [a + 1]) hnew_ge
          rwa [hnew_prod] at h
        have hnew_cnt1 : (perfectPartitionOfFactorization (b ++ [a + 1])).count 1 = r := by
          cases b with
          | nil => exact absurd rfl hb_ne
          | cons b₀ bs =>
            have hb₀ : 2 ≤ b₀ := hb b₀ (by simp)
            simp only [List.cons_append] at hc1 ⊢
            rw [perfectPartitionOfFactorization_count_one b₀ (bs ++ [a + 1]) hb₀
              (fun x hx => hnew_ge x (by simp [hx]))]
            rw [perfectPartitionOfFactorization_count_one b₀ (bs ++ [a]) hb₀
              (fun x hx => has x (by simp [hx]))] at hc1
            exact hc1
        have htypeA' : IsTypeADoublePerfect r (n + b.prod)
            (perfectPartitionOfFactorization (b ++ [a]) +
              Multiset.replicate (r + 1) 1 + {b.prod}) := by
          refine (isTypeADoublePerfect_iff r (n + b.prod) hr (by omega) _).mpr ?_
          refine ⟨perfectPartitionOfFactorization (b ++ [a + 1]), hnew_perf, Or.inl ⟨hnew_cnt1, ?_⟩⟩
          rw [perfectPartitionOfFactorization_concat_succ b a (by omega)]
          abel
        exact htypeA'.1
      · obtain ⟨as, has, hprod, rfl⟩ := exists_factorization_of_isPerfectPartition hβ
        have has_ne : as ≠ [] := by rintro rfl; simp at hprod; omega
        obtain ⟨b, a, rfl⟩ := exists_append_singleton has_ne
        have hb : ∀ x ∈ b, 2 ≤ x := fun x hx => has x (by simp [hx])
        have ha : 2 ≤ a := has a (by simp)
        have hsup_eq : (perfectPartitionOfFactorization (b ++ [a]) + {r + 1}).sup =
            max b.prod (r + 1) := by
          rw [Multiset.sup_add, perfectPartitionOfFactorization_sup_concat hb ha,
            Multiset.sup_singleton]
        rw [hsup_eq] at hsup ⊢
        have hb_gt : r + 1 < b.prod := by
          by_contra hle
          exact hsup (max_eq_right (not_lt.mp hle))
        rw [max_eq_left (le_of_lt hb_gt)]
        have hb_ne : b ≠ [] := by rintro rfl; simp at hb_gt
        have hnew_ge : ∀ x ∈ b ++ [a + 1], 2 ≤ x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hb x hx
          · simp only [List.mem_singleton] at hx; omega
        have hnew_prod : (b ++ [a + 1]).prod = n + b.prod - r := by
          rw [List.prod_append, List.prod_singleton, Nat.mul_add_one]
          rw [List.prod_append, List.prod_singleton] at hprod
          omega
        have hnew_perf : IsPerfectPartition (n + b.prod - r - 1)
            (perfectPartitionOfFactorization (b ++ [a + 1])) := by
          have h := perfectPartitionOfFactorization_isPerfect (b ++ [a + 1]) hnew_ge
          rwa [hnew_prod] at h
        have hnew_cnt1 : (perfectPartitionOfFactorization (b ++ [a + 1])).count 1 ≠ r := by
          cases b with
          | nil => exact absurd rfl hb_ne
          | cons b₀ bs =>
            have hb₀ : 2 ≤ b₀ := hb b₀ (by simp)
            simp only [List.cons_append] at hne1 ⊢
            rw [perfectPartitionOfFactorization_count_one b₀ (bs ++ [a + 1]) hb₀
              (fun x hx => hnew_ge x (by simp [hx]))]
            rw [perfectPartitionOfFactorization_count_one b₀ (bs ++ [a]) hb₀
              (fun x hx => has x (by simp [hx]))] at hne1
            exact hne1
        have hnew_not : r + 1 ∉ perfectPartitionOfFactorization (b ++ [a + 1]) := by
          rw [perfectPartitionOfFactorization_concat_succ b a (by omega), Multiset.mem_add,
            Multiset.mem_singleton]
          rintro (h | h)
          · exact hnot h
          · omega
        have htypeA' : IsTypeADoublePerfect r (n + b.prod)
            (perfectPartitionOfFactorization (b ++ [a]) + {r + 1} + {b.prod}) := by
          refine (isTypeADoublePerfect_iff r (n + b.prod) hr (by omega) _).mpr ?_
          refine ⟨perfectPartitionOfFactorization (b ++ [a + 1]), hnew_perf,
            Or.inr ⟨hnew_cnt1, hnew_not, ?_⟩⟩
          rw [perfectPartitionOfFactorization_concat_succ b a (by omega)]
          abel
        exact htypeA'.1
    · obtain ⟨b, c, hb, hc, hblen, hc0, hbprod, hbc_prod, hbj, hcj, rfl⟩ := htypeB
      obtain ⟨c₀, a, rfl⟩ := exists_append_singleton hc0
      have hc₀ : ∀ x ∈ c₀, 2 ≤ x := fun x hx => hc x (by simp [hx])
      have ha : 2 ≤ a := hc a (by simp)
      have hsup_eq : (perfectPartitionOfFactorization b +
          (perfectPartitionOfFactorization (c₀ ++ [a])).map ((r + 1) * ·)).sup =
          (r + 1) * c₀.prod := by
        rw [Multiset.sup_add]
        have hmap_sup : ((perfectPartitionOfFactorization (c₀ ++ [a])).map ((r + 1) * ·)).sup =
            (r + 1) * c₀.prod := by
          apply le_antisymm
          · rw [Multiset.sup_le]
            intro y hy
            obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
            have hle := Multiset.le_sup hz
            rw [perfectPartitionOfFactorization_sup_concat hc₀ ha] at hle
            exact Nat.mul_le_mul_left _ hle
          · have hmem : c₀.prod ∈ perfectPartitionOfFactorization (c₀ ++ [a]) := by
              rw [perfectPartitionOfFactorization_append]
              simp only [perfectPartitionOfFactorization, Multiset.mem_add, Multiset.mem_map,
                Multiset.mem_replicate]
              exact Or.inr ⟨1, Or.inl ⟨by omega, rfl⟩, mul_one _⟩
            exact Multiset.le_sup (Multiset.mem_map_of_mem _ hmem)
        rw [hmap_sup]
        apply max_eq_right
        rw [Multiset.sup_le]
        intro x hx
        have hlt := perfectPartitionOfFactorization_lt_of_getLast_gt hb hbj (by omega) x hx
        have hlt' : x < r + 1 := by omega
        have hc₀_pos : 1 ≤ c₀.prod := list_prod_pos fun y hy => by have := hc₀ y hy; omega
        nlinarith
      rw [hsup_eq] at hsup ⊢
      have hc₀_ne : c₀ ≠ [] := by rintro rfl; simp at hsup
      have hnew_c : ∀ x ∈ c₀ ++ [a + 1], 2 ≤ x := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hc₀ x hx
        · simp only [List.mem_singleton] at hx; omega
      have hnew_cj : ∀ x ∈ (c₀ ++ [a + 1]).head?, 2 < x := by
        rw [List.head?_append_of_ne_nil _ hc₀_ne]
        rw [List.head?_append_of_ne_nil _ hc₀_ne] at hcj
        exact hcj
      have hnew_prod : (b ++ (c₀ ++ [a + 1])).prod = 2 * (n + (r + 1) * c₀.prod - r) := by
        rw [List.prod_append, hbprod, List.prod_append, List.prod_singleton]
        rw [List.prod_append, hbprod, List.prod_append, List.prod_singleton] at hbc_prod
        have hmul : 2 * (r + 1) * (c₀.prod * (a + 1)) =
            2 * (r + 1) * (c₀.prod * a) + 2 * ((r + 1) * c₀.prod) := by ring
        omega
      have hres := (halvedPerfect_isDoublePerfect_not_typeA r (n + (r + 1) * c₀.prod) hr
        b (c₀ ++ [a + 1]) hb hnew_c hblen (by simp) hbprod hnew_prod hbj hnew_cj).1
      rw [perfectPartitionOfFactorization_concat_succ c₀ a (by omega), Multiset.map_add,
        Multiset.map_singleton, ← add_assoc] at hres
      exact hres
  · refine (isTypeADoublePerfect_iff 5 20 (by decide) (by decide) _).mpr
      ⟨{1, 1, 3, 3, 3, 3}, ?_, Or.inr ⟨by decide, by decide, by decide⟩⟩
    have hperf := perfectPartitionOfFactorization_isPerfect [3, 5] (by decide)
    rw [show ({1, 1, 3, 3, 3, 3} : Multiset ℕ) = perfectPartitionOfFactorization [3, 5] by decide]
    exact hperf
  · intro h
    have hc := h.2.2 12 (by decide)
    change subpartitionCount {1, 1, 3, 3, 3, 3, 6, 6} 12 = 2 at hc
    exact (by decide +kernel : subpartitionCount {1, 1, 3, 3, 3, 3, 6, 6} 12 ≠ 2) hc

/-! ### Counting Type-B and all double-perfect partitions of higher order -/

private theorem typeBDoublePerfect_ncard_general (r N : ℕ) (hr : 1 ≤ r) (hN : 2 * (r + 1) ≤ N) :
    ({l | IsDoublePerfectOfOrder r N l ∧ ¬ IsTypeADoublePerfect r N l}.ncard : ℤ) =
      if N % (2 * (r + 1)) = r then
        ((orderedFactorizationCount (2 * (r + 1)) : ℤ) - 1 - orderedFactorizationCount (r + 1)) *
          ((orderedFactorizationCount ((N - r) / (r + 1)) : ℤ) -
            orderedFactorizationCount ((N - r) / (2 * (r + 1))))
      else if N % (2 * (r + 1)) = 2 * (r + 1) - 1 then
        ((orderedFactorizationCount (2 * (r + 1)) : ℤ) - 1 - orderedFactorizationCount (r + 1)) *
          orderedFactorizationCount ((N - r) / (r + 1))
      else 0 := by
  let B := (orderedFactorizations (2 * (r + 1))).filter fun b =>
    2 ≤ b.length ∧ ∀ x ∈ b.getLast?, 2 < x
  have hB_card : (B.card : ℤ) =
      (orderedFactorizationCount (2 * (r + 1)) : ℤ) - 1 - orderedFactorizationCount (r + 1) := by
    let B₁ := (orderedFactorizations (2 * (r + 1))).filter fun b => b.length = 1
    let B₂ := (orderedFactorizations (2 * (r + 1))).filter fun b => b.getLast? = some 2
    have hB₁_eq : B₁ = {[2 * (r + 1)]} := by
      ext b
      simp only [B₁, Finset.mem_filter, mem_orderedFactorizations, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hprod⟩, hlen⟩
        cases b with
        | nil => simp at hlen
        | cons x xs =>
          cases xs with
          | nil => simp at hprod; simp [hprod]
          | cons _ _ => simp at hlen
      · rintro rfl; simp
    have hB₁_card : B₁.card = 1 := by rw [hB₁_eq, Finset.card_singleton]
    have hB₂_card : B₂.card = orderedFactorizationCount (r + 1) := by
      have h := card_orderedFactorizations_getLast_eq (2 * (r + 1)) 2 (le_refl 2)
      rw [ite_eq_left (dvd_mul_right 2 (r + 1)),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
      exact h
    have hdisj12 : Disjoint B₁ B₂ := by
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      rw [hB₁_eq, Finset.mem_singleton] at hb₁
      subst hb₁
      rw [Finset.mem_filter] at hb₂
      simp only [List.getLast?_singleton, Option.some.injEq] at hb₂
      omega
    have hdisjB : Disjoint B (B₁ ∪ B₂) := by
      rw [Finset.disjoint_left]
      intro b hb h12
      rw [Finset.mem_filter] at hb
      rw [Finset.mem_union] at h12
      rcases h12 with h1 | h2
      · rw [Finset.mem_filter] at h1; omega
      · rw [Finset.mem_filter] at h2
        have := hb.2.2 2 h2.2
        omega
    have hunion : B ∪ (B₁ ∪ B₂) = orderedFactorizations (2 * (r + 1)) := by
      ext b
      simp only [B, B₁, B₂, Finset.mem_union, Finset.mem_filter, mem_orderedFactorizations]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hb_ne : b ≠ [] := by rintro rfl; simp at h; omega
        by_cases hlen : b.length = 1
        · exact Or.inr (Or.inl ⟨h, hlen⟩)
        · have hlen2 : 2 ≤ b.length := by
            cases b with
            | nil => exact absurd rfl hb_ne
            | cons _ bs =>
              cases bs with
              | nil => simp at hlen
              | cons _ _ => simp
          by_cases hlast : b.getLast? = some 2
          · exact Or.inr (Or.inr ⟨h, hlast⟩)
          · left
            refine ⟨h, hlen2, fun x hx => ?_⟩
            have hx2 : 2 ≤ x := h.1 x (List.mem_of_getLast? hx)
            have hne : x ≠ 2 := fun h' => hlast (h' ▸ hx)
            omega
    have htot := card_orderedFactorizations (2 * (r + 1))
    rw [← hunion, Finset.card_union_of_disjoint hdisjB,
      Finset.card_union_of_disjoint hdisj12, hB₁_card, hB₂_card] at htot
    omega
  have hdvd_M : 2 * (r + 1) ∣ N - r ↔ N % (2 * (r + 1)) = r := by
    constructor
    · rintro ⟨k, hk⟩
      have hN_eq : N = 2 * (r + 1) * k + r := by omega
      rw [hN_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · intro hmod
      refine ⟨N / (2 * (r + 1)), ?_⟩
      have := Nat.div_add_mod N (2 * (r + 1))
      omega
  have hdvd_r1 : r + 1 ∣ N - r ↔
      N % (2 * (r + 1)) = r ∨ N % (2 * (r + 1)) = 2 * (r + 1) - 1 := by
    constructor
    · rintro ⟨k, hk⟩
      have hN_eq : N = (r + 1) * k + r := by omega
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        have : N = 2 * (r + 1) * m + r := by linarith
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · right
        have : N = 2 * (r + 1) * m + (2 * (r + 1) - 1) := by
          have : (r + 1) * (2 * m + 1) + r = 2 * (r + 1) * m + (2 * r + 1) := by ring
          omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · rintro (hmod | hmod)
      · exact dvd_trans ⟨2, by ring⟩ (hdvd_M.mpr hmod)
      · refine ⟨2 * (N / (2 * (r + 1))) + 1, ?_⟩
        have hdiv := Nat.div_add_mod N (2 * (r + 1))
        have hmul : (r + 1) * (2 * (N / (2 * (r + 1))) + 1) =
            2 * (r + 1) * (N / (2 * (r + 1))) + (r + 1) := by ring
        omega
  by_cases hr1 : r + 1 ∣ N - r
  · set Q := (N - r) / (r + 1) with hQ_def
    have hQ_ge : 2 ≤ Q := by
      obtain ⟨k, hk⟩ := hr1
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k ≤ 1 := by omega
        have : (r + 1) * k ≤ r + 1 := by nlinarith
        omega
      have : Q = k := by rw [hQ_def, hk, Nat.mul_div_cancel_left _ (by omega : 0 < r + 1)]
      omega
    let C := (orderedFactorizations Q).filter fun c => c ≠ [] ∧ ∀ x ∈ c.head?, 2 < x
    let S := (B ×ˢ C).image fun p =>
      perfectPartitionOfFactorization p.1 +
        (perfectPartitionOfFactorization p.2).map ((r + 1) * ·)
    have hset : {l | IsDoublePerfectOfOrder r N l ∧ ¬ IsTypeADoublePerfect r N l} =
        (S : Set (Multiset ℕ)) := by
      ext l
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_product, S, B, C,
        Finset.mem_filter, mem_orderedFactorizations, Prod.exists]
      constructor
      · rintro ⟨hl, hnotA⟩
        rcases doublePerfect_typeA_or_typeB hr hN hl with hA | hB
        · exact absurd hA hnotA
        · obtain ⟨b, c, hb, hc, hblen, hc0, hbprod, hbc_prod, hbj, hcj, rfl⟩ := hB
          refine ⟨b, c, ⟨⟨⟨hb, hbprod⟩, hblen, hbj⟩, ⟨⟨hc, ?_⟩, hc0, hcj⟩⟩, rfl⟩
          rw [List.prod_append, hbprod] at hbc_prod
          have : (r + 1) * c.prod = N - r := by
            have : 2 * ((r + 1) * c.prod) = 2 * (N - r) := by linarith
            omega
          rw [hQ_def, ← this, Nat.mul_div_cancel_left _ (by omega : 0 < r + 1)]
      · rintro ⟨b, c, ⟨⟨⟨hb, hbprod⟩, hblen, hbj⟩, ⟨⟨hc, hcprod⟩, hc0, hcj⟩⟩, rfl⟩
        have hbc_prod : (b ++ c).prod = 2 * (N - r) := by
          rw [List.prod_append, hbprod, hcprod, hQ_def]
          have hmul := Nat.mul_div_cancel' hr1
          linarith
        exact halvedPerfect_isDoublePerfect_not_typeA r N hr b c hb hc hblen hc0 hbprod
          hbc_prod hbj hcj
    have hS_card : S.card = B.card * C.card := by
      rw [← Finset.card_product]
      apply Finset.card_image_of_injOn
      rintro ⟨b₁, c₁⟩ h₁ ⟨b₂, c₂⟩ h₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
      simp only [B, C, Finset.mem_filter, mem_orderedFactorizations] at h₁ h₂
      have hlt₁ : ∀ x ∈ perfectPartitionOfFactorization b₁, x < r + 1 := fun x hx => by
        have := perfectPartitionOfFactorization_lt_of_getLast_gt h₁.1.1.1 h₁.1.2.2 (by omega) x hx
        omega
      have hlt₂ : ∀ x ∈ perfectPartitionOfFactorization b₂, x < r + 1 := fun x hx => by
        have := perfectPartitionOfFactorization_lt_of_getLast_gt h₂.1.1.1 h₂.1.2.2 (by omega) x hx
        omega
      have hge₁ : ∀ y ∈ (perfectPartitionOfFactorization c₁).map ((r + 1) * ·), r + 1 ≤ y := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
        have := perfectPartitionOfFactorization_pos c₁ h₁.2.1.1 z hz
        nlinarith
      have hge₂ : ∀ y ∈ (perfectPartitionOfFactorization c₂).map ((r + 1) * ·), r + 1 ≤ y := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
        have := perfectPartitionOfFactorization_pos c₂ h₂.2.1.1 z hz
        nlinarith
      have hb_eq : perfectPartitionOfFactorization b₁ = perfectPartitionOfFactorization b₂ := by
        have hf := congrArg (Multiset.filter (· < r + 1)) heq
        simp only [Multiset.filter_add] at hf
        rw [Multiset.filter_eq_self.mpr hlt₁, Multiset.filter_eq_self.mpr hlt₂,
          Multiset.filter_eq_nil.mpr (fun y hy => by have := hge₁ y hy; omega),
          Multiset.filter_eq_nil.mpr (fun y hy => by have := hge₂ y hy; omega),
          add_zero, add_zero] at hf
        exact hf
      have hc_eq : perfectPartitionOfFactorization c₁ = perfectPartitionOfFactorization c₂ := by
        rw [hb_eq] at heq
        exact multiset_map_mul_inj (by omega : 0 < r + 1) (add_left_cancel heq)
      exact Prod.ext (perfectPartitionOfFactorization_inj h₁.1.1.1 h₂.1.1.1 hb_eq)
        (perfectPartitionOfFactorization_inj h₁.2.1.1 h₂.2.1.1 hc_eq)
    have hC_card : C.card + ((orderedFactorizations Q).filter fun c => c.head? = some 2).card =
        orderedFactorizationCount Q := by
      have hdisjC : Disjoint C ((orderedFactorizations Q).filter fun c => c.head? = some 2) := by
        rw [Finset.disjoint_left]
        intro c hc₁ hc₂
        rw [Finset.mem_filter] at hc₁ hc₂
        have := hc₁.2.2 2 hc₂.2
        omega
      have hunionC : C ∪ ((orderedFactorizations Q).filter fun c => c.head? = some 2) =
          orderedFactorizations Q := by
        ext c
        simp only [C, Finset.mem_union, Finset.mem_filter, mem_orderedFactorizations]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          have hc_ne : c ≠ [] := by rintro rfl; simp at h; omega
          by_cases h2 : c.head? = some 2
          · exact Or.inr ⟨h, h2⟩
          · left
            refine ⟨h, hc_ne, fun x hx => ?_⟩
            have hx2 : 2 ≤ x := h.1 x (List.mem_of_head? hx)
            have hne : x ≠ 2 := fun h' => h2 (h' ▸ hx)
            omega
      rw [← Finset.card_union_of_disjoint hdisjC, hunionC, card_orderedFactorizations Q]
    have hC2 := card_orderedFactorizations_head_eq Q 2 (le_refl 2)
    rw [hset, Set.ncard_coe_finset, hS_card]
    rcases hdvd_r1.mp hr1 with hmod | hmod
    · rw [ite_eq_left hmod]
      have h2Q : 2 ∣ Q := by
        obtain ⟨k, hk⟩ := hdvd_M.mpr hmod
        refine ⟨k, ?_⟩
        rw [hQ_def, hk]
        have : 2 * (r + 1) * k = (r + 1) * (2 * k) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by omega : 0 < r + 1)]
      have hQ2_eq : Q / 2 = (N - r) / (2 * (r + 1)) := by
        rw [hQ_def, Nat.div_div_eq_div_mul, mul_comm]
      rw [ite_eq_left h2Q, hQ2_eq] at hC2
      have hC_int : (C.card : ℤ) = (orderedFactorizationCount Q : ℤ) -
          orderedFactorizationCount ((N - r) / (2 * (r + 1))) := by omega
      push_cast
      rw [hB_card, hC_int]
    · have hne : N % (2 * (r + 1)) ≠ r := by omega
      rw [ite_eq_right hne, ite_eq_left hmod]
      have h2Q : ¬ 2 ∣ Q := by
        rintro ⟨k, hk⟩
        have hM : 2 * (r + 1) ∣ N - r := by
          refine ⟨k, ?_⟩
          have := Nat.mul_div_cancel' hr1
          rw [← hQ_def, hk] at this
          linarith
        exact hne (hdvd_M.mp hM)
      rw [ite_eq_right h2Q] at hC2
      have hC_int : (C.card : ℤ) = orderedFactorizationCount Q := by omega
      push_cast
      rw [hB_card, hC_int]
  · have hne1 : N % (2 * (r + 1)) ≠ r := fun h => hr1 (hdvd_r1.mpr (Or.inl h))
    have hne2 : N % (2 * (r + 1)) ≠ 2 * (r + 1) - 1 := fun h => hr1 (hdvd_r1.mpr (Or.inr h))
    rw [ite_eq_right hne1, ite_eq_right hne2]
    have hempty : {l | IsDoublePerfectOfOrder r N l ∧ ¬ IsTypeADoublePerfect r N l} = ∅ := by
      ext l
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hl
      rcases doublePerfect_typeA_or_typeB hr hN hl with hA | hB
      · exact hA
      · exfalso
        obtain ⟨b, c, _, _, _, _, hbprod, hbc_prod, _, _, _⟩ := hB
        rw [List.prod_append, hbprod] at hbc_prod
        have h' : 2 * ((r + 1) * c.prod) = 2 * (N - r) := by linarith
        exact hr1 ⟨c.prod, by omega⟩
    rw [hempty, Set.ncard_empty]
    rfl

/-- **Number of Type-B double-perfect partitions.** Let $f(n)$ be the number of ordered
factorizations of $n$ into factors greater than $1$. Let $r \ge 1$ and $N \ge 3r + 4$, that is,
$1 \le r \le \lfloor (N-4)/3 \rfloor$, and put $M = 2(r+1)$ and $c = f(M) - 1 - f(r+1)$. The
number $e_r(N)$ of Type-B double-perfect partitions of $N$ of order $r$, that is, of
double-perfect partitions of $N$ of order $r$ that are not of Type A, is
$c\,(f((N-r)/(r+1)) - f((N-r)/M))$ if $N \equiv r \pmod M$, $c\, f((N-r)/(r+1))$ if
$N \equiv -1 \pmod M$, and $0$ otherwise.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Theorem 6, display (27) (`integers-2025-A109-thm-6`). -/
public theorem typeBDoublePerfect_ncard (r N : ℕ) (hr : 1 ≤ r) (hN : 3 * r + 4 ≤ N) :
    ({l | IsDoublePerfectOfOrder r N l ∧ ¬ IsTypeADoublePerfect r N l}.ncard : ℤ) =
      if N % (2 * (r + 1)) = r then
        ((orderedFactorizationCount (2 * (r + 1)) : ℤ) - 1 - orderedFactorizationCount (r + 1)) *
          ((orderedFactorizationCount ((N - r) / (r + 1)) : ℤ) -
            orderedFactorizationCount ((N - r) / (2 * (r + 1))))
      else if N % (2 * (r + 1)) = 2 * (r + 1) - 1 then
        ((orderedFactorizationCount (2 * (r + 1)) : ℤ) - 1 - orderedFactorizationCount (r + 1)) *
          orderedFactorizationCount ((N - r) / (r + 1))
      else 0 :=
  typeBDoublePerfect_ncard_general r N hr (by omega)

/-- **Number of double-perfect partitions of higher order.** Let $f(m)$ be the number of ordered
factorizations of $m$ into factors greater than $1$. Let $r \ge 1$ and $N \ge 2(r+1)$
(equivalently $1 \le r \le \lfloor (N-2)/2 \rfloor$), put $M = 2(r+1)$, and let $u_r(N)$ be the
number of double-perfect partitions of $N$ of order $r$. Then $u_r(N)$ equals
$f(N-r) + (f(M) - 2f(r+1)) f((N-r)/(r+1)) - (f(M) - f(r+1)) f((N-r)/M)$ if $N \equiv r \pmod M$,
$f(N-r) + (f(M) - 2f(r+1)) f((N-r)/(r+1))$ if $N \equiv -1 \pmod M$, and $f(N-r)$ otherwise.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Theorem 7, display (28) (`integers-2025-A109-thm-7`). -/
public theorem doublePerfectOfOrder_ncard (r N : ℕ) (hr : 1 ≤ r)
    (hN : 2 * (r + 1) ≤ N) :
    ({l | IsDoublePerfectOfOrder r N l}.ncard : ℤ) =
      if N % (2 * (r + 1)) = r then
        (orderedFactorizationCount (N - r) : ℤ) +
          ((orderedFactorizationCount (2 * (r + 1)) : ℤ) - 2 * orderedFactorizationCount (r + 1)) *
            orderedFactorizationCount ((N - r) / (r + 1)) -
          ((orderedFactorizationCount (2 * (r + 1)) : ℤ) - orderedFactorizationCount (r + 1)) *
            orderedFactorizationCount ((N - r) / (2 * (r + 1)))
      else if N % (2 * (r + 1)) = 2 * (r + 1) - 1 then
        (orderedFactorizationCount (N - r) : ℤ) +
          ((orderedFactorizationCount (2 * (r + 1)) : ℤ) - 2 * orderedFactorizationCount (r + 1)) *
            orderedFactorizationCount ((N - r) / (r + 1))
      else orderedFactorizationCount (N - r) := by
  let A : Set (Multiset ℕ) := {l | IsTypeADoublePerfect r N l}
  let B : Set (Multiset ℕ) := {l | IsDoublePerfectOfOrder r N l ∧ ¬ IsTypeADoublePerfect r N l}
  have hunion : {l | IsDoublePerfectOfOrder r N l} = A ∪ B := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_union, A, B]
    constructor
    · intro hl
      by_cases hA : IsTypeADoublePerfect r N l
      · exact Or.inl hA
      · exact Or.inr ⟨hl, hA⟩
    · rintro (hA | ⟨hl, _⟩)
      · exact hA.1
      · exact hl
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro l hA hB
    exact hB.2 hA
  have hfin_all : {l : Multiset ℕ | IsDoublePerfectOfOrder r N l}.Finite := by
    have hsub : {l : Multiset ℕ | IsDoublePerfectOfOrder r N l} ⊆
        Set.range (Nat.Partition.parts : N.Partition → Multiset ℕ) := by
      intro l hl
      exact ⟨⟨l, fun ha => hl.1 _ ha, hl.2.1⟩, rfl⟩
    exact (Set.finite_range _).subset hsub
  have hfinA : A.Finite := hfin_all.subset fun _ hA => hA.1
  have hfinB : B.Finite := hfin_all.subset fun _ hB => hB.1
  rw [hunion, Set.ncard_union_eq hdisj hfinA hfinB]
  push_cast
  rw [typeADoublePerfect_ncard r N hr hN, typeBDoublePerfect_ncard_general r N hr hN]
  split_ifs <;> ring

end

end MetaMathlibExt
