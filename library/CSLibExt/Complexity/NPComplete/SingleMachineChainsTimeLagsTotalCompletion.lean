/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads
import CSLibExt.Complexity.NPComplete.ThreePartitionHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr

/-!
# SAT reduces to single-machine chains with constant time lags and total completion time

The reduction starts from 3-PARTITION with polynomially bounded numbers. Scale the items to
positive weights so that a set of items has weight `Q` exactly when it is a triple with the
target sum, and let `m` be the number of triples. The instance has the lag `Q`, one job for
each item, and one long chain: `m` jobs of length `1`, then `M` jobs of length `M`.

The long chain cannot reach its first job of length `M` before time `T = m * (Q + 1)`. The bound
allows `M - 1` more than the cost of `M` long jobs that start this early. A later start would
delay all `M` of them, and an item processed after the first of them would finish after time `M`.
So in a schedule within the bound the unit jobs run at the multiples of `Q + 1`, and the items
fill the `m` gaps of length `Q` between them. Conversely such a schedule meets the bound, because
`M - 1` is the number of unit jobs and items times `T`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion

open Finset BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open MinimumLatencyWeightedTrees.Loads (Balanced feasible_iff loadBefore quota weight weight_pos)
open ThreePartition (ThreePartitionInstance ThreePartitionFeasible threePartitionDec)

/-! ### Schedules of the long chain and the items -/

/-- The length of job `k` of the long chain: `m` unit jobs come before the jobs of length `M`. -/
private def len (m M k : ℕ) : ℕ := if k < m then 1 else M

/-- Starts `x` of the long chain and `y` of the items that respect the lag `Q`, keep the machine
free of overlaps, and meet the bound on the total completion time. -/
private def Timetable {n : ℕ} (m Q M : ℕ) (w : Fin n → ℕ) (x : ℕ → ℕ) (y : Fin n → ℕ) : Prop :=
  (∀ k, k + 1 < m + M → x k + len m M k + Q ≤ x (k + 1)) ∧
  (∀ i j, i ≠ j → y i + w i ≤ y j ∨ y j + w j ≤ y i) ∧
  (∀ j, ∀ k < m + M, y j + w j ≤ x k ∨ x k + len m M k ≤ y j) ∧
  ∑ k ∈ range (m + M), (x k + len m M k) + ∑ j, (y j + w j) ≤
    ∑ h ∈ range M, (m * (Q + 1) + h * (M + Q) + M) + (M - 1)

variable {n m Q M : ℕ} {w : Fin n → ℕ}

private theorem Timetable.balanced {x : ℕ → ℕ} {y : Fin n → ℕ} (h : Timetable m Q M w x y)
    (hM : 0 < M) (hw : ∀ j, 0 < w j) (hs : ∑ j, w j = m * Q) : Balanced m Q w := by
  obtain ⟨hx, hy, hf, hc⟩ := h
  have units (d k : ℕ) (h : k + d ≤ m) : x k + d * (Q + 1) ≤ x (k + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h₁ := ih (by omega)
      have h₂ := hx (k + d) (by omega)
      rw [len, ite_eq_left (by omega)] at h₂
      rw [Nat.succ_mul, ← Nat.add_assoc k d 1]
      omega
  have longs (d : ℕ) (h : d < M) : x m + d * (M + Q) ≤ x (m + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h₁ := ih (by omega)
      have h₂ := hx (m + d) (by omega)
      rw [len, ite_eq_right (by omega)] at h₂
      rw [Nat.succ_mul, ← Nat.add_assoc m d 1]
      omega
  -- The long jobs cost `M` times their first start plus a constant.
  have shift (t : ℕ) : ∑ d ∈ range M, (t + d * (M + Q) + M) =
      M * t + ∑ d ∈ range M, (d * (M + Q) + M) := by
    simp only [Nat.add_assoc, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have tail : M * x m + ∑ d ∈ range M, (d * (M + Q) + M) ≤
      ∑ k ∈ range (m + M), (x k + len m M k) := by
    rw [sum_range_add, ← shift]
    refine le_add_left (sum_le_sum fun d hd => ?_)
    have := longs d (mem_range.mp hd)
    simp only [len, Nat.not_lt.mpr (Nat.le_add_right m d), ite_false]
    omega
  rw [shift] at hc
  have first : x m = m * (Q + 1) := by
    refine le_antisymm ?_ ?_
    · by_contra! h
      have := Nat.mul_le_mul_left M (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
    · have := units m 0 (by omega)
      rw [Nat.zero_add] at this
      omega
  have grid (k : ℕ) (hk : k ≤ m) : x k = k * (Q + 1) := by
    have h₁ := units k 0 (by omega)
    have h₂ := units (m - k) k (by omega)
    have h₃ : k * (Q + 1) + (m - k) * (Q + 1) = m * (Q + 1) := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hk]
    rw [Nat.add_sub_cancel' hk, first] at h₂
    rw [Nat.zero_add] at h₁
    omega
  -- An item after the first long job would cost at least `M` on its own.
  have early (j : Fin n) : y j + w j ≤ m * (Q + 1) := by
    rcases hf j m (by omega) with h | h
    · rwa [first] at h
    · have one : y j + w j ≤ ∑ i, (y i + w i) :=
        single_le_sum (f := fun i => y i + w i) (fun _ _ => Nat.zero_le _) (mem_univ j)
      rw [first] at tail
      rw [len, ite_eq_right (lt_irrefl m)] at h
      omega
  let f (j : Fin n) : ℕ := y j / (Q + 1)
  have bin (j : Fin n) : f j < m := by
    have := early j
    have := hw j
    exact (Nat.div_lt_iff_lt_mul (Nat.add_one_pos Q)).mpr (by omega)
  -- The items of a gap are disjoint intervals between two consecutive jobs of the chain.
  have load (t : ℕ) (ht : t < m) : ∑ j, (if f j = t then w j else 0) ≤ Q := by
    have inside : ({j | f j = t} : Finset (Fin n)).biUnion (fun j => Ico (y j) (y j + w j)) ⊆
        Ico (t * (Q + 1) + 1) ((t + 1) * (Q + 1)) := by
      intro a ha
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_Ico] at ha ⊢
      obtain ⟨j, hj, h₁, h₂⟩ := ha
      have lo : t * (Q + 1) ≤ y j := hj ▸ Nat.div_mul_le_self _ _
      have hi : y j < (t + 1) * (Q + 1) :=
        (Nat.div_lt_iff_lt_mul (Nat.add_one_pos Q)).mp (Nat.lt_succ_of_le hj.le)
      have left := hf j t (by omega)
      have right := hf j (t + 1) (by omega)
      rw [grid t ht.le, len, ite_eq_left ht] at left
      rw [grid (t + 1) ht] at right
      have := hw j
      omega
    have size := card_le_card inside
    rw [card_biUnion] at size
    · simp only [Nat.card_Ico, Nat.add_sub_cancel_left, Nat.succ_mul] at size
      rw [← sum_filter]
      omega
    · intro i _ j _ hij
      refine disjoint_left.mpr fun a ha hb => ?_
      have := hy i j hij
      rw [mem_Ico] at ha hb
      omega
  have split (t : ℕ) : loadBefore w f t = ∑ s ∈ range t, ∑ j, if f j = s then w j else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by simp
  have full : ∀ s ∈ range m, ∑ j, (if f j = s then w j else 0) = Q := by
    refine (sum_eq_sum_iff_of_le fun s hs => load s (mem_range.mp hs)).mp ?_
    rw [← split, sum_const, card_range, smul_eq_mul, ← hs]
    exact sum_congr rfl fun j _ => ite_eq_left (bin j)
  refine ⟨hs, f, fun t ht => ?_⟩
  rw [split, sum_congr rfl fun s hs => full s (mem_range.mpr ((mem_range.mp hs).trans_le ht)),
    sum_const, card_range, smul_eq_mul]

private theorem exists_timetable (hw : ∀ j, 0 < w j)
    (hM : M = (m + n) * (m * (Q + 1)) + 1) (h : Balanced m Q w) :
    ∃ x y, Timetable m Q M w x y := by
  obtain ⟨hs, f, hf⟩ := h
  have load : ∀ t ≤ m, loadBefore w f t = t * Q := by
    rintro (_ | t) ht
    · simp [loadBefore]
    · exact hf t ht
  have bin (j : Fin n) : f j < m := by
    have := (sum_eq_sum_iff_of_le fun j _ => by split <;> omega).mp
      ((load m le_rfl).trans hs.symm) j (mem_univ j)
    by_contra h
    rw [ite_eq_right h] at this
    exact (hw j).ne this
  -- Process the items by gap, and within a gap by index.
  let pre (j : Fin n) : ℕ := ∑ a, if f a < f j ∨ f a = f j ∧ a.val < j.val then w a else 0
  have next (i : Fin n) (p : Fin n → Prop) [DecidablePred p]
      (h : ∀ a, f a < f i ∨ f a = f i ∧ a.val ≤ i.val → p a) :
      pre i + w i ≤ ∑ a, if p a then w a else 0 := by
    have e : pre i + w i = ∑ a, ((if f a < f i ∨ f a = f i ∧ a.val < i.val then w a else 0) +
        if a = i then w a else 0) := by
      rw [sum_add_distrib]
      simp [pre]
    rw [e]
    refine sum_le_sum fun a _ => ?_
    by_cases ha : a = i
    · subst ha
      simp [h a (Or.inr ⟨rfl, le_rfl⟩)]
    · rw [ite_eq_right ha, Nat.add_zero]
      split_ifs with h₁ h₂
      · exact le_rfl
      · exact absurd (h a (h₁.imp_right fun h => ⟨h.1, h.2.le⟩)) h₂
      · exact Nat.zero_le _
      · exact le_rfl
  have lower (j : Fin n) : f j * Q ≤ pre j := by
    rw [← load _ (bin j).le]
    exact sum_le_sum fun a _ => by split_ifs <;> omega
  have upper (j : Fin n) : pre j + w j ≤ (f j + 1) * Q := by
    rw [← load _ (bin j)]
    exact next j (fun a => f a < f j + 1) fun a h => by omega
  have ends (j : Fin n) : f j + 1 + pre j + w j ≤ (f j + 1) * (Q + 1) := by
    have := upper j
    rw [Nat.mul_succ]
    omega
  have within (j : Fin n) : (f j + 1) * (Q + 1) ≤ m * (Q + 1) := Nat.mul_le_mul_right _ (bin j)
  refine ⟨fun k => if k < m then k * (Q + 1) else m * (Q + 1) + (k - m) * (M + Q),
    fun j => f j + 1 + pre j, fun k hk => ?_, fun i j hij => ?_, fun j k hk => ?_, ?_⟩
  · dsimp only [len]
    rcases lt_trichotomy (k + 1) m with h | rfl | h
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h, Nat.succ_mul]
      omega
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (lt_irrefl _),
        Nat.succ_mul]
      omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        show k + 1 - m = k - m + 1 by omega, Nat.succ_mul]
      omega
  · have order : (f i < f j ∨ f i = f j ∧ i.val < j.val) ∨
        f j < f i ∨ f j = f i ∧ j.val < i.val := by
      have := Fin.val_ne_of_ne hij
      omega
    rcases order with h | h
    · have : pre i + w i ≤ pre j := next i _ fun a ha => by omega
      left
      dsimp only
      omega
    · have : pre j + w j ≤ pre i := next j _ fun a ha => by omega
      right
      dsimp only
      omega
  · dsimp only [len]
    have := ends j
    by_cases h : k ≤ f j
    · right
      rw [ite_eq_left (h.trans_lt (bin j)), ite_eq_left (h.trans_lt (bin j))]
      have := lower j
      have := Nat.mul_le_mul_right (Q + 1) h
      rw [Nat.mul_succ (f j)] at this
      omega
    · left
      have := within j
      have := Nat.mul_le_mul_right (Q + 1) (show f j + 1 ≤ k by omega)
      split_ifs <;> omega
  · have units : ∑ k ∈ range m, ((if k < m then k * (Q + 1) else m * (Q + 1) + (k - m) * (M + Q)) +
        len m M k) ≤ m * (m * (Q + 1)) := by
      refine (sum_le_card_nsmul _ _ (m * (Q + 1)) fun k hk => ?_).trans (by simp)
      have hk := mem_range.mp hk
      have := Nat.mul_le_mul_right (Q + 1) (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at this
      rw [len, ite_eq_left hk, ite_eq_left hk]
      omega
    have items : ∑ j, (f j + 1 + pre j + w j) ≤ n * (m * (Q + 1)) :=
      (sum_le_card_nsmul _ _ (m * (Q + 1)) fun j _ => (ends j).trans (within j)).trans (by simp)
    have longs : ∑ d ∈ range M, ((if m + d < m then (m + d) * (Q + 1)
        else m * (Q + 1) + (m + d - m) * (M + Q)) + len m M (m + d)) =
        ∑ d ∈ range M, (m * (Q + 1) + d * (M + Q) + M) :=
      sum_congr rfl fun d _ => by simp [len]
    have slack : M - 1 = m * (m * (Q + 1)) + n * (m * (Q + 1)) := by
      rw [hM, Nat.add_sub_cancel, Nat.add_mul]
    rw [sum_range_add, longs, slack]
    dsimp only
    omega

/-! ### The instance -/

/-- The number `M` of long jobs, which is also their length. -/
private def longLength (l : List ℕ) (b : ℕ) : ℕ :=
  (l.length / 3 + l.length) * (l.length / 3 * (quota l b + 1)) + 1

/-- The long chain and the items, with the lag `quota l b` and the bound of `Timetable`. -/
private def target (l : List ℕ) (b : ℕ) : SingleMachineChainsTimeLagsTotalCompletionInstance :=
  let m := l.length / 3
  let Q := quota l b
  let M := longLength l b
  ((List.replicate m 1 ++ List.replicate M M) :: l.map fun a => [1 + (l.length + 4) * a], Q,
    ((List.range M).map fun h => m * (Q + 1) + h * (M + Q) + M).sum + (M - 1))

private theorem target_iff (l : List ℕ) (b : ℕ) :
    SingleMachineChainsTimeLagsTotalCompletionFeasible (target l b) ↔
      ∃ x y, Timetable (l.length / 3) (quota l b) (longLength l b) (weight l) x y := by
  set m := l.length / 3
  set Q := quota l b
  set M := longLength l b
  have chains : (target l b).1.length = l.length + 1 := by simp [target]
  have long : chainLength (target l b) 0 = m + M := by simp [target, chainLength, m, M]
  have item (j : Fin l.length) : chainLength (target l b) (j + 1) = 1 := by
    simp [target, chainLength]
  have time (k : ℕ) (hk : k < m + M) : ptime (target l b) 0 k = len m M k := by
    unfold ptime len
    by_cases h : k < m
    · simp [target, List.getElem?_append, m, h]
    · simp [target, List.getElem?_append, m, h, M,
        show k - l.length / 3 < longLength l b by omega]
  have size (j : Fin l.length) : ptime (target l b) (j + 1) 0 = weight l j := by
    simp [target, ptime, weight]
  have cost (S : ℕ → ℕ → ℕ) : ∑ c ∈ range (target l b).1.length,
      ∑ k ∈ range (chainLength (target l b) c), (S c k + ptime (target l b) c k) =
      ∑ k ∈ range (m + M), (S 0 k + len m M k) +
        ∑ j : Fin l.length, (S (j + 1) 0 + weight l j) := by
    rw [chains, sum_range_succ', long, Finset.sum_range]
    refine (Nat.add_comm _ _).trans (congrArg₂ (· + ·) (sum_congr rfl fun k hk => ?_)
      (sum_congr rfl fun j _ => ?_))
    · rw [time k (mem_range.mp hk)]
    · rw [item, sum_range_one, size]
  have limit : (target l b).2.2 =
      ∑ h ∈ range M, (m * (Q + 1) + h * (M + Q) + M) + (M - 1) := rfl
  constructor
  · rintro ⟨S, hd, hl, hc⟩
    rw [cost, limit] at hc
    refine ⟨S 0, fun j => S (j + 1) 0, fun k hk => ?_, fun i j hij => ?_, fun j k hk => ?_, hc⟩
    · rw [← time k (by omega)]
      exact hl 0 (by omega) k (by rwa [long])
    · have := hd (i + 1) (by omega) 0 (by rw [item]; exact one_pos) (j + 1) (by omega) 0
        (by rw [item]; exact one_pos) (by simpa using Fin.val_ne_of_ne hij)
      rwa [size, size] at this
    · have := hd (j + 1) (by omega) 0 (by rw [item]; exact one_pos) 0 (by omega) k
        (by rwa [long]) (by simp)
      rwa [size, time k hk] at this
  · rintro ⟨x, y, hx, hy, hf, hc⟩
    have mono (k k' : ℕ) (h : k + 1 ≤ k') (hk : k' < m + M) : x k + len m M k ≤ x k' := by
      induction k', h using Nat.le_induction with
      | base => exact (Nat.le_add_right _ _).trans (hx k hk)
      | succ k' _ ih =>
        have := ih (by omega)
        have := hx k' hk
        omega
    let S : ℕ → ℕ → ℕ
      | 0, k => x k
      | j + 1, _ => if h : j < l.length then y ⟨j, h⟩ else 0
    have start (j : Fin l.length) : S (j + 1) 0 = y j := by simp [S]
    refine ⟨S, ?_, ?_, ?_⟩
    · intro c hc k hk c' hc' k' hk' hne
      rcases c with _ | i <;> rcases c' with _ | j
      · rw [long] at hk hk'
        rw [time k hk, time k' hk']
        rcases lt_trichotomy k k' with h | rfl | h
        · exact Or.inl (mono k k' h hk')
        · exact absurd rfl hne
        · exact Or.inr (mono k' k h hk)
      · obtain ⟨j, rfl⟩ : ∃ a : Fin l.length, a.val = j := ⟨⟨j, by omega⟩, rfl⟩
        rw [item, Nat.lt_one_iff] at hk'
        rw [long] at hk
        subst hk'
        rw [time k hk, size, start]
        exact (hf j k hk).symm
      · obtain ⟨i, rfl⟩ : ∃ a : Fin l.length, a.val = i := ⟨⟨i, by omega⟩, rfl⟩
        rw [item, Nat.lt_one_iff] at hk
        rw [long] at hk'
        subst hk
        rw [time k' hk', size, start]
        exact hf i k' hk'
      · obtain ⟨i, rfl⟩ : ∃ a : Fin l.length, a.val = i := ⟨⟨i, by omega⟩, rfl⟩
        obtain ⟨j, rfl⟩ : ∃ a : Fin l.length, a.val = j := ⟨⟨j, by omega⟩, rfl⟩
        rw [item, Nat.lt_one_iff] at hk hk'
        subst hk hk'
        rw [size, size, start, start]
        exact hy i j fun h => hne (by rw [h])
    · intro c hc k hk
      rcases c with _ | j
      · rw [long] at hk
        rw [time k (by omega)]
        exact hx k hk
      · obtain ⟨j, rfl⟩ : ∃ a : Fin l.length, a.val = j := ⟨⟨j, by omega⟩, rfl⟩
        rw [item] at hk
        omega
    · rw [cost, limit]
      simp only [start]
      exact hc

/-- The target instance if the number of items is a multiple of three and their weights add up
to one quota per triple, and otherwise a malformed instance. -/
private def instanceOf (p : ThreePartitionInstance) :
    SingleMachineChainsTimeLagsTotalCompletionInstance :=
  if p.1.length % 3 = 0 ∧
      (p.1.map fun a => 1 + (p.1.length + 4) * a).sum = p.1.length / 3 * quota p.1 p.2 then
    target p.1 p.2
  else ([[]], 0, 0)

private theorem instanceOf_iff (p : ThreePartitionInstance) :
    WellFormed (instanceOf p) ∧ SingleMachineChainsTimeLagsTotalCompletionFeasible (instanceOf p) ↔
      ThreePartition.WellFormed p ∧ ThreePartitionFeasible p := by
  obtain ⟨l, b⟩ := p
  have total : (l.map fun a => 1 + (l.length + 4) * a).sum = ∑ j, weight l j := by
    rw [← Fin.sum_univ_fun_getElem]
    exact sum_congr rfl fun j _ => by simp [weight]
  rw [feasible_iff, instanceOf]
  dsimp only
  rw [total]
  split_ifs with h
  · have wf : WellFormed (target l b) := by
      simp [WellFormed, target, longLength]
    rw [and_iff_right wf, and_iff_right (show ThreePartition.WellFormed (l, b) from h.1),
      target_iff]
    exact ⟨fun ⟨x, y, ht⟩ => ht.balanced (Nat.succ_pos _) (weight_pos l) h.2,
      exists_timetable (weight_pos l) rfl⟩
  · constructor
    · rintro ⟨hw, -⟩
      exact absurd rfl (hw [] (by simp))
    · rintro ⟨hw, hs, -⟩
      exact absurd ⟨hw, hs⟩ h

/-! ### The reduction -/

/-- The 3-PARTITION instance that a bit string encodes, with a no-instance as the default. -/
private def read (y : List Bool) : ThreePartitionInstance := (bitDecode y).elim ([0], 0) id

open PolyRaw (const fst snd) in
private theorem poly_instanceOf {g : List Bool → ThreePartitionInstance} (hg : PolyRaw g)
    (q : Polynomial ℕ) (hq : ∀ x, (g x).2 ≤ q.eval x.length) :
    PolyRaw fun x => instanceOf (g x) := by
  have l : PolyRaw fun x => (g x).1 := hg.comp fst
  have n : PolyRaw fun x => (g x).1.length := l.comp .length
  have m : PolyRaw fun x => (g x).1.length / 3 := n.natDiv (const 3)
  have scale : PolyRaw fun x => (g x).1.length + 4 := n.natAdd (const 4)
  have Q : PolyRaw fun x => quota (g x).1 (g x).2 :=
    (const 3).natAdd (scale.natMul (hg.comp snd))
  have T : PolyRaw fun x => (g x).1.length / 3 * (quota (g x).1 (g x).2 + 1) :=
    m.natMul (Q.natAdd (const 1))
  have M : PolyRaw fun x => longLength (g x).1 (g x).2 :=
    ((m.natAdd n).natMul T).natAdd (const 1)
  -- The jobs are listed one by one, so their number must be polynomial in the input length.
  obtain ⟨r, hr⟩ := l.length_bound
  have hn (x : List Bool) : (g x).1.length ≤ r.eval (bitEncode x).length :=
    (PolyRaw.length_le_encode_list _).trans (hr x)
  have hm (x : List Bool) : (g x).1.length / 3 ≤ r.eval (bitEncode x).length :=
    (Nat.div_le_self _ _).trans (hn x)
  have hb (x : List Bool) : (g x).2 ≤ q.eval (bitEncode x).length :=
    (hq x).trans (TM2Composition.eval_mono q (PolyRaw.length_le_encode_list x))
  have indices : PolyRaw fun x => List.range (longLength (g x).1 (g x).2) := by
    refine M.range ((r + r) * (r * (3 + (r + 4) * q + 1)) + 1) fun x => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    unfold longLength quota
    gcongr
    exacts [hm x, hn x, hm x, hn x, hb x]
  have units : PolyRaw fun x => List.replicate ((g x).1.length / 3) 1 :=
    (PolyRaw.listMap (f := fun _ _ => 1) (m.range r hm) (const 1)).congr fun x => by simp
  have longs : PolyRaw fun x =>
      List.replicate (longLength (g x).1 (g x).2) (longLength (g x).1 (g x).2) :=
    (PolyRaw.listMap (f := fun x _ => longLength (g x).1 (g x).2) indices (fst.comp M)).congr
      fun x => by simp
  have weights : PolyRaw fun p : List Bool × ℕ => 1 + ((g p.1).1.length + 4) * p.2 :=
    (const 1).natAdd ((fst.comp scale).natMul snd)
  have items := PolyRaw.listMap (f := fun x a => [1 + ((g x).1.length + 4) * a]) l
    weights.singleton
  have total := (PolyRaw.listMap (f := fun x a => 1 + ((g x).1.length + 4) * a) l weights).comp
    PolyRaw.sum
  have bound := ((PolyRaw.listMap (f := fun x h => (g x).1.length / 3 *
      (quota (g x).1 (g x).2 + 1) + h * (longLength (g x).1 (g x).2 + quota (g x).1 (g x).2) +
        longLength (g x).1 (g x).2) indices
    (((fst.comp T).natAdd (snd.natMul (fst.comp (M.natAdd Q)))).natAdd (fst.comp M))).comp
      PolyRaw.sum).natAdd (M.natSub (const 1))
  have test := PolyRaw.decide_and (((n.pair (const 3)).comp BinaryNatArith.natMod_raw).decide_eq
    (const 0)) (total.decide_eq (m.natMul Q))
  exact PolyRaw.ite_comp test (((units.append longs).cons items).pair (Q.pair bound))
    (const ([[]], 0, 0))

/-- **SAT reduces to SINGLE-MACHINE CHAINS WITH CONSTANT TIME LAGS AND TOTAL COMPLETION TIME.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust (1999); Brucker and Knust (classification
tables). -/
public theorem satDec_polyManyOneRed_singleMachineChainsTimeLagsTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec singleMachineChainsTimeLagsTotalCompletionDec := by
  obtain ⟨f, hf, he, q, hq⟩ := ThreePartition.satDec_polyManyOneRed_threePartition_bounded
  have parse : PolyRaw fun x => read (f x) := by
    apply PolyRaw.of_bits
    exact hf.comp (PolyRaw.decodeElim (g := id)
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)
      (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat)
        FrameLoop.polyDecodable_nat) PolyRaw.id (([0], 0) : ThreePartitionInstance))
  have small (x : List Bool) : (read (f x)).2 ≤ q.eval x.length := by
    unfold read
    cases h : bitDecode (α := ThreePartitionInstance) (f x) with
    | none => exact Nat.zero_le _
    | some i => exact (hq x i h).2
  refine ⟨fun x => bitEncode (instanceOf (read (f x))),
    (poly_instanceOf parse q small).isPolyTime.comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [he, Bool.eq_iff_iff, threePartitionDec, singleMachineChainsTimeLagsTotalCompletionDec,
    bitDecode_bitEncode]
  simp only [decide_eq_true_eq, instanceOf_iff]
  unfold read
  cases bitDecode (α := ThreePartitionInstance) (f x) with
  | none => simp [ThreePartition.WellFormed]
  | some i => simp

end MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion
