/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.OpenAddressing
public import CSLibExt.Algorithms.Lean.DataStructures.OpenAddressing.ProbeBound
public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.List.TakeWhile

@[expose] public section

namespace Cslib.Algorithms.Lean.OpenAddressing

/-- Lookup with the query's probe order replaced by `order`, charging one unit per inspected
slot, including the stopping slot, with the canonical budget of `m` probes. The cost is the
prefix of probes holding other keys plus one, capped at `m`. Slot zero extends short lists;
this extension is never used on a permutation of all `m` slots. -/
def lookupWithProbeOrder {K V : Type*} [DecidableEq K] {m : ℕ}
    {probe : K → ℕ → Fin m} (table : OpenAddressing K V m probe) (key : K)
    (hm : 0 < m) (order : List (Fin m)) : TimeM ℕ (Option V) :=
  let probe' : K → ℕ → Fin m := fun k i =>
    if k = key then order[i]?.getD ⟨0, hm⟩ else probe k i
  let table' : OpenAddressing K V m probe' := ⟨table.slots⟩
  ⟨lookup table' key,
    min m (((List.range m).takeWhile (fun i =>
      match table'.slots.get (probe' key i) with
      | none => false
      | some (k, _) => decide (k ≠ key))).length + 1)⟩

open Finset

/-- A slot holds another key exactly when it is occupied, for a key stored nowhere. -/
private lemma occupied_eq {K V : Type*} [DecidableEq K] {m : ℕ} {probe : K → ℕ → Fin m}
    (table : OpenAddressing K V m probe) (key : K)
    (habsent : ∀ value : V, ¬Stored table key value) (j : Fin m) :
    (match table.slots.get j with
      | none => false
      | some (k, _) => decide (k ≠ key)) = (table.slots.get j).isSome := by
  rcases h : table.slots.get j with _ | ⟨k, v⟩
  · rfl
  · have hk : k ≠ key := by
      rintro rfl
      exact habsent v ⟨j, h⟩
    simp [hk]

/-- The probe count of the modified lookup, written with the occupancy test. -/
private lemma time_eq {K V : Type*} [DecidableEq K] {m : ℕ} {probe : K → ℕ → Fin m}
    (table : OpenAddressing K V m probe) (key : K) (hm : 0 < m)
    (habsent : ∀ value : V, ¬Stored table key value) (order : List (Fin m)) :
    (lookupWithProbeOrder table key hm order).time =
      min m (((List.range m).takeWhile fun i =>
        (table.slots.get (order[i]?.getD ⟨0, hm⟩)).isSome).length + 1) := by
  simp only [lookupWithProbeOrder, ↓reduceIte]
  congr 4
  funext i
  exact occupied_eq table key habsent _

/-- Capping the length of the longest run of successes, plus one, by `m` gives at most the
number of `k < m` whose first `k` trials all succeed. -/
private lemma min_takeWhile_le (p : ℕ → Bool) (m : ℕ) :
    min m (((List.range m).takeWhile p).length + 1) ≤
      ((range m).filter fun k => ∀ i < k, p i = true).card := by
  set L := ((List.range m).takeWhile p).length with hLdef
  have hpre := List.takeWhile_prefix (l := List.range m) p
  have hL : ∀ i < L, p i = true := by
    intro i hi
    have hmem := List.getElem_mem hi
    rw [hpre.getElem hi, List.getElem_range] at hmem
    exact List.mem_takeWhile_imp hmem
  calc min m (L + 1) = (range (min m (L + 1))).card := (card_range _).symm
    _ ≤ _ := by
        refine card_le_card fun k hk => ?_
        rw [mem_range] at hk
        rw [mem_filter, mem_range]
        exact ⟨by omega, fun i hi => hL i (by omega)⟩

/-- **Expected probes in an unsuccessful open-addressing search.** For a fixed table with
`m > 0` slots, exactly `n < m` occupied slots, and an absent query key, choose the query's probe
order uniformly from all permutations of the slots, independently of the fixed contents.
Counting every inspected slot, including the first empty slot, the expected probe count is
at most `1 / (1 - α)`, where `α = n / m`. When `n = 0`, every sampled lookup takes one probe.
The expectation is valued in `ℝ≥0∞`; the finite real upper bound is embedded by `ENNReal.ofReal`.

Sources: Northeastern CS5800, *Open Addressing (CLRS 4th ed., §11.4)*, §2.4, Theorem 1,
<https://www.ccs.neu.edu/home/vip/teach/Algorithms/7_hash_RBtree_simpleDS/open_addressing/open_addressing_notes.pdf>;
MIT 6.006, Fall 2011, Lecture 10, *Open Addressing*, uniform hashing assumption and proof,
<https://ocw.mit.edu/courses/6-006-introduction-to-algorithms-fall-2011/resources/mit6_006f11_lec10/>.
The probe-prefix estimate is `first_k_probes_bound`; the geometric-series identity is
`hasSum_geometric_of_abs_lt_one`. -/
theorem expected_probes_unsuccessful_search_le {K V : Type*} [DecidableEq K]
    {m : ℕ} {probe : K → ℕ → Fin m} (table : OpenAddressing K V m probe)
    (key : K) (n : ℕ) (hm : 0 < m)
    (hn : (Finset.univ.filter (fun j : Fin m => (table.slots.get j).isSome)).card = n)
    (hnm : n < m) (habsent : ∀ value : V, ¬Stored table key value) :
    TimeM.expectedTime (lookupWithProbeOrder table key hm)
        (TimeM.uniformPermutation (List.finRange m)) ≤
      ENNReal.ofReal (1 / (1 - (n : ℝ) / (m : ℝ))) ∧
    (n = 0 → ∀ order ∈ (TimeM.uniformPermutation (List.finRange m)).support,
      (lookupWithProbeOrder table key hm order).time = 1) := by
  set S := univ.filter (fun j : Fin m => (table.slots.get j).isSome) with hS
  have hN : (List.finRange m).length = m := List.length_finRange
  let e : Equiv.Perm (Fin (List.finRange m).length) ≃ Equiv.Perm (Fin m) :=
    (finCongr hN).permCongr
  -- the probe order sampled by the permutation `e.symm τ` probes `τ 0, τ 1, …`
  have hord : ∀ (τ : Equiv.Perm (Fin m)) (i : ℕ) (hi : i < m),
      (List.ofFn (fun p => (List.finRange m).get (e.symm τ p)))[i]?.getD ⟨0, hm⟩ =
        τ ⟨i, hi⟩ := by
    intro τ i hi
    rw [List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true (by rw [hN]; exact hi)),
      Option.getD_some]
    apply Fin.ext
    simp [e, Equiv.permCongr_apply]
  have htime : ∀ τ : Equiv.Perm (Fin m),
      (lookupWithProbeOrder table key hm
          (List.ofFn fun p => (List.finRange m).get (e.symm τ p))).time ≤
        ((range m).filter fun k => ∀ i : Fin m, (i : ℕ) < k → τ i ∈ S).card := by
    intro τ
    rw [time_eq table key hm habsent]
    refine (min_takeWhile_le _ m).trans (card_le_card fun k hk => ?_)
    rw [mem_filter] at hk ⊢
    refine ⟨hk.1, fun i hi => ?_⟩
    have h := hk.2 i hi
    rw [hord τ i i.isLt] at h
    simpa [hS] using h
  have hswap : ∑ τ : Equiv.Perm (Fin m),
      (((range m).filter fun k => ∀ i : Fin m, (i : ℕ) < k → τ i ∈ S).card : ℝ) =
      ∑ k ∈ range m,
        ((univ.filter fun τ : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k → τ i ∈ S).card :
          ℝ) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact sum_comm
  have hsum : ∑ σ : Equiv.Perm (Fin (List.finRange m).length),
      ((lookupWithProbeOrder table key hm
        (List.ofFn fun p => (List.finRange m).get (σ p))).time : ℝ) ≤
      ∑ k ∈ range m, (Nat.factorial m : ℝ) * ((n : ℝ) / m) ^ k := by
    rw [← e.symm.sum_comp]
    calc _ ≤ ∑ τ : Equiv.Perm (Fin m),
          (((range m).filter fun k => ∀ i : Fin m, (i : ℕ) < k → τ i ∈ S).card : ℝ) :=
          sum_le_sum fun τ _ => by exact_mod_cast htime τ
      _ = _ := hswap
      _ ≤ _ := sum_le_sum fun k _ => by
          rw [← hn]
          exact first_k_probes_bound S hm k
  have hfin : TimeM.expectedTime (lookupWithProbeOrder table key hm)
      (TimeM.uniformPermutation (List.finRange m)) ≠ ⊤ := by
    rw [TimeM.expectedTime_uniformPermutation]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast Nat.factorial_ne_zero _))
      (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.natCast_ne_top _)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hα0 : 0 ≤ (n : ℝ) / m := by positivity
  have hα1 : (n : ℝ) / m < 1 := by
    rw [div_lt_one hm']
    exact_mod_cast hnm
  refine ⟨?_, fun hn0 order _ => ?_⟩
  · rw [ENNReal.le_ofReal_iff_toReal_le hfin (by rw [one_div]; exact inv_nonneg.2 (by linarith)),
      TimeM.expectedTime_uniformPermutation_toReal]
    have hfact : (Nat.factorial (List.finRange m).length : ℝ) = Nat.factorial m := by rw [hN]
    rw [hfact]
    have hf0 : (0 : ℝ) < Nat.factorial m := by exact_mod_cast Nat.factorial_pos m
    calc (Nat.factorial m : ℝ)⁻¹ * _ ≤ (Nat.factorial m : ℝ)⁻¹ *
          ∑ k ∈ range m, (Nat.factorial m : ℝ) * ((n : ℝ) / m) ^ k :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hf0.le)
      _ = ∑ k ∈ range m, ((n : ℝ) / m) ^ k := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [← mul_assoc, inv_mul_cancel₀ hf0.ne', one_mul]
      _ ≤ (1 - (n : ℝ) / m)⁻¹ :=
          sum_le_hasSum (range m) (fun i _ => pow_nonneg hα0 i)
            (hasSum_geometric_of_lt_one hα0 hα1)
      _ = _ := (one_div _).symm
  · have hS0 : S = ∅ := card_eq_zero.1 (by rw [hn, hn0])
    have hempty : ∀ j, (table.slots.get j).isSome = false := fun j => by
      have hj : j ∉ S := by
        rw [hS0]
        exact notMem_empty j
      simpa [hS] using hj
    rw [time_eq table key hm habsent]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [List.range_succ_eq_map, List.takeWhile_cons_of_neg (by simp [hempty])]
    simp

end Cslib.Algorithms.Lean.OpenAddressing
