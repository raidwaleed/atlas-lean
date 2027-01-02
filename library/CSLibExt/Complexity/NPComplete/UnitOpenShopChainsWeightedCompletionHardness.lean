/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletionDefs
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Hardness
import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletionHardness.Batch
import CSLibExt.Complexity.NPComplete.UnitChainPacking.Encoder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to the two-machine unit open shop with chains and weighted completion time

`satDec_polyManyOneRed_unitOpenShopChainsWeightedCompletion` reduces SAT to OPEN SHOP
`O2|p_ij=1;chains|Σw_iC_i`, the problem of `UnitOpenShopChainsWeightedCompletionDefs`.

The instances are the weighted chains of `UnitChainPacking`, written by its encoder from the output
of the reduction to 3-COLORING, with twice the cost limit of the slots. A placement of the jobs in
slots with two places gives an open shop in which the two jobs of a slot exchange the machines; this
is the direction already used for the shop without waiting. Conversely, all weights are close to a
large baseline, so an open-shop schedule within the limit has the least possible total completion
time. Then neither machine has idle time below the horizon, the two operations of every job are
adjacent, and the jobs run in pairs, each of which fills one slot. This formalization makes no claim
of independence or priority.

Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletionMemNP`.

Source:
V. G. Timkovsky, "Identical parallel machines vs. unit-time shops and preemptions vs. chains in
scheduling complexity", European Journal of Operational Research 149 (2003), 355-376,
doi:10.1016/S0377-2217(02)00767-1;
P. Brucker and S. Knust, *Complexity results for scheduling problems*, online classification,
class `o_nop` (open-shop problems without preemption), Universität Osnabrück (last update 2006).
Neither was read for this proof.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletion

open UnitChainPacking
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open UnitFlowShopPrecedenceMakespan (Prec)
open Finset

/-! ### Schedules with the least total completion time -/

-- One job at a time on a machine: the completion times have the least total when the machine has no
-- idle time.
private theorem machine_min {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f) :
    fullCost 1 n ≤ ∑ j, (f j + 1) ∧
      (∑ j, (f j + 1) ≤ fullCost 1 n → (∀ t < n, ∃ j, f j = t) ∧ ∀ j, f j < n) := by
  have hu : Fits 1 f := fun t => card_le_one.mpr fun i hi j hj =>
    hf ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have hn : Fintype.card (Fin n) = 1 * n := by simp
  refine ⟨le_of_not_gt fun h => h.ne (hu.saturated hn h.le).2.2, fun h => ?_⟩
  obtain ⟨hs, hl, -⟩ := hu.saturated hn h
  refine ⟨fun t ht => ?_, hl⟩
  obtain ⟨j, hj⟩ := card_pos.mp ((hs t ht).symm ▸ Nat.one_pos)
  exact ⟨j, (mem_filter.mp hj).2⟩

-- If both machines have no idle time and the two operations of each job are adjacent, the jobs run
-- in pairs that exchange the machines.
private theorem aligned {n : ℕ} {f g : Fin n → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hF : (∀ t < n, ∃ j, f j = t) ∧ ∀ j, f j < n)
    (hG : (∀ t < n, ∃ j, g j = t) ∧ ∀ j, g j < n)
    (hadj : ∀ j, f j + 1 = g j ∨ g j + 1 = f j) (j : Fin n) :
    max (f j) (g j) + 1 = 2 * (f j / 2 + 1) := by
  have h1 (t : ℕ) (ht : 2 * t < n) :
      (∀ j, f j = 2 * t → g j = 2 * t + 1) ∧ ∀ j, g j = 2 * t → f j = 2 * t + 1 := by
    induction t with
    | zero => constructor <;> intro j hj <;> have := hadj j <;> omega
    | succ t ih =>
      obtain ⟨a, b⟩ := ih (by omega)
      constructor
      · intro j hj
        obtain ⟨k, hk⟩ := hF.1 (2 * t) (by omega)
        have hkg := a k hk
        have hne : g k ≠ g j := fun h => (show f k ≠ f j by omega) (congrArg f (hg h))
        have := hadj j; omega
      · intro j hj
        obtain ⟨k, hk⟩ := hG.1 (2 * t) (by omega)
        have hkf := b k hk
        have hne : f k ≠ f j := fun h => (show g k ≠ g j by omega) (congrArg g (hf h))
        have := hadj j; omega
  have := hF.2 j
  have := hG.2 j
  have hu := (h1 (f j / 2) (by omega)).1 j
  have hv := (h1 (g j / 2) (by omega)).2 j
  have := hadj j
  omega

-- With `2 * T` jobs, a total completion time of at most twice that of `T` full slots leaves no
-- choice but to run the jobs in pairs.
private theorem paired {n T : ℕ} {A : List (ℕ × ℕ)} {σ : Fin 2 → Fin n → ℕ}
    (hn : n = 2 * T) (hs : IsUnitOpenShopSchedule 2 n A σ)
    (hc : ∑ j, (max (σ 0 j) (σ 1 j) + 1) ≤ 2 * fullCost 2 T) (j : Fin n) :
    max (σ 0 j) (σ 1 j) + 1 = 2 * (σ 0 j / 2 + 1) := by
  obtain ⟨h0, h0eq⟩ := machine_min (hs.1 0)
  obtain ⟨h1, h1eq⟩ := machine_min (hs.1 1)
  have hle (j : Fin n) (_ : j ∈ univ) :
      (σ 0 j + 1) + (σ 1 j + 1) + 1 ≤ 2 * (max (σ 0 j) (σ 1 j) + 1) := by
    have : σ 0 j ≠ σ 1 j := fun e => Fin.zero_ne_one (hs.2.1 j e)
    omega
  have hsplit : ∑ j, ((σ 0 j + 1) + (σ 1 j + 1) + 1) =
      ∑ j, (σ 0 j + 1) + ∑ j, (σ 1 j + 1) + n := by
    rw [sum_add_distrib, sum_add_distrib]; simp
  have hsum := sum_le_sum hle
  rw [hsplit, ← mul_sum] at hsum
  have hful (T : ℕ) : 2 * fullCost 1 (2 * T) + 2 * T = 2 * (2 * fullCost 2 T) := by
    unfold fullCost
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ]
      omega
  have hful := hful T
  rw [← hn] at hful
  have hh := (sum_eq_sum_iff_of_le hle).mp (by rw [hsplit, ← mul_sum]; omega)
  refine aligned (hs.1 0) (hs.1 1) (h0eq (by omega)) (h1eq (by omega)) (fun k => ?_) j
  have := hh k (mem_univ _)
  omega

/-! ### The chains of a packing instance -/

private theorem prize_le_deviation (P : ℕ) : 2 * (P * prize P P) ≤ deviation P := by
  have hb : P * (P + 1) ^ 3 ≤ budget P P := by
    unfold budget
    calc P * (P + 1) ^ 3 = ∑ _i ∈ range P, (P + 1) ^ 3 := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.le_add_right _ _
  have hp : P * prize P P ≤ 2 * (P * (P + 1) ^ 3) := by
    unfold prize
    have : (P + 1) ^ 2 ≤ (P + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  unfold deviation penalty
  omega

-- With heavy baseline weights, a cost of at most twice the slot limit bounds the total of the
-- completion times by twice the full cost of the slots.
private theorem total_le {n P B U : ℕ} {a : Fin n → ℕ} {g : ℕ → ℕ} {x : Fin n → ℕ → ℕ}
    (ha : ∀ j, 0 < a j) (hg : Steps (guardSize P B) g) (hx : ∀ j, Steps (a j) (x j)) (hu : 0 < U)
    (hc : tally P B (baseline P U (∑ j, (a j - 1))) a g x (fun w t => w * (t + 1)) ≤
      2 * threshold P U (∑ j, (a j - 1))) :
    tally P B (baseline P U (∑ j, (a j - 1))) a g x (fun _ t => t + 1) ≤ 2 * U := by
  set L := ∑ j, (a j - 1) with hL
  set W := baseline P U L with hW
  set S := tally P B W a g x (fun _ t => t + 1) with hS
  by_contra! hlt
  have he := tally_cost hg hx ha (deviation_lt_baseline P U L)
  have hth := threshold_add hu P L
  rw [← hW, ← hS] at he
  rw [← hW] at hth
  have hd := prize_le_deviation P
  have hspan : L ≤ ∑ j, (x j (a j - 1) - x j 0) := sum_le_sum fun j _ => by
    have := (hx j).distance (Nat.zero_le (a j - 1)) (by have := ha j; omega)
    omega
  have hspan' := Nat.mul_le_mul_left (penalty P) hspan
  have hr : reward P B g ≤ P * prize P P * S := by
    unfold reward
    calc ∑ i ∈ range P, (after B g i - before B g i) * prize P i
        ≤ ∑ _i ∈ range P, S * prize P P := by
          apply sum_le_sum
          intro i hi
          have hi := mem_range.mp hi
          apply Nat.mul_le_mul
          · have h1 := single_le_sum (s := range (guardSize P B)) (f := fun k => g k + 1)
              (fun _ _ => Nat.zero_le _) (mem_range.mpr (mark_lt B hi))
            have h2 : ∑ k ∈ range (guardSize P B), (g k + 1) ≤ S := Nat.le_add_right _ _
            have h1 : g (mark B i + 1) + 1 ≤ _ := h1
            unfold after
            omega
          · unfold prize
            exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring
  set q := P * prize P P
  have hWe : W = deviation P * (U + 1) + penalty P * L + 1 := rfl
  have hWq : 2 * q * (U + 1) + penalty P * L + 1 ≤ W := by
    rw [hWe]; have := Nat.mul_le_mul_right (U + 1) hd; omega
  have hq : q ≤ W := by nlinarith
  obtain ⟨V, hV⟩ := Nat.exists_eq_add_of_le hq
  have hVS := Nat.mul_le_mul_left V (show 2 * U + 1 ≤ S from hlt)
  rw [hV] at he hth hWq hc
  nlinarith

-- An open-shop schedule within twice the slot limit runs the jobs in pairs, one pair in each slot.
private theorem feasible_iff {P b : ℕ} {as : List ℕ} (hn : as.length = 4 * (P + 1))
    (hs : as.sum = (P + 1) * b) :
    UnitOpenShopChainsWeightedCompletionFeasible
        (packedWeights P b as, packedArcs P b as, 2 * limit P (target P b)) ↔
      Schedulable 2 (packedWeights P b as) (packedArcs P b as) (limit P (target P b)) := by
  constructor
  · rintro ⟨σ, hσ, hc⟩
    change ∑ j, (packedWeights P b as).get j * (max (σ 0 j) (σ 1 j) + 1) ≤
      2 * limit P (target P b) at hc
    change IsUnitOpenShopSchedule 2 (packedWeights P b as).length (packedArcs P b as) σ at hσ
    let a := fun i : Fin as.length => size P (as.get i)
    have hf : as.map (size P) = List.ofFn a := by
      change _ = List.ofFn (size P ∘ as.get)
      rw [← List.map_ofFn, List.ofFn_get]
    have ha (j) : 0 < a j := (Nat.zero_le _).trans_lt (size_gt P (as.get j))
    have hb : 3 ≤ target P b := target_ge _ _
    have ht : ∑ j, a j = (P + 1) * target P b := total_size hn hs
    have hL := spanTotal_eq hn ha ht
    have hlen : (packedWeights P b as).length = 2 * horizon P (target P b) := by
      unfold packedWeights; rw [hf]; exact population hb ht _
    have hw : Valid (packedWeights P b as) (bits P (target P b) (as.map (size P))) :=
      valid_bits _ _ _ _
    let F := fun f : ℕ → ℕ → ℕ => ∑ j, f ((packedWeights P b as).get j) (max (σ 0 j) (σ 1 j))
    have hreal : Realizes (packedWeights P b as) (bits P (target P b) (as.map (size P))) F := by
      refine hw.realizes_iff.mpr ⟨fun j => max (σ 0 j) (σ 1 j), fun i j hij => ?_, fun _ => rfl⟩
      have h0 := hσ.2.2 i j hij 0 0
      have h1 := hσ.2.2 i j hij 1 0
      change max (σ 0 i) (σ 1 i) < max (σ 0 j) (σ 1 j)
      omega
    unfold packedWeights at hreal
    rw [hf] at hreal
    obtain ⟨g, x, hg, hx, he⟩ := (realizes_chains a).mp hreal
    have hpos : 0 < fullCost 2 (horizon P (target P b)) :=
      Nat.mul_pos (by decide) (sum_pos (fun _ _ => Nat.succ_pos _)
        ⟨0, mem_range.mpr (by unfold horizon guardSize; omega)⟩)
    have htot := total_le ha hg hx hpos (by
      rw [← hL]; exact (he fun w t => w * (t + 1)).symm.trans_le hc)
    rw [← hL] at htot
    have hsum : ∑ j, (max (σ 0 j) (σ 1 j) + 1) ≤ _ := (he fun _ t => t + 1).trans_le htot
    have hp := paired hlen hσ hsum
    refine ⟨fun j => σ 0 j / 2, fun t => ?_, fun i j hij => ?_, ?_⟩
    · calc (univ.filter fun j => σ 0 j / 2 = t).card
          ≤ (Ico (2 * t) (2 * t + 2)).card := card_le_card_of_injOn (σ 0) (fun j hj => by
            have := (mem_filter.mp hj).2
            simp only [coe_Ico, Set.mem_Ico]; omega) (hσ.1 0).injOn
        _ = 2 := by simp
    · have h0 := hσ.2.2 i j hij 0 0
      have h1 := hσ.2.2 i j hij 1 0
      have := hp i
      dsimp only
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
      refine le_trans (le_of_eq ?_) hc
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [hp j]; ring
  · intro h
    obtain ⟨σ, hσ, _, hc⟩ :=
      (O2UnitChainsNoWaitWeightedCompletion.feasible_iff_slots _ _ _).mpr h
    exact ⟨σ, hσ, hc⟩

/-! ### The reduction -/

open MPMParallelTwoMachinesUnitChainsWeightedCompletion (reduceCol_good)
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal (colorItems)
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp

private theorem wellFormed_chainInstance (d n : ℕ) (es : List (ℕ × ℕ)) :
    TwoProcessorUnitFlowShopChainsTardiness.WellFormed (chainInstance d n es) :=
  have h := packed_chains (cuts n es.length) (quota n es.length) (colorItems n es)
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, fun j hj =>
    h.2.2.2.2 j (Relation.TransGen.lift Fin.val (fun _ _ => id) _ _ hj)⟩

/-- **SAT reduces to OPEN SHOP `O2|p_ij=1;chains|∑ w_i C_i`.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (2003); Brucker and Knust, scheduling
classification, class `o_nop`. -/
public theorem satDec_polyManyOneRed_unitOpenShopChainsWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitOpenShopChainsWeightedCompletionDec := by
  refine ⟨encodeChains 2 ∘ reduceCol, isPolyTime_reduceCol.comp (poly_encodeChains 2), fun x => ?_⟩
  obtain ⟨n, es, hr, hn, hm, he⟩ := reduceCol_good x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hr, encodeChains_encodeE,
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [unitOpenShopChainsWeightedCompletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  obtain ⟨hl, hs, -⟩ := color_packing hn hm he
  have h := (color_slots hn hm he).trans (feasible_iff hl hs).symm
  exact ⟨fun hc => ⟨wellFormed_chainInstance 2 n es, h.mp hc.2⟩,
    fun hc => ⟨fun e m => ⟨(he e m).1, (he e m).2.1⟩, h.mpr hc.2⟩⟩

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletion
