/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# NP membership for the two-machine unit open shop with chains and weighted completion

This module proves that the two-machine unit-time open shop with chains and total weighted
completion time belongs to NP (`unitOpenShopChainsWeightedCompletion_mem_NP`). The certificate
is a list of pairs, whose entry at position `j`, or `(0, 0)` when there is none, gives the two
start times of job `j`. The verifier checks that the arcs name jobs and that no two distinct arcs
share a tail or a head, that the start times form an open-shop schedule, and that the total
weighted completion time is within the bound; strict increase of the start times along arcs
excludes cycles. Ranking the occupied slots turns a feasible schedule into one with start times at
most twice the number of jobs, also when zero weights leave some completion times unrestricted.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletion

open MetaMathlibExt BitstringEncoding
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open UnitFlowShopChainsWeightedCompletion (weight)
open TwoProcessorUnitFlowShopChainsTardiness (TwoProcessorUnitFlowShopChainsTardinessInstance
  WellFormed Arc)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := TwoProcessorUnitFlowShopChainsTardinessInstance

/-! ### The check on decoded instances and start times -/

private def apart (p q : ℕ × ℕ) : Bool := !decide (p.1 = q.1) && !decide (p.2 = q.2)

-- The two start times of job `j`, both `0` when the list has no entry at position `j`.
private def start (s : List (ℕ × ℕ)) (j : ℕ) : ℕ × ℕ := s.getD j (0, 0)

private def check (q : Instance × List (ℕ × ℕ)) : Bool :=
  (q.1.2.1.all fun p => decide (p.1 < q.1.1.length) && decide (p.2 < q.1.1.length) &&
    (q.1.2.1.all fun t => decide (p = t) || apart p t) &&
    decide (max (start q.2 p.1).1 (start q.2 p.1).2 < (start q.2 p.2).1) &&
    decide (max (start q.2 p.1).1 (start q.2 p.1).2 < (start q.2 p.2).2)) &&
  ((List.range q.1.1.length).all fun j => !decide ((start q.2 j).1 = (start q.2 j).2) &&
    (List.range q.1.1.length).all fun k => decide (j = k) || apart (start q.2 j) (start q.2 k)) &&
  decide (((List.range q.1.1.length).map fun j =>
    q.1.1.getD j 0 * (max (start q.2 j).1 (start q.2 j).2 + 1)).sum ≤ q.1.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check apart start
  simp only [max_def]
  fun_prop

/-! ### Reading the check -/

private def times {n : ℕ} (s : List (ℕ × ℕ)) (m : Fin 2) (j : Fin n) : ℕ :=
  if m = 0 then (start s j).1 else (start s j).2

-- The check accepts exactly when every arc names two jobs, no two distinct arcs share a tail or a
-- head, and the start times form an open-shop schedule with total weighted completion time within
-- the bound.
private theorem check_iff {i : Instance} {s : List (ℕ × ℕ)} : check (i, s) = true ↔
    ((∀ a ∈ i.2.1, a.1 < i.1.length ∧ a.2 < i.1.length) ∧
      (∀ a ∈ i.2.1, ∀ b ∈ i.2.1, a.1 = b.1 → a = b) ∧
      ∀ a ∈ i.2.1, ∀ b ∈ i.2.1, a.2 = b.2 → a = b) ∧
    IsUnitOpenShopSchedule 2 i.1.length i.2.1 (times s) ∧
      ∑ j, weight i j * (max (times s 0 j) (times s 1 j) + 1) ≤ i.2.2 := by
  have cost : ∑ j, weight i j * (max (times s 0 j) (times s 1 j) + 1) =
      ((List.range i.1.length).map fun j =>
        i.1.getD j 0 * (max (start s j).1 (start s j).2 + 1)).sum := by
    refine Eq.trans ?_ (Finset.sum_range fun j =>
      i.1.getD j 0 * (max (start s j).1 (start s j).2 + 1)).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [weight, times]
  rw [cost]
  simp only [check, apart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, max_lt_iff, or_iff_not_imp_left]
  constructor
  · rintro ⟨⟨he, hj⟩, hk⟩
    refine ⟨⟨fun a ha => (he a ha).1.1.1, fun a ha b hb h => ?_, fun a ha b hb h => ?_⟩,
      ⟨fun m j k h => ?_, fun j m m' h => ?_, fun j k hjk m m' => ?_⟩, hk⟩
    · exact by_contra fun hne => ((he a ha).1.1.2 b hb hne).1 h
    · exact by_contra fun hne => ((he a ha).1.1.2 b hb hne).2 h
    · refine by_contra fun hne => ?_
      have := (hj j j.isLt).2 k k.isLt (Fin.val_ne_of_ne hne)
      fin_cases m
      exacts [this.1 h, this.2 h]
    · have := (hj j j.isLt).1
      fin_cases m <;> fin_cases m'
      exacts [rfl, (this h).elim, (this h.symm).elim, rfl]
    · obtain ⟨⟨-, h₁⟩, h₂⟩ := he _ hjk
      fin_cases m <;> fin_cases m'
      exacts [h₁.1, h₂.1, h₁.2, h₂.2]
  · rintro ⟨⟨hb, ht, hh⟩, ⟨hm, hj, hp⟩, hk⟩
    refine ⟨⟨fun p hp' => ?_, fun j hj' => ⟨fun h => ?_, fun k hk' hne => ⟨fun h => ?_,
      fun h => ?_⟩⟩⟩, hk⟩
    · have := hp ⟨p.1, (hb p hp').1⟩ ⟨p.2, (hb p hp').2⟩ hp'
      exact ⟨⟨⟨hb p hp', fun t ht' hne => ⟨fun h => hne (ht p hp' t ht' h),
        fun h => hne (hh p hp' t ht' h)⟩⟩, this 0 0, this 1 0⟩, this 0 1, this 1 1⟩
    · exact absurd (hj ⟨j, hj'⟩ (a₁ := 0) (a₂ := 1) h) (by decide)
    · exact hne (congrArg Fin.val (hm 0 (a₁ := ⟨j, hj'⟩) (a₂ := ⟨k, hk'⟩) h))
    · exact hne (congrArg Fin.val (hm 1 (a₁ := ⟨j, hj'⟩) (a₂ := ⟨k, hk'⟩) h))

private theorem sound {i : Instance} {s : List (ℕ × ℕ)} (h : check (i, s) = true) :
    WellFormed i ∧ UnitOpenShopChainsWeightedCompletionFeasible i := by
  obtain ⟨⟨hb, ht, hh⟩, hs, hk⟩ := check_iff.mp h
  have increasing {u v} (huv : Relation.TransGen (Arc i) u v) : times s 0 u < times s 0 v := by
    induction huv with
    | single h => exact hs.2.2 _ _ h 0 0
    | tail _ h ih => exact ih.trans (hs.2.2 _ _ h 0 0)
  exact ⟨⟨hb, ht, hh, fun _ hc => lt_irrefl _ (increasing hc)⟩, times s, hs, hk⟩

/-! ### Certificates of feasible instances -/

-- Count only distinct occupied slots strictly before a given operation. This preserves
-- simultaneous starts, and the rank never exceeds the original start time.
private theorem bounded {i : Instance} (h : UnitOpenShopChainsWeightedCompletionFeasible i) :
    ∃ σ : Fin 2 → Fin i.1.length → ℕ, IsUnitOpenShopSchedule 2 i.1.length i.2.1 σ ∧
      (∑ j, weight i j * (max (σ 0 j) (σ 1 j) + 1)) ≤ i.2.2 ∧
      ∀ m j, σ m j ≤ 2 * i.1.length := by
  obtain ⟨σ, ⟨hm, hj, hp⟩, hk⟩ := h
  let slots := Finset.univ.image (fun p : Fin 2 × Fin i.1.length => σ p.1 p.2)
  let rank (t : ℕ) := (slots.filter (· < t)).card
  have mem (m j) : σ m j ∈ slots := Finset.mem_image_of_mem
    (fun p : Fin 2 × Fin i.1.length => σ p.1 p.2) (Finset.mem_univ (m, j))
  have strict : StrictMonoOn rank (slots : Set ℕ) := by
    intro s hs t _ hst
    apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun hsub => ?_⟩
    · obtain ⟨hx, hxs⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx, hxs.trans hst⟩
    · exact lt_irrefl s (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hs, hst⟩))).2
  have le (t : ℕ) : rank t ≤ t := by
    calc
      rank t ≤ (Finset.range t).card := Finset.card_le_card fun _ h =>
        Finset.mem_range.mpr (Finset.mem_filter.mp h).2
      _ = t := Finset.card_range t
  refine ⟨fun m j => rank (σ m j), ⟨fun m _ _ he => hm m (strict.injOn (mem _ _) (mem _ _) he),
    fun j _ _ he => hj j (strict.injOn (mem _ _) (mem _ _) he),
    fun u v huv m m' => strict (mem m u) (mem m' v) (hp u v huv m m')⟩, ?_, ?_⟩
  · exact le_trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _
      (Nat.add_le_add_right (max_le_max (le (σ 0 j)) (le (σ 1 j))) 1)) hk
  · intro m j
    apply (Finset.card_filter_le slots (· < σ m j)).trans
    exact Finset.card_image_le.trans (by simp)

-- A well-formed feasible instance with `n` jobs has an accepted certificate of encoded length at
-- most `n * (12 * n + 3)`, built from a schedule with start times at most `2 * n`.
private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : UnitOpenShopChainsWeightedCompletionFeasible i) :
    ∃ s : List (ℕ × ℕ), check (i, s) = true ∧
      (bitEncode s).length ≤ i.1.length * (12 * i.1.length + 3) := by
  obtain ⟨σ, hs, hk, hb⟩ := bounded hf
  have e : times (List.ofFn fun j => (σ 0 j, σ 1 j)) = σ := by
    funext m j
    fin_cases m <;> simp [times, start]
  refine ⟨List.ofFn fun j => (σ 0 j, σ 1 j), check_iff.mpr ⟨⟨hw.1, hw.2.1, hw.2.2.1⟩, ?_⟩,
    (PolyRaw.length_encode_list_le _ (6 * i.1.length + 1) fun p hp => ?_).trans
      (by rw [List.length_ofFn]; exact Nat.mul_le_mul_left _ (by omega))⟩
  · rw [e]
    exact ⟨hs, hk⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    have size (m) : (bitEncode (σ m j)).length ≤ 2 * i.1.length := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hb m j)
    rw [PolyRaw.length_encode_prod]
    have := size 0
    have := size 1
    simp only
    omega

/-- **OPEN SHOP `O2|p_ij=1;chains|∑ w_i C_i` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem unitOpenShopChainsWeightedCompletion_mem_NP :
    unitOpenShopChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have hd := polyDecodable_nat
  have hp := polyCanonical_list (polyCanonical_prod hn hn)
  have hp' := polyDecodable_list (polyDecodable_prod hd hd)
  refine mem_NP_of_polyRaw (α := Instance)
    (polyCanonical_prod (polyCanonical_list hn) (polyCanonical_prod hp hn))
    (polyDecodable_prod (polyDecodable_list hd) (polyDecodable_prod hp' hd)) hp hp'
    (P := fun i => WellFormed i ∧ UnitOpenShopChainsWeightedCompletionFeasible i)
    (fun x => ?_) polyCheck (fun _ _ => sound)
    (Polynomial.X * (12 * Polynomial.X + 3)) fun i ⟨hw, hf⟩ => ?_
  · cases h : bitDecode (α := Instance) x <;>
      simp [unitOpenShopChainsWeightedCompletionDec, h]
  · obtain ⟨s, hc, hs⟩ := complete hw hf
    have hl : i.1.length ≤ (bitEncode i).length :=
      (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    refine ⟨s, hc, hs.trans ?_⟩
    simpa using Nat.mul_le_mul hl (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hl) 3)

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletion
