/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# NP membership for the two-machine no-wait open shop with chains and weighted completion

The certificate lists the start times of the jobs on each of the two machines. The verifier checks
the schedule and its cost on the decoded instance, with loops over the jobs and the arcs only.
All lookups are total: even a malformed certificate defines candidate times and costs.
Injectivity of both arc columns excludes duplicate arcs and branching, and increasing times
exclude cycles. Ranking the occupied time slots of a feasible schedule keeps consecutive operations
consecutive and gives start times at most twice the number of jobs, independently of the weights.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open F3UnitChainsWeightedCompletion (F3UnitChainsWeightedCompletionInstance WellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)

/-! ### The check on decoded instances and start times -/

-- The certificate `(a, b)` lists the start times on the two machines; a missing entry reads `0`.
private def Check (i : F3UnitChainsWeightedCompletionInstance) (c : List ℕ × List ℕ) : Prop :=
  let a (j : ℕ) := c.1.getD j 0
  let b (j : ℕ) := c.2.getD j 0
  let jobs := List.range i.1.length
  (jobs.map a).Nodup ∧ (jobs.map b).Nodup ∧
  (i.2.1.map Prod.fst).Nodup ∧ (i.2.1.map Prod.snd).Nodup ∧
  (∀ z ∈ i.2.1, z.1 < i.1.length ∧ z.2 < i.1.length ∧
    max (a z.1) (b z.1) < min (a z.2) (b z.2)) ∧
  (∀ j ∈ jobs, a j + 1 = b j ∨ b j + 1 = a j) ∧
  (jobs.map fun j => i.1.getD j 0 * (max (a j) (b j) + 1)).sum ≤ i.2.2

private instance instDecidableCheck (i : F3UnitChainsWeightedCompletionInstance)
    (c : List ℕ × List ℕ) : Decidable (Check i c) := by
  unfold Check
  dsimp only
  infer_instance

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyCheck : PolyRaw fun q : F3UnitChainsWeightedCompletionInstance ×
    (List ℕ × List ℕ) => decide (Check q.1 q.2) := by
  simp only [Check, ← List.dedup_eq_self, max_def, min_def, Bool.decide_and, Bool.decide_or,
    List.decide_forall_mem]
  fun_prop

private theorem nodup_map_range {n : ℕ} {f : ℕ → ℕ} :
    ((List.range n).map f).Nodup ↔ Function.Injective fun j : Fin n => f j := by
  simp [List.nodup_map_iff_inj_on List.nodup_range, Function.Injective, Fin.forall_iff,
    Fin.ext_iff]

private theorem sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j := (Fin.sum_univ_eq_sum_range f n).symm

private theorem sound {i : F3UnitChainsWeightedCompletionInstance} {c : List ℕ × List ℕ}
    (h : Check i c) : WellFormed i ∧ O2UnitChainsNoWaitWeightedCompletionFeasible i := by
  simp only [Check, nodup_map_range, sum_map_range, List.mem_range] at h
  obtain ⟨ha, hb, hu, hv, hedges, hjobs, hcost⟩ := h
  have rising {j k : ℕ} (hjk : Relation.TransGen (fun j k => (j, k) ∈ i.2.1) j k) :
      c.1.getD j 0 < c.1.getD k 0 := by
    induction hjk using Relation.TransGen.trans_induction_on with
    | single h => exact (le_max_left _ _).trans_lt ((hedges _ h).2.2.trans_le (min_le_left _ _))
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  refine ⟨⟨hu.of_map _, fun z hz => ⟨(hedges z hz).1, (hedges z hz).2.1⟩,
    fun _ hx _ hy => List.inj_on_of_nodup_map hu hx hy,
    fun _ hx _ hy => List.inj_on_of_nodup_map hv hx hy, fun j hj => lt_irrefl _ (rising hj)⟩,
    fun k j => if k = 0 then c.1.getD j 0 else c.2.getD j 0, ⟨fun k => ?_, fun j k l hkl => ?_,
      fun j k hjk l m => ?_⟩, fun j => hjobs j j.isLt, ?_⟩
  · fin_cases k
    · exact ha
    · exact hb
  · have := hjobs j j.isLt
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
      at hkl ⊢ <;> omega
  · have := (hedges _ hjk).2.2
    dsimp only at this ⊢
    split_ifs <;> omega
  · simpa using hcost

/-! ### Compact schedules -/

-- Replacing each start time by the number of occupied time slots before it keeps the schedule
-- feasible and bounds the start times by twice the number of jobs.
private theorem compact {i : F3UnitChainsWeightedCompletionInstance}
    (hf : O2UnitChainsNoWaitWeightedCompletionFeasible i) :
    ∃ σ : Fin 2 → Fin i.1.length → ℕ, IsUnitOpenShopSchedule 2 i.1.length i.2.1 σ ∧
      (∀ j, σ 0 j + 1 = σ 1 j ∨ σ 1 j + 1 = σ 0 j) ∧
      (∑ j, i.1.get j * (max (σ 0 j) (σ 1 j) + 1)) ≤ i.2.2 ∧ ∀ k j, σ k j ≤ 2 * i.1.length := by
  classical
  obtain ⟨s, hs, hw, hc⟩ := hf
  let used := Finset.univ.image fun q : Fin 2 × Fin i.1.length => s q.1 q.2
  let rank := Nat.count (· ∈ used)
  have mem (k j) : s k j ∈ used := Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, rfl⟩
  have next {x y : ℕ} (hx : x ∈ used) (h : x + 1 = y) : rank x + 1 = rank y :=
    h ▸ (Nat.count_succ_eq_succ_count_iff.mpr hx).symm
  refine ⟨fun k j => rank (s k j),
    ⟨fun k j l h => hs.1 k (Nat.count_injective (mem k j) (mem k l) h),
    fun j k l h => hs.2.1 j (Nat.count_injective (mem k j) (mem l j) h),
    fun j l h k m => Nat.count_strict_mono (mem k j) (hs.2.2 j l h k m)⟩,
    fun j => (hw j).imp (next (mem 0 j)) (next (mem 1 j)),
    (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _
      (Nat.add_le_add_right (max_le_max (Nat.count_le _) (Nat.count_le _)) 1)).trans hc,
    fun k j => ?_⟩
  simp only [rank, Nat.count_eq_card_filter_range]
  refine (Finset.card_le_card (t := used) fun x hx => (Finset.mem_filter.mp hx).2).trans ?_
  simpa using Finset.card_image_le (s := Finset.univ)
    (f := fun q : Fin 2 × Fin i.1.length => s q.1 q.2)

private theorem complete {i : F3UnitChainsWeightedCompletionInstance} (hw : WellFormed i)
    (hf : O2UnitChainsNoWaitWeightedCompletionFeasible i) :
    ∃ c, Check i c ∧ (bitEncode c).length ≤ 16 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨σ, hs, hwait, hcost, ht⟩ := compact hf
  have entry (k) (j : Fin i.1.length) : (List.ofFn (σ k)).getD j 0 = σ k j := by simp
  have hn : i.1.length ≤ (bitEncode i).length :=
    (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  have size (k) : (bitEncode (List.ofFn (σ k))).length ≤
      (bitEncode i).length * (2 * (2 * (bitEncode i).length) + 1) := by
    refine (PolyRaw.length_encode_list_le _ (2 * i.1.length) fun x hx => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact (BinaryNatEncoding.length_bitEncode _).trans_le
        ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (ht k j))
    · rw [List.length_ofFn]
      gcongr
  obtain ⟨hnd, hr, hsrc, hdst, -⟩ := hw
  refine ⟨(List.ofFn (σ 0), List.ofFn (σ 1)), ⟨nodup_map_range.mpr ?_, nodup_map_range.mpr ?_,
    hnd.map_on hsrc, hnd.map_on hdst, fun z hz => ?_, fun j hj => ?_, ?_⟩, ?_⟩
  · simpa only [entry] using hs.1 0
  · simpa only [entry] using hs.1 1
  · obtain ⟨hu, hv⟩ := hr z hz
    have h := hs.2.2 ⟨z.1, hu⟩ ⟨z.2, hv⟩ hz
    have e (k) := entry k ⟨z.1, hu⟩
    have e' (k) := entry k ⟨z.2, hv⟩
    dsimp only at e e' ⊢
    simp only [e, e', lt_min_iff, max_lt_iff]
    exact ⟨hu, hv, ⟨h 0 0, h 1 0⟩, h 0 1, h 1 1⟩
  · have hj := List.mem_range.mp hj
    simpa [hj] using hwait ⟨j, hj⟩
  · simpa only [sum_map_range, entry, List.getD_eq_getElem _ _ (Fin.isLt _),
      List.get_eq_getElem] using hcost
  · rw [PolyRaw.length_encode_prod]
    have h0 := size 0
    have h1 := size 1
    dsimp only
    nlinarith

/-- **NO-WAIT OPEN SHOP `O2|p_ij=1;chains;no-wait|Σw_iC_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem o2UnitChainsNoWaitWeightedCompletion_mem_NP :
    o2UnitChainsNoWaitWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have hl := polyCanonical_list hn
  have dn := polyDecodable_nat
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw
    (polyCanonical_prod hl (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn hn)) hn))
    (polyDecodable_prod dl (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod hl hl) (polyDecodable_prod dl dl)
    (P := fun i => WellFormed i ∧ O2UnitChainsNoWaitWeightedCompletionFeasible i) (fun x => ?_)
    polyCheck (fun _ _ h => sound (of_decide_eq_true h)) (16 * (Polynomial.X + 1) ^ 2) fun i h => ?_
  · cases h : bitDecode (α := F3UnitChainsWeightedCompletionInstance) x <;>
      simp [o2UnitChainsNoWaitWeightedCompletionDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletion
