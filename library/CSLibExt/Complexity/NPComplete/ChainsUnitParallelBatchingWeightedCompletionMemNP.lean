/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn

/-!
# NP membership for unit parallel batching with chains

For a well-formed instance with a feasible schedule, rank the occupied slots to remove idle
time and number the jobs in each slot injectively below the capacity. The verifier checks
well-formedness and reads one start time and position per job. It computes the weighted
completion time directly from these starts and the input weights.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)
open TwoProcessorTreePrecedenceCompletionTime (Task Prec toParent IsInTree IsOutTree
  TwoProcessorTreePrecedenceCompletionTimeInstance TwoProcessorTreePrecedenceCompletionTimeFeasible)
open SchedulingToMinimizeWeightedCompletionTime (weight running taskLength weightedCompletionTime)

private abbrev Inst := TwoProcessorTreePrecedenceCompletionTimeInstance
private abbrev Cert := List (ℕ × ℕ)

/-! ### The verifier on decoded inputs -/

private def Direct (js : List ℕ) (es : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  (a, b) ∈ es ∧ ∀ d ∈ js, ¬ ((a, d) ∈ es ∧ (d, b) ∈ es)

private instance instDecidableDirect (js es a b) : Decidable (Direct js es a b) := by
  unfold Direct
  infer_instance

private def Chains (js : List ℕ) (es : List (ℕ × ℕ)) : Prop :=
  (∀ a ∈ js, ¬ (a, a) ∈ es) ∧
    ∀ a ∈ js, ∀ b ∈ js, ∀ d ∈ js,
      ((a, b) ∈ es → (b, d) ∈ es → (a, d) ∈ es) ∧
      (Direct js es a b → Direct js es a d → b = d) ∧
      (Direct js es b a → Direct js es d a → b = d)

private instance instDecidableChains (js es) : Decidable (Chains js es) := by
  unfold Chains
  apply instDecidableAnd

private def row (c : Cert) (a : ℕ) := c.getD a (0, 0)

private def cost (i : Inst) (c : Cert) (a : ℕ) :=
  ((row c a).1 + 1) * (i.2.1.getD a (0, 0)).2

private abbrev Valid (i : Inst) (c : Cert) : Prop :=
  let js := List.range i.2.1.length
  c.length = i.2.1.length ∧ 0 < i.1 ∧ i.1 < i.2.1.length ∧
  (∀ p ∈ i.2.1, p.1 = 1) ∧ (∀ p ∈ i.2.2.2, p.1 < i.2.1.length ∧ p.2 < i.2.1.length) ∧
  Chains js i.2.2.2 ∧
  (∀ a ∈ js, (row c a).1 < i.2.1.length) ∧ (∀ a ∈ js, (row c a).2 < i.1) ∧
  (∀ a ∈ js, ∀ b ∈ js, (row c a).1 = (row c b).1 → (row c a).2 = (row c b).2 → a = b) ∧
  (∀ a ∈ js, ∀ b ∈ js, (a, b) ∈ i.2.2.2 → (row c a).1 < (row c b).1) ∧
  ¬ i.2.2.1 < (js.map (cost i c)).sum

attribute [local fun_prop] PolyRaw.listSum

private theorem polyValid : PolyRaw (fun q : Inst × Cert => decide (Valid q.1 q.2)) := by
  unfold Valid cost row
  simp only [Bool.decide_and, List.decide_forall_mem, decide_not, decide_implies, dite_eq_ite]
  unfold instDecidableChains Chains
  simp only [Bool.decide_and, List.decide_forall_mem, decide_not, decide_implies, dite_eq_ite,
    Bool.ite_true_right]
  unfold instDecidableDirect Direct
  simp only [Bool.decide_and, List.decide_forall_mem, decide_not]
  fun_prop

/-! ### Correctness of the checks -/

private theorem chains_iff (i : Inst) :
    Chains (List.range i.2.1.length) i.2.2.2 ↔
      IsStrictOrder (Task i) (Prec i) ∧ IsInTree i ∧ IsOutTree i := by
  simp only [Chains, Direct, List.mem_range, Nat.forall_lt_iff_fin, ← Fin.ext_iff]
  constructor
  · rintro ⟨hir, hc⟩
    exact ⟨@IsStrictOrder.mk _ _ ⟨hir⟩ ⟨fun a b d => (hc a b d).1⟩,
      fun a b d => (hc a b d).2.1, fun a b d => (hc a b d).2.2⟩
  · rintro ⟨ho, hin, hout⟩
    exact ⟨ho.toIrrefl.irrefl, fun a b d => ⟨ho.toIsTrans.trans a b d, hin a b d, hout a b d⟩⟩

private theorem unit_length {i : Inst} (h : WellFormed i) (a : Task i) :
    taskLength (toParent i) a = 1 := h.1.2.1 _ (List.get_mem _ a)

private theorem running_iff {i : Inst} (h : WellFormed i) (s : Task i → ℕ) (u : ℕ)
    (a : Task i) : a ∈ running (toParent i) s u ↔ s a = u := by
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, unit_length h]
  omega

-- A slot assignment needs one distinct position per simultaneous job.
private def Placed (i : Inst) (s p : Task i → ℕ) : Prop :=
  (∀ a, s a < i.2.1.length) ∧ (∀ a, p a < i.1) ∧
  (∀ a b, s a = s b → p a = p b → a = b) ∧
  (∀ a b, Prec i a b → s a < s b) ∧ weightedCompletionTime (toParent i) s ≤ i.2.2.1

private theorem valid_iff (i : Inst) (c : Cert) :
    Valid i c ↔ c.length = i.2.1.length ∧ WellFormed i ∧
      Placed i (fun a => (row c a).1) (fun a => (row c a).2) := by
  have total (hw : WellFormed i) : ((List.range i.2.1.length).map (cost i c)).sum =
      weightedCompletionTime (toParent i) (fun a => (row c a).1) := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro a _
    rw [cost, List.getD_eq_getElem _ _ a.isLt, unit_length hw]
    rfl
  simp only [Valid, chains_iff, List.mem_range, Nat.forall_lt_iff_fin, ← Fin.ext_iff, not_lt]
  constructor
  · rintro ⟨hl, hm, hn, hj, he, hch, hs, hp, hinj, hprec, hk⟩
    have hw : WellFormed i := ⟨⟨rfl, hj, he, hch⟩, hm, hn⟩
    exact ⟨hl, hw, hs, hp, hinj, hprec, (total hw).symm.le.trans hk⟩
  · rintro ⟨hl, hw, hs, hp, hinj, hprec, hk⟩
    exact ⟨hl, hw.2.1, hw.2.2, hw.1.2.1, hw.1.2.2.1, hw.1.2.2.2, hs, hp, hinj, hprec,
      (total hw).le.trans hk⟩

private theorem sound {i : Inst} {c : Cert} (h : Valid i c) :
    WellFormed i ∧ TwoProcessorTreePrecedenceCompletionTimeFeasible i := by
  obtain ⟨-, hw, -, hp, hinj, hprec, hk⟩ := (valid_iff i c).mp h
  let s : Task i → ℕ := fun a => (row c a).1
  refine ⟨hw, s, fun u => ?_, fun a b hab => ?_, hk⟩
  · rw [← Finset.card_range i.1]
    refine Finset.card_le_card_of_injOn (fun a => (row c a).2)
      (fun a _ => Finset.mem_range.mpr (hp a)) ?_
    intro a ha b hb hab
    exact hinj a b (((running_iff hw s u a).mp ha).trans ((running_iff hw s u b).mp hb).symm) hab
  · rw [unit_length hw]
    exact hprec a b hab

private theorem place {i : Inst} (hw : WellFormed i)
    (hf : TwoProcessorTreePrecedenceCompletionTimeFeasible i) : ∃ s p, Placed i s p := by
  classical
  obtain ⟨σ, hcap, hprec, hcost⟩ := hf
  let times := Finset.univ.image σ
  let before (a : Task i) := times.filter (· < σ a)
  let s (a : Task i) := (before a).card
  have ht (a : Task i) : σ a ∈ times := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hs (a b : Task i) (h : σ a < σ b) : s a < s b := by
    apply Finset.card_lt_card
    refine ⟨fun t ht' => ?_, fun hsub => ?_⟩
    · obtain ⟨hm, hl⟩ := Finset.mem_filter.mp ht'
      exact Finset.mem_filter.mpr ⟨hm, hl.trans h⟩
    · exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨ht a, h⟩))).2
  let slots := running (toParent i) σ
  have hm (a : Task i) : a ∈ slots (σ a) := (running_iff hw σ _ a).mpr rfl
  let pos (u : ℕ) (a : slots u) := (slots u).equivFin a
  let p (a : Task i) := (pos (σ a) ⟨a, hm a⟩).val
  refine ⟨s, p, fun a => ?_, fun a => (pos (σ a) ⟨a, hm a⟩).isLt.trans_le (hcap _),
    fun a b he hp => ?_, fun a b hab => hs a b ?_, le_trans ?_ hcost⟩
  · have hlt : before a ⊂ times := ⟨Finset.filter_subset _ _, fun hsub =>
      lt_irrefl _ (Finset.mem_filter.mp (hsub (ht a))).2⟩
    exact (Finset.card_lt_card hlt).trans_le
      (Finset.card_image_le.trans (by simp [TwoProcessorTreePrecedenceCompletionTime.Task]))
  · have heq : σ a = σ b := by
      rcases lt_trichotomy (σ a) (σ b) with h | h | h
      · exact (ne_of_lt (hs a b h) he).elim
      · exact h
      · exact (ne_of_lt (hs b a h) he.symm).elim
    have inj (u v : ℕ) (hu : a ∈ slots u) (hv : b ∈ slots v) (e : u = v)
        (eq : (pos u ⟨a, hu⟩).val = (pos v ⟨b, hv⟩).val) : a = b := by
      subst v
      exact congrArg Subtype.val ((slots u).equivFin.injective (Fin.ext eq))
    exact inj _ _ (hm a) (hm b) heq hp
  · have hab' := hprec a b hab
    rw [unit_length hw] at hab'
    exact hab'
  · apply Finset.sum_le_sum
    intro a _
    have hle : s a ≤ σ a := by
      rw [← Finset.card_range (σ a)]
      exact Finset.card_le_card fun t ht' => Finset.mem_range.mpr (Finset.mem_filter.mp ht').2
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hle _)

private theorem complete {i : Inst} (hw : WellFormed i) {s p : Task i → ℕ} (hp : Placed i s p) :
    ∃ c, Valid i c ∧
      (bitEncode c).length ≤ (bitEncode i).length * (6 * (bitEncode i).length + 3) := by
  let c := List.ofFn fun a => (s a, p a)
  refine ⟨c, (valid_iff i c).mpr ⟨List.length_ofFn, hw, ?_⟩, ?_⟩
  · have hr (a : Task i) : row c a = (s a, p a) := by simp [c, row, List.getD, a.isLt]
    simp only [hr]
    exact hp
  · have hn : i.2.1.length ≤ (bitEncode i).length := by
      have h := PolyRaw.length_le_encode_list i.2.1
      simp only [length_bitEncode_prod]
      omega
    have hb (a : Task i) : (bitEncode (s a, p a)).length ≤ 3 * (bitEncode i).length + 1 := by
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have hs := (size_le_self _).trans (hp.1 a).le
      have hpos := (size_le_self _).trans ((hp.2.1 a).trans hw.2.2).le
      dsimp only
      omega
    refine (length_bitEncode_list_le (l := c) (List.forall_mem_ofFn_iff.mpr hb)).trans ?_
    rw [List.length_ofFn]
    exact Nat.mul_le_mul hn (by omega)

/-- **PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|Σw_iC_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem chainsUnitParallelBatchingWeightedCompletion_mem_NP :
    chainsUnitParallelBatchingWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have pairs := polyDecodable_list (polyDecodable_prod hn hn)
  have cn := polyCanonical_nat
  have cpairs := polyCanonical_list (polyCanonical_prod cn cn)
  refine mem_NP_of_polyRaw (P := fun i : Inst =>
    WellFormed i ∧ TwoProcessorTreePrecedenceCompletionTimeFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod cpairs (polyCanonical_prod cn cpairs)))
    (polyDecodable_prod hn (polyDecodable_prod pairs (polyDecodable_prod hn pairs)))
    cpairs pairs (fun x => ?_) polyValid (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)) (fun i h => ?_)
  · cases hx : bitDecode (α := Inst) x <;>
      simp [chainsUnitParallelBatchingWeightedCompletionDec, hx]
  · obtain ⟨s, p, hp⟩ := place h.1 h.2
    obtain ⟨c, hc, hl⟩ := complete h.1 hp
    exact ⟨c, decide_eq_true hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion
