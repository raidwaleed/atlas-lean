/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardinessCertificate
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two machines, one server and unit processing times: weighted tardiness belongs to NP

The certificate lists indices, prefix budgets, machine assignments and setup start times. The
verifier requires index zero and a successor for each job index, so even an unordered list with
repetitions covers every job. Pairwise checks allow empty setups. Each budget increase must cover
the corresponding job's weighted tardiness, and the final budget must not exceed the input bound.
For a feasible instance, a short schedule with exact prefix costs gives a polynomially short
accepted certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness

open BitstringEncoding Finset
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := TwoMachineSingleServerUnitInstance
private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ

private def budget (c : Cert) (j : ℕ) := c.2.1.getD j 0
private def machine (c : Cert) (j : ℕ) := c.2.2.1.getD j 0
private def start (c : Cert) (j : ℕ) := c.2.2.2.getD j 0
private def job (i : Inst) (j : ℕ) := i.1.getD j (0, 0, 0)
private def loaded (i : Inst) (c : Cert) (j : ℕ) := start c j + (job i j).1

private def charge (i : Inst) (ts : List ℕ) (j : ℕ) :=
  (job i j).2.1 * (ts.getD j 0 + (job i j).1 + 1 - (job i j).2.2)

-- Two half-open intervals are disjoint if the earlier end is at most the later start.
private def compatible (i : Inst) (c : Cert) (j k : ℕ) : Bool :=
  !decide (k < i.1.length) || decide (j = k) ||
    (decide (min (loaded i c j) (loaded i c k) ≤ max (start c j) (start c k)) &&
      (!decide (machine c j = machine c k) ||
        decide (min (loaded i c j + 1) (loaded i c k + 1) ≤ max (start c j) (start c k))))

private def check (i : Inst) (c : Cert) : Bool :=
  decide (0 ∈ c.1) && c.1.all fun j =>
    (decide (i.1.length = j) && decide (budget c j ≤ i.2)) ||
      (decide (j < i.1.length) && decide (j + 1 ∈ c.1) && decide (machine c j < 2) &&
        decide (budget c j + charge i c.2.2.2 j ≤ budget c (j + 1)) &&
        c.1.all (compatible i c j))

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw (fun z : Inst × Cert => check z.1 z.2) := by
  unfold check compatible loaded start charge job machine budget
  simp only [min_def, max_def]
  fun_prop

private theorem compatible_spec (i : Inst) (c : Cert) (j k : ℕ) :
    compatible i c j k = true ↔ k < i.1.length → j ≠ k →
      Disjoint (Ico (start c j) (loaded i c j)) (Ico (start c k) (loaded i c k)) ∧
      (machine c j = machine c k → Disjoint (Ico (start c j) (loaded i c j + 1))
        (Ico (start c k) (loaded i c k + 1))) := by
  simp only [compatible, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, ← disjoint_coe, coe_Ico, Set.Ico_disjoint_Ico]
  tauto

private theorem job_eq (i : Inst) (j : Fin i.1.length) : job i j = i.1.get j := by
  rw [job, List.getD_eq_getElem _ _ j.isLt, List.get_eq_getElem]

private theorem cost_eq (i : Inst) (ts : List ℕ) :
    (∑ j : Fin i.1.length, (i.1.get j).2.1 *
      (ts.getD j 0 + (i.1.get j).1 + 1 - (i.1.get j).2.2)) =
      ∑ j ∈ range i.1.length, charge i ts j := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [charge, job_eq]

private theorem sound (i : Inst) (c : Cert) (h : check i c = true) :
    TwoMachineSingleServerUnitWeightedTardinessFeasible i := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    and_assoc] at h
  obtain ⟨hz, rows⟩ := h
  have cover (j) (hj : j ≤ i.1.length) : j ∈ c.1 := by
    induction j with
    | zero => exact hz
    | succ j ih => exact ((rows j (ih (by omega))).resolve_left (by omega)).2.1
  have step (j : Fin i.1.length) :=
    (rows j.val (cover _ j.isLt.le)).resolve_left (by omega)
  let μ := fun j : Fin i.1.length => (⟨machine c j, (step j).2.2.1⟩ : Fin 2)
  have pairs (j k : Fin i.1.length) (hne : j ≠ k) :=
    (compatible_spec i c j k).mp ((step j).2.2.2.2 k (cover _ k.isLt.le)) k.isLt
      (fun e => hne (Fin.ext e))
  refine ⟨μ, fun j => start c j, ⟨?_, ?_⟩, ?_⟩
  · intro j k hne
    simpa only [loaded, job_eq] using (pairs j k hne).1
  · intro j k hne he
    simpa only [loaded, job_eq] using (pairs j k hne).2 (congrArg Fin.val he)
  · have bound (j : ℕ) (hj : j ≤ i.1.length) :
        ∑ k ∈ range j, charge i c.2.2.2 k ≤ budget c j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ]
        exact (Nat.add_le_add_right (ih (by omega)) _).trans (step ⟨j, hj⟩).2.2.2.1
    unfold start
    rw [cost_eq]
    exact (bound _ le_rfl).trans ((rows _ (cover _ le_rfl)).resolve_right (by omega)).2

private def prefixCost (i : Inst) (ts : List ℕ) (j : ℕ) := ∑ k ∈ range j, charge i ts k

private def witness (i : Inst) (μ : Fin i.1.length → Fin 2) (t : Fin i.1.length → ℕ) : Cert :=
  (List.range (i.1.length + 1),
    List.ofFn fun j : Fin (i.1.length + 1) => prefixCost i (List.ofFn t) j,
    List.ofFn fun j => (μ j).val, List.ofFn t)

private theorem complete (i : Inst) (hi : TwoMachineSingleServerUnitWeightedTardinessFeasible i) :
    let n := (bitEncode i).length
    ∃ c, check i c = true ∧ (bitEncode c).length ≤
      4 * ((n + 1) * (2 * (n + 1) + 1)) + 2 + (n * (4 * n + 7) + 1) := by
  intro n
  obtain ⟨μ, t, hf, hc, hs⟩ := exists_short_schedule (bitDecode_bitEncode i) hi
  let c := witness i μ t
  have ht (j : Fin i.1.length) : (List.ofFn t).getD j 0 = t j := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have total : prefixCost i (List.ofFn t) i.1.length ≤ i.2 := by
    simpa only [prefixCost, ← cost_eq, ht] using hc
  refine ⟨c, ?_, ?_⟩
  · have hb (j) (hj : j ≤ i.1.length) : budget c j = prefixCost i (List.ofFn t) j := by
      dsimp only [budget, c, witness]
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
    have hm (j : Fin i.1.length) : machine c j = (μ j).val := by
      dsimp only [machine, c, witness]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    have hs' (j : Fin i.1.length) : start c j = t j := ht j
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
      and_assoc]
    refine ⟨by simp [c, witness], ?_⟩
    intro j hj
    have hj' : j < i.1.length + 1 := List.mem_range.mp hj
    by_cases he : i.1.length = j
    · subst j
      exact .inl ⟨rfl, (hb _ le_rfl).trans_le total⟩
    have hjn : j < i.1.length := by omega
    let a : Fin i.1.length := ⟨j, hjn⟩
    refine .inr ⟨hjn, List.mem_range.mpr (by omega), (hm a).trans_lt (μ a).isLt, ?_, ?_⟩
    · rw [hb j hjn.le, hb (j + 1) hjn, prefixCost, prefixCost, sum_range_succ]
      exact le_rfl
    · intro k _
      apply (compatible_spec i c j k).mpr
      intro hkn hne
      let b : Fin i.1.length := ⟨k, hkn⟩
      have hne' : a ≠ b := fun e => hne (congrArg Fin.val e)
      simp only [← show a.val = j from rfl, ← show b.val = k from rfl, loaded, job_eq, hs', hm]
      exact ⟨hf.1 a b hne', fun e => hf.2 a b hne' (Fin.ext e)⟩
  · have hn : i.1.length ≤ n := (PolyRaw.length_le_encode_list i.1).trans
      (PolyRaw.length_encode_fst_le i)
    have hr := bounded_nat_list_encode_length_le (List.range (i.1.length + 1)) (n + 1)
      (by simpa only [List.length_range] using Nat.succ_le_succ hn)
      (fun _ h => (List.mem_range.mp h).trans_le (Nat.succ_le_succ hn))
    have hp := PolyRaw.length_encode_list_le c.2.1 (n + 1) (by
      intro v hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      have hj : prefixCost i (List.ofFn t) j ≤ i.2 :=
        (sum_le_sum_of_subset (range_mono (Nat.le_of_lt_succ j.isLt))).trans total
      exact (PolyRaw.length_encode_nat_mono hj).trans
        ((PolyRaw.length_encode_snd_le i).trans (Nat.le_succ n)))
    simp only [c, witness, List.length_ofFn] at hp
    have hp' := hp.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hn 1))
    rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod c.2]
    dsimp only [c, witness, n] at hr hp' ⊢
    omega

open Polynomial in
/-- **TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, total weighted tardiness
(`P2;S1|p_i=1|Σw_iT_i`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem twoMachineSingleServerUnitWeightedTardiness_mem_NP :
    twoMachineSingleServerUnitWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  have C := polyCanonical_nat
  have D := polyDecodable_nat
  have L := polyCanonical_list C
  have M := polyDecodable_list D
  refine mem_NP_of_polyRaw (P := TwoMachineSingleServerUnitWeightedTardinessFeasible)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod C (polyCanonical_prod C C))) C)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod D (polyDecodable_prod D D))) D)
    (polyCanonical_prod L (polyCanonical_prod L (polyCanonical_prod L L)))
    (polyDecodable_prod M (polyDecodable_prod M (polyDecodable_prod M M)))
    ?_ polyCheck sound (4 * ((X + 1) * (2 * (X + 1) + 1)) + 2 + (X * (4 * X + 7) + 1)) ?_
  · intro x
    unfold twoMachineSingleServerUnitWeightedTardinessDec
    cases bitDecode (α := Inst) x <;> simp
  · intro i hi
    simpa using complete i hi

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness
