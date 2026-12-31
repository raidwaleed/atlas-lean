/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# NP membership for two-processor fixed allocation with total completion time

For a well-formed instance with a feasible schedule, record each task's start, finish,
running sum of finishes and processor code in input order. The verifier checks each row
against its task, checks consecutive running sums and compares the final sum with the bound.
In a passing list the positive durations make the sums strictly increasing, so the verifier
can distinguish tasks by their sums when checking pairs for conflicts.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletion

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := TwoProcessorFixedAllocationTotalCompletionInstance
private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev pad : Row := (0, 0, 0, 0)
private abbrev start (r : Row) := r.1
private abbrev finish (r : Row) := r.2.1
private abbrev total (r : Row) := r.2.2.1
private abbrev code (r : Row) := r.2.2.2
private abbrev row (rs : List Row) (j : ℕ) := rs.getD j pad
private abbrev running (rs : List Row) (j : ℕ) := total (row (pad :: rs) j)

/-! ### Processor codes: `0` and `1` for singletons, `2` for both -/

private abbrev Alloc (l : List ℕ) (m : ℕ) : Prop :=
  (m < 2 ∧ l = [m]) ∨ (m = 2 ∧ (l = [0, 1] ∨ l = [1, 0]))

private theorem alloc_exists {l : List ℕ} (hne : l ≠ []) (hd : l.Nodup)
    (hb : ∀ k ∈ l, k < 2) : ∃ m, Alloc l m := by
  match l with
  | [] => contradiction
  | [a] => exact ⟨a, .inl ⟨hb a (by simp), rfl⟩⟩
  | [a, b] =>
    refine ⟨2, .inr ⟨rfl, ?_⟩⟩
    simp at hb hd ⊢
    omega
  | a :: b :: c :: t =>
    have ha := hb a (by simp)
    have hb' := hb b (by simp)
    have hc := hb c (by simp)
    simp at hd
    omega

private theorem alloc_valid {l : List ℕ} {m : ℕ} (h : Alloc l m) :
    l ≠ [] ∧ l.Nodup ∧ ∀ k ∈ l, k < 2 := by
  rcases h with ⟨hm, rfl⟩ | ⟨_, rfl | rfl⟩ <;> simp_all

private theorem common_iff {l l' : List ℕ} {m n : ℕ} (h : Alloc l m) (h' : Alloc l' n) :
    (∃ k ∈ l, k ∈ l') ↔ m = 2 ∨ n = 2 ∨ m = n := by
  rcases h with ⟨hm, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    rcases h' with ⟨hn, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp <;> omega

private abbrev Valid (t : ℕ × List ℕ) (r : Row) : Prop :=
  0 < t.1 ∧ start r + t.1 = finish r ∧ Alloc t.2 (code r)

-- At the end the sentinel has zero finish, impossible for a genuine row.
private abbrev Step (K : ℕ) (a b : Row) : Prop :=
  if finish b = 0 then total a ≤ K else total a + finish b = total b

private abbrev Compatible (a b : Row) : Prop :=
  total a = total b ∨ ¬(code a = 2 ∨ code b = 2 ∨ code a = code b) ∨
    finish a ≤ start b ∨ finish b ≤ start a

private def Pass (i : Inst) (rs : List Row) : Prop :=
  (i.1.length = rs.length ∧ ∀ j (hj : j < i.1.length), Valid i.1[j] (row rs j)) ∧
  (∀ j, j ≤ rs.length → Step i.2 (row (pad :: rs) j) (row rs j)) ∧
  ∀ a ∈ rs, ∀ b ∈ rs, Compatible a b

private def costs (rs : List Row) (n : ℕ) := ∑ j ∈ Finset.range n, finish (row rs j)

private theorem running_eq {i : Inst} {rs : List Row} (h : Pass i rs) (n : ℕ)
    (hn : n ≤ rs.length) : running rs n = costs rs n := by
  induction n with
  | zero => simp [costs, running, row, pad, total]
  | succ n ih =>
    have hrow := h.1.2 n (by rw [h.1.1]; exact hn)
    have hpos : finish (row rs n) ≠ 0 := by
      rw [← hrow.2.1]
      exact (Nat.add_pos_right _ hrow.1).ne'
    have hs := h.2.1 n (by omega)
    rw [Step, ite_eq_right hpos] at hs
    change total (row rs n) = ∑ j ∈ Finset.range (n + 1), finish (row rs j)
    rw [← hs, Finset.sum_range_succ]
    exact congrArg (· + finish (row rs n)) (ih (by omega))

private theorem total_lt {i : Inst} {rs : List Row} (h : Pass i rs) {j k : ℕ}
    (hjk : j < k) (hk : k < i.1.length) : total (row rs j) < total (row rs k) := by
  have hrow := h.1.2 k hk
  have hp : 0 < finish (row rs k) := by rw [← hrow.2.1]; exact Nat.add_pos_right _ hrow.1
  rw [h.1.1] at hk
  change running rs (j + 1) < running rs (k + 1)
  rw [running_eq h _ (by omega), running_eq h _ hk, costs, costs, Finset.sum_range_succ _ k]
  exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.range_mono hjk))
    (Nat.lt_add_of_pos_right hp)

private theorem cost_bound {i : Inst} {rs : List Row} (h : Pass i rs) :
    costs rs rs.length ≤ i.2 := by
  have hs := h.2.1 rs.length le_rfl
  rw [← running_eq h _ le_rfl]
  have he : row rs rs.length = pad := List.getD_eq_default _ _ le_rfl
  rw [Step, he, ite_eq_left rfl] at hs
  exact hs

private theorem sound {i : Inst} {rs : List Row} (h : Pass i rs) :
    WellFormed i ∧ TwoProcessorFixedAllocationTotalCompletionFeasible i := by
  have hv (j : Fin i.1.length) : Valid (i.1.get j) (row rs j) := h.1.2 j j.isLt
  have hm (j : Fin i.1.length) : row rs j ∈ rs := by
    have hj : j.val < rs.length := h.1.1 ▸ j.isLt
    rw [row, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  refine ⟨?_, fun j => start (row rs j), ?_, ?_⟩
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    exact ⟨(h.1.2 j hj).1, alloc_valid (h.1.2 j hj).2.2⟩
  · intro j k hne hc
    rw [(hv j).2.1, (hv k).2.1]
    rcases h.2.2 _ (hm j) _ (hm k) with he | hd | hsep
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hj | hk
      · exact (ne_of_lt (total_lt h hj k.isLt) he).elim
      · exact (ne_of_lt (total_lt h hk j.isLt) he.symm).elim
    · exact (hd ((common_iff (hv j).2.2 (hv k).2.2).mp hc)).elim
    · exact hsep
  · calc
      _ = ∑ j : Fin i.1.length, finish (row rs j) :=
        Finset.sum_congr rfl fun j _ => (hv j).2.1
      _ = costs rs i.1.length := Fin.sum_univ_eq_sum_range (fun j => finish (row rs j)) _
      _ ≤ i.2 := by rw [h.1.1]; exact cost_bound h

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : TwoProcessorFixedAllocationTotalCompletionFeasible i) : ∃ rs, Pass i rs := by
  obtain ⟨s, hdis, hsum⟩ := hf
  have hex (j : Fin i.1.length) : ∃ m, Alloc (i.1.get j).2 m := by
    have ht := hw _ (List.get_mem i.1 j)
    exact alloc_exists ht.2.1 ht.2.2.1 ht.2.2.2
  choose m hm using hex
  let f (n : ℕ) := if hn : n < i.1.length then s ⟨n, hn⟩ + i.1[n].1 else 0
  let r (j : Fin i.1.length) : Row := (s j, f j, ∑ k ∈ Finset.range (j.val + 1), f k, m j)
  let rs := List.ofFn r
  have hl : rs.length = i.1.length := List.length_ofFn
  have hr (j : ℕ) (hj : j < i.1.length) : row rs j = r ⟨j, hj⟩ := by
    rw [row, List.getD_eq_getElem _ _ (show j < rs.length by omega)]
    exact List.getElem_ofFn _
  have hfin (j : Fin i.1.length) : finish (r j) = s j + (i.1.get j).1 := by
    simp [r, finish, f, j.isLt]
  have hrun (j : ℕ) (hj : j ≤ rs.length) : running rs j = ∑ k ∈ Finset.range j, f k := by
    cases j with
    | zero => simp [running, row, pad, total]
    | succ j =>
      change total (row rs j) = _
      rw [hr j (by omega)]
  refine ⟨rs, ⟨hl.symm, ?_⟩, ?_, ?_⟩
  · intro j hj
    rw [hr j hj]
    exact ⟨(hw _ (List.getElem_mem hj)).1, (hfin ⟨j, hj⟩).symm, hm _⟩
  · intro j hj
    rcases hj.eq_or_lt with rfl | hj'
    · have he : row rs rs.length = pad := List.getD_eq_default _ _ le_rfl
      rw [Step, he, ite_eq_left rfl]
      change running rs rs.length ≤ i.2
      rw [hrun _ le_rfl, hl, ← Fin.sum_univ_eq_sum_range]
      simpa [f] using hsum
    · have hjn : j < i.1.length := by omega
      have hp : 0 < f j := by
        rw [show f j = _ from hfin ⟨j, hjn⟩]
        exact Nat.add_pos_right _ (hw _ (List.getElem_mem hjn)).1
      rw [Step, hr j hjn, ite_eq_right hp.ne']
      change running rs j + f j = ∑ k ∈ Finset.range (j + 1), f k
      rw [hrun j hj, Finset.sum_range_succ]
  · intro a ha b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    by_cases he : j = k
    · exact .inl (by rw [he])
    right
    by_cases hc : m j = 2 ∨ m k = 2 ∨ m j = m k
    · right
      rw [hfin j, hfin k]
      exact hdis j k he ((common_iff (hm j) (hm k)).mpr hc)
    · exact .inl hc

/-! ### Checking the decoded schedule -/

private def check (i : Inst) (rs : List Row) : Bool :=
  decide (i.1.length = rs.length) &&
    ((List.range i.1.length).all fun j => decide (Valid (i.1.getD j (0, [])) (row rs j))) &&
    ((List.range (pad :: rs).length).all fun j =>
      decide (Step i.2 (row (pad :: rs) j) (row rs j))) &&
    rs.all fun a => rs.all fun b => decide (Compatible a b)

private theorem check_iff (i : Inst) (rs : List Row) : check i rs = true ↔ Pass i rs := by
  simp +contextual only [check, Pass, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, List.length_cons, Nat.lt_succ_iff, List.getD_eq_getElem, and_assoc]

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw (fun z : Inst × List Row => check z.1 z.2) := by
  simp only [check, Valid, Alloc, Step, Compatible, row, start, finish, total, code,
    ite_prop_iff_or, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

private theorem short {i : Inst} {rs : List Row} (h : Pass i rs) :
    (bitEncode rs).length ≤ (bitEncode i).length * (2 * (6 * (bitEncode i).length + 5) + 1) := by
  have hn : rs.length ≤ (bitEncode i).length := by
    rw [← h.1.1]
    exact (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  refine (PolyRaw.length_encode_list_le rs (6 * (bitEncode i).length + 5) ?_).trans
    (Nat.mul_le_mul_right _ hn)
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  have hv := h.1.2 j (by rw [h.1.1]; exact hj)
  have htot : total (row rs j) ≤ i.2 := by
    change running rs (j + 1) ≤ i.2
    rw [running_eq h _ hj]
    exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hj)) (cost_bound h)
  have hf : finish (row rs j) ≤ i.2 :=
    le_trans (Finset.single_le_sum (f := fun k => finish (row rs k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hj)) (cost_bound h)
  have hs : start (row rs j) ≤ i.2 := (Nat.le_add_right _ _).trans (hv.2.1.le.trans hf)
  have hc : code (row rs j) ≤ 2 := hv.2.2.elim (fun h => h.1.le) (fun h => h.1.le)
  have hK := PolyRaw.length_encode_snd_le i
  have h₁ := (PolyRaw.length_encode_nat_mono hs).trans hK
  have h₂ := (PolyRaw.length_encode_nat_mono hf).trans hK
  have h₃ := (PolyRaw.length_encode_nat_mono htot).trans hK
  have h₄ : (bitEncode (code (row rs j))).length ≤ 2 := PolyRaw.length_encode_nat_mono hc
  rw [← List.getD_eq_getElem rs pad hj]
  simp only [start, finish, total, code, row, PolyRaw.length_encode_prod] at h₁ h₂ h₃ h₄ ⊢
  omega

/-- **TWO-PROCESSOR MULTIPROCESSOR-TASK SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME
(`P2|fixᵢ|∑Cᵢ`) belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem twoProcessorFixedAllocationTotalCompletion_mem_NP :
    twoProcessorFixedAllocationTotalCompletionDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod c (polyCanonical_list c))) c)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod d (polyDecodable_list d))) d)
    (polyCanonical_list (polyCanonical_prod c (polyCanonical_prod c (polyCanonical_prod c c))))
    (polyDecodable_list (polyDecodable_prod d (polyDecodable_prod d (polyDecodable_prod d d))))
    (P := fun i => WellFormed i ∧ TwoProcessorFixedAllocationTotalCompletionFeasible i)
    ?_ polyCheck (fun i rs h => sound ((check_iff i rs).mp h))
    (Polynomial.X * (2 * (6 * Polynomial.X + 5) + 1)) ?_
  · intro x
    cases hx : bitDecode (α := Inst) x <;> simp [twoProcessorFixedAllocationTotalCompletionDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨rs, h⟩ := complete hw hf
    exact ⟨rs, (check_iff i rs).mpr h, by simpa using short h⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletion
