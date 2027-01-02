/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP

A certificate is a list `c` of start times, one per task; a missing entry is read as `0`, and extra
entries are ignored. The check `check` asks that the instance `(m, tasks, K)` is well formed, that
at most `m` tasks run at the start of every task, and that the weighted completions
`(σ(t) + l(t)) · w(t)` add up to at most `K`.

* `check_iff`: the check passes exactly when these three conditions hold for the schedule that `c`
  lists.
* `check_sound`: an instance with a certificate that passes the check is well formed and has an
  `m`-processor schedule of weighted completion time at most `K`. At a time `u` the running tasks
  are among those running at the latest start of one of them.
* `exists_certificate`: a well-formed instance with such a schedule has a certificate that passes
  the check, the list of the start times, of encoded length at most `n (2 n + 1)`, where `n` is the
  encoded length of the instance: every start is at most `K`, because the weights are positive.
* `polyRaw_check`: the check is raw polynomial-time, by the closure rules of
  `CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp`.

`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` derives membership in NP from them.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTime

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity PolyTimeKit PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- The start time of the task `t` in the certificate `c`, `0` when `c` has no entry for `t`. -/
private abbrev start (i : SchedulingToMinimizeWeightedCompletionTimeInstance) (c : List ℕ)
    (t : Task i) : ℕ :=
  c.getD t 0

/-- The check of a certificate `c`, a list of start times in which a missing entry is read as `0`:
the instance `(m, tasks, K)` is well formed; for every task `t`, at most `m` tasks run at the start
of `t`; and the weighted completions of the tasks add up to at most `K`. -/
private def check : SchedulingToMinimizeWeightedCompletionTimeInstance × List ℕ → Bool
  | ((m, tasks, K), c) =>
    decide (0 < m) && (tasks.all fun p => decide (0 < p.1) && decide (0 < p.2)) && decide (0 < K) &&
    ((List.range tasks.length).all fun t => decide (((List.range tasks.length).map fun j =>
      if c.getD j 0 ≤ c.getD t 0 ∧ c.getD t 0 < c.getD j 0 + (tasks.getD j (0, 0)).1
        then 1 else 0).sum ≤ m)) &&
    decide (((List.range tasks.length).map fun t =>
      (c.getD t 0 + (tasks.getD t (0, 0)).1) * (tasks.getD t (0, 0)).2).sum ≤ K)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
/-- The check is raw polynomial-time. -/
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

/-- A certificate passes the check exactly when the instance is well formed and the start times that
it lists have at most `m` tasks running at the start of every task and weighted completion time at
most `K`. -/
private theorem check_iff (i : SchedulingToMinimizeWeightedCompletionTimeInstance) (c : List ℕ) :
    check (i, c) = true ↔ WellFormed i ∧
      (∀ t, (running i (start i c) (start i c t)).card ≤ i.1) ∧
        weightedCompletionTime i (start i c) ≤ i.2.2 := by
  obtain ⟨m, tasks, K⟩ := i
  have hsum (f : ℕ → ℕ) :
      ((List.range tasks.length).map f).sum = ∑ t : Fin tasks.length, f t := Finset.sum_range f
  have hget (t : Fin tasks.length) : tasks.getD t (0, 0) = tasks.get t :=
    List.getD_eq_getElem _ _ t.2
  simp only [check, hsum, hget, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, WellFormed, running, Finset.card_filter, Fin.forall_iff, and_assoc]
  exact Iff.rfl

/-- An instance with a certificate that passes the check is well formed and has a feasible
schedule: the start times that the certificate lists. -/
private theorem check_sound (i : SchedulingToMinimizeWeightedCompletionTimeInstance) (c : List ℕ)
    (h : check (i, c) = true) :
    WellFormed i ∧ SchedulingToMinimizeWeightedCompletionTimeFeasible i := by
  obtain ⟨hw, hcap, hK⟩ := (check_iff i c).1 h
  refine ⟨hw, start i c, fun u => ?_, hK⟩
  -- The tasks that run at `u` all run at the latest start among them.
  obtain he | hne := (running i (start i c) u).eq_empty_or_nonempty
  · simp [he]
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image _ (start i c) hne
  refine (Finset.card_le_card fun j hj => ?_).trans (hcap t)
  have := hmax j hj
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and] at ht hj ⊢
  omega

/-- A well-formed instance with a feasible schedule has a certificate that passes the check, the
list of the start times, of encoded length at most `n (2 n + 1)`, where `n` is the encoded length of
the instance. -/
private theorem exists_certificate (i : SchedulingToMinimizeWeightedCompletionTimeInstance)
    (h : WellFormed i ∧ SchedulingToMinimizeWeightedCompletionTimeFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤
      (Polynomial.X * (2 * Polynomial.X + 1)).eval (bitEncode i).length := by
  obtain ⟨hw, σ, hcap, hK⟩ := h
  have hσ : start i (List.ofFn σ) = σ := funext fun t => by
    rw [start, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  refine ⟨List.ofFn σ, (check_iff _ _).2 ⟨hw, by rw [hσ]; exact ⟨fun t => hcap _, hK⟩⟩, ?_⟩
  have hi : (bitEncode i).length =
      2 * i.1.size + 1 + (2 * (bitEncode i.2.1).length + 1 + i.2.2.size) := by
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  have hn := length_le_length_bitEncode i.2.1
  -- Every start is at most the weighted completion of its task, hence at most `K`.
  have hle (t : Task i) : σ t ≤ i.2.2 :=
    calc σ t ≤ (σ t + taskLength i t) * weight i t :=
          (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (hw.2.1 _ (List.get_mem _ t)).2)
      _ ≤ weightedCompletionTime i σ :=
          Finset.single_le_sum (f := fun t => (σ t + taskLength i t) * weight i t)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      _ ≤ i.2.2 := hK
  refine (length_bitEncode_list_le (m := (bitEncode i).length) fun v hv => ?_).trans ?_
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hv
    have := Nat.size_le_size (hle t)
    rw [BinaryNatEncoding.length_bitEncode]
    omega
  · simp only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (by omega)

/-! ### Membership in NP -/

/-- **SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
theorem schedulingToMinimizeWeightedCompletionTime_mem_NP :
    schedulingToMinimizeWeightedCompletionTimeDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ SchedulingToMinimizeWeightedCompletionTimeFeasible i)
    (fun x => ?_) polyRaw_check check_sound _ exists_certificate
  unfold schedulingToMinimizeWeightedCompletionTimeDec
  cases bitDecode (α := SchedulingToMinimizeWeightedCompletionTimeInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTime
