/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitJobShopDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Three-processor unit-time job-shop scheduling belongs to NP

A certificate lists the start times of the tasks, one list per job in input order. The check goes
over all pairs of tasks, each with its job and its position in that job. Since lengths are one,
comparisons of start times suffice both for non-overlap and for the deadline.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded data -/

-- The tasks of an instance: `((j, k), (l, p))` is task `k` of job `j`, of length `l`, on
-- processor `p`.
private def tasks (i : JobShopSchedulingInstance) : List ((ℕ × ℕ) × ℕ × ℕ) :=
  i.2.1.zipIdx.flatMap fun job => job.1.zipIdx.map fun t => ((job.2, t.2), t.1)

-- The start time that `c` lists for task `t.2` of job `t.1`, or `0` if it lists none.
private def start (c : List (List ℕ)) (t : ℕ × ℕ) : ℕ := (c.getD t.1 []).getD t.2 0

-- There are three processors, a positive deadline and no empty job. Each task has length `1`, runs
-- on processor `1`, `2` or `3` and starts before the deadline. No two tasks share a processor and a
-- start time, and the next task of a job, if any, starts later and on another processor.
private def check (z : JobShopSchedulingInstance × List (List ℕ)) : Bool :=
  decide (z.1.1 = 3) && decide (0 < z.1.2.2) && z.1.2.1.all (fun job => !job.isEmpty) &&
    (tasks z.1).all fun t => decide (t.2.1 = 1) && decide (0 < t.2.2) && decide (t.2.2 < 4) &&
      decide (start z.2 t.1 < z.1.2.2) && (tasks z.1).all fun u =>
        (decide (t.1 = u.1) ||
          !(decide (t.2.2 = u.2.2) && decide (start z.2 t.1 = start z.2 u.1))) &&
        (!decide (u.1 = (t.1.1, t.1.2 + 1)) ||
          !decide (t.2.2 = u.2.2) && decide (start z.2 t.1 < start z.2 u.1))

-- Every entry of `tasks i` satisfies `P` exactly when the entry of each task `t : Task i` does.
private theorem forall_tasks {i : JobShopSchedulingInstance} {P : (ℕ × ℕ) × ℕ × ℕ → Prop} :
    (∀ t ∈ tasks i, P t) ↔ ∀ t : Task i, P ((t.1, t.2), taskLength i t, taskProcessor i t) := by
  simp only [tasks, List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?,
    List.getElem?_eq_some_iff]
  constructor
  · rintro h ⟨j, k⟩
    exact h _ ⟨(_, _), ⟨j.2, rfl⟩, (_, _), ⟨k.2, rfl⟩, rfl⟩
  · rintro h _ ⟨⟨_, j⟩, ⟨hj, hj'⟩, ⟨_, k⟩, ⟨hk, hk'⟩, rfl⟩
    dsimp only at hj hj' hk hk'
    subst hj' hk'
    exact h ⟨⟨j, hj⟩, ⟨k, hk⟩⟩

/-! ### Soundness -/

private theorem check_sound {i : JobShopSchedulingInstance} {c : List (List ℕ)}
    (h : check (i, c) = true) : RestrictedWellFormed i ∧ JobShopSchedulingFeasible i := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, forall_tasks, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_false_iff_not,
    List.isEmpty_eq_false_iff, Prod.mk.injEq] at h
  obtain ⟨⟨⟨h3, hD⟩, hne⟩, h⟩ := h
  have hl (t : Task i) : taskLength i t = 1 := (h t).1.1.1.1
  have hu : ∀ job ∈ i.2.1, ∀ t ∈ job, t.1 = 1 := by
    simp only [List.forall_mem_iff_getElem]
    exact fun j hj k hk => hl ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
  have hs (t u : Task i) (hj : u.1.1 = t.1) (hk : u.2.1 = t.2 + 1) :=
    ((h t).2 u).2.resolve_left (not_not.mpr ⟨hj, hk⟩)
  refine ⟨⟨⟨⟨by omega, hne, ?_, ?_, hD⟩, h3, 1, hu⟩, hu⟩, fun t => start c (t.1, t.2),
    ?_, fun t u _ hlt => ?_, fun j k k' hk => ?_, fun j k _ => ?_⟩
  · simp only [List.forall_mem_iff_getElem]
    intro j hj k hk
    have := (h ⟨⟨j, hj⟩, ⟨k, hk⟩⟩).1.1
    exact ⟨this.1.2, h3 ▸ Nat.le_of_lt_succ this.2⟩
  · simp only [List.forall_mem_iff_getElem, List.isChain_iff_getElem]
    exact fun j hj k hk =>
      (hs ⟨⟨j, hj⟩, ⟨k, Nat.lt_of_succ_lt hk⟩⟩ ⟨⟨j, hj⟩, ⟨k + 1, hk⟩⟩ rfl rfl).1
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hp ht
    obtain ⟨hj, hk⟩ := ((h _).2 _).1.resolve_right fun hn => hn hp ht
    obtain rfl := Fin.ext hj
    exact congrArg _ (Fin.ext hk)
  · rw [hl]; exact hlt
  · rw [hl]; exact (hs ⟨j, k⟩ ⟨j, k'⟩ rfl hk).2
  · rw [hl]; exact (h ⟨j, k⟩).1.2

/-! ### Completeness -/

-- A yes-instance has an accepted certificate, the start times of a schedule, of encoded length at
-- most `n * (2 * (n * (2 * n + 1)) + 1)`, where `n` is the encoded length of the instance.
private theorem check_complete {i : JobShopSchedulingInstance}
    (h : RestrictedWellFormed i ∧ JobShopSchedulingFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤
      (bitEncode i).length * (2 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 1) := by
  obtain ⟨⟨⟨⟨-, hne, hp, hc, hD⟩, h3, -⟩, hu⟩, σ, hinj, -, hstep, hend⟩ := h
  have hl (t : Task i) : taskLength i t = 1 := hu _ (List.get_mem _ _) _ (List.get_mem _ _)
  simp only [hl] at hstep hend
  have hd (n : ℕ) (j) (k : Fin (i.2.1.get j).length) (hk : k + 1 + n = (i.2.1.get j).length) :
      σ ⟨j, k⟩ < i.2.2 := by
    induction n generalizing k with
    | zero => exact hend j k hk
    | succ n ih =>
      have := hstep j k ⟨k + 1, by omega⟩ rfl
      have := ih ⟨k + 1, by omega⟩ (by dsimp only; omega)
      omega
  have hσ (t : Task i) : σ t < i.2.2 := hd _ t.1 t.2 (Nat.add_sub_of_le t.2.2)
  let c := List.ofFn fun j => List.ofFn fun k => σ ⟨j, k⟩
  have hs (t : Task i) : start c (t.1, t.2) = σ t := by simp [start, c]
  refine ⟨c, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, forall_tasks, decide_eq_true_eq,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_false_iff_not,
      List.isEmpty_eq_false_iff, Prod.mk.injEq, hs]
    refine ⟨⟨⟨h3, hD⟩, hne⟩, fun t => ⟨⟨⟨⟨hl t, ?_⟩, ?_⟩, hσ t⟩, fun u => ⟨?_, ?_⟩⟩⟩
    · exact (hp _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)).1
    · exact Nat.lt_succ_of_le (h3 ▸ (hp _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)).2)
    · refine or_iff_not_imp_left.mpr fun h hp ht => h ?_
      rw [hinj t u hp ht]
      exact ⟨rfl, rfl⟩
    · refine or_iff_not_imp_left.mpr fun h => ?_
      obtain ⟨hj, hk⟩ := not_not.mp h
      obtain ⟨j, k⟩ := t
      obtain ⟨j', k', hk'⟩ := u
      obtain rfl : j = j' := Fin.ext hj.symm
      obtain rfl : k' = k + 1 := hk
      exact ⟨List.isChain_iff_getElem.mp (hc _ (List.get_mem _ j)) k hk', hstep _ k _ rfl⟩
  · have h₁ := PolyRaw.length_encode_snd_le i
    have h₂ := PolyRaw.length_encode_fst_le i.2
    have h₃ := PolyRaw.length_encode_snd_le i.2
    refine (PolyRaw.length_encode_list_le c _ fun r hr => ?_).trans (Nat.mul_le_mul_right _ ?_)
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun a ha => ?_).trans
        (Nat.mul_le_mul_right _ ?_)
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
        exact (PolyRaw.length_encode_nat_mono (hσ _).le).trans (h₃.trans h₁)
      · have := PolyRaw.length_le_encode_list (i.2.1.get j)
        have := PolyRaw.length_encode_mem_le (List.get_mem i.2.1 j)
        rw [List.length_ofFn]
        omega
    · have := PolyRaw.length_le_encode_list i.2.1
      rw [List.length_ofFn]
      omega

/-! ### Membership -/

/-- **JOB-SHOP SCHEDULING belongs to NP with `m = 3` processors when every task has length `1`
(`J3|p_ij=1|C_max`).** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem threeProcessorUnitJobShop_mem_NP :
    threeProcessorUnitJobShopDec ∈ Cslib.Complexity.NP := by
  classical
  have hV : PolyRaw check := by
    unfold check tasks start
    fun_prop
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => RestrictedWellFormed i ∧ JobShopSchedulingFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod cn cn))) cn))
    (polyDecodable_prod dn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod dn dn))) dn))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (fun x => ?_) hV (fun _ _ => check_sound)
    (Polynomial.X * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1)) fun i h => ?_
  · unfold threeProcessorUnitJobShopDec
    cases bitDecode (α := JobShopSchedulingInstance) x <;> simp
  · simpa using check_complete h

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop
