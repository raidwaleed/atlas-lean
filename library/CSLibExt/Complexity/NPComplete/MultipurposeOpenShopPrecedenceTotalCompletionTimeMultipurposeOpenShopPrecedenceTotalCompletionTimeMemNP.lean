/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceTotalCompletionTimeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Membership in NP for `OMPM|prec; p_ij = 1|ΣC_i`

`multipurposeOpenShopPrecedenceTotalCompletionTime_mem_NP` uses a certificate with two parts: a list
with one number per job, which bounds the completion time of that job and whose sum is at most the
bound `K`, and a table of start times and machines, one row per job and one entry per stage. The
certificate built from a feasible schedule lists the completion times themselves. Its start times
are below `K` because the total completion time is at most `K`.

## Bounds from an earlier proof

An earlier proof in this file, at commit `10735b42e767408ec9523d2e249e9376727843c5`, also gave two
bounds that the proof below does not need and does not repeat. Let `n` be the number of jobs and
`r` the number of stages.

* Replace every start time of a schedule by the number of distinct start times below it. This keeps
  their order, so with the same machines the result is again a schedule. Its start times are below
  `n * r`, and each of its completion times is at most the old one and at most `n * r`
  (lines 580–592 there).
* That proof used a longer certificate: indices with unary counts, the machines and new start
  times, and all pairs `(j, t)` with `t` below the new completion time of job `j`. If the old total
  completion time is at most `K`, its encoding has length at most `100 * (L + 1) ^ 5`, where `L` is
  the length of any bit string that decodes to the instance (lines 710–714 and 852 there). This is
  not the bound `12 * (L + 1) ^ 3` below, which is for the two-part certificate above and takes `L`
  to be the length of the instance's own encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceTotalCompletionTime

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MultipurposeFlowShopPrecedenceMakespan (MultipurposeFlowShopPrecedenceMakespanInstance
  WellFormed Job Stage completionTime StagesWellFormed PrecedenceWellFormed Prec)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule IsMPMOpenShopPrecedenceSchedule)

private abbrev Input := MultipurposeFlowShopPrecedenceMakespanInstance
private abbrev Cert := List ℕ × List (List (ℕ × ℕ))

/-! ### The check on decoded values -/

private abbrev SameSet (A B : List ℕ) : Prop := (∀ k ∈ A, k ∈ B) ∧ ∀ k ∈ B, k ∈ A

/-- The clauses of `WellFormed` in terms of lists only. -/
private abbrev InstanceCheck (x : Input) : Prop :=
  x.2.1 ≠ [] ∧ (∀ M ∈ x.2.1, M ≠ [] ∧ ∀ k ∈ M, k < x.1) ∧
    (x.2.1.Pairwise fun A B => (!decide (SameSet A B)) = true) ∧
    (∀ job ∈ x.2.2.1, job.length = x.2.1.length ∧ ∀ p ∈ job, p = 1) ∧
    (∀ p ∈ x.2.2.2.1, p.1 < x.2.2.1.length ∧ p.2 < x.2.2.1.length ∧ p.1 ≠ p.2) ∧
    ∀ p ∈ x.2.2.2.1, ∀ q ∈ x.2.2.2.1, p.2 = q.1 → (p.1, q.2) ∈ x.2.2.2.1

/-- The start time and the machine of the operation of job `i` at stage `s`. -/
private abbrev cell (c : Cert) (i s : ℕ) : ℕ × ℕ := (c.2.getD i []).getD s (0, 0)

/-- The operations of job `i` at stage `s` and of job `j` at stage `t` are the same, or belong to
different jobs and run on different machines, or start at different times; and the first one starts
earlier than the second if job `i` precedes job `j`. -/
private abbrev PairCheck (x : Input) (c : Cert) (i s j t : ℕ) : Prop :=
  (i = j ∧ s = t ∨ i ≠ j ∧ (cell c i s).2 ≠ (cell c j t).2 ∨
      (cell c i s).1 ≠ (cell c j t).1) ∧
    ((i, j) ∈ x.2.2.2.1 → (cell c i s).1 < (cell c j t).1)

private abbrev Accept (x : Input) (c : Cert) : Prop :=
  InstanceCheck x ∧ c.1.length = x.2.2.1.length ∧ c.1.sum ≤ x.2.2.2.2 ∧
    ∀ i ∈ List.range x.2.2.1.length, ∀ s ∈ List.range x.2.1.length,
      ((cell c i s).2 < x.1 ∧ (cell c i s).2 ∈ x.2.1.getD s [] ∧
          (cell c i s).1 < c.1.getD i 0) ∧
        ∀ j ∈ List.range x.2.2.1.length, ∀ t ∈ List.range x.2.1.length, PairCheck x c i s j t

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.listPairwise

private theorem polyRaw_accept : PolyRaw fun z : Input × Cert => decide (Accept z.1 z.2) := by
  simp only [cell, ↓List.decide_forall_mem, ↓Bool.decide_and, ↓Bool.decide_or, ↓decide_implies,
    ↓decide_not, dite_eq_ite]
  fun_prop

/-! ### Correctness -/

private theorem instanceCheck_iff (x : Input) : InstanceCheck x ↔ WellFormed x := by
  have hs (A B : List ℕ) : (!decide (SameSet A B)) = true ↔ A.toFinset ≠ B.toFinset := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, Finset.Subset.antisymm_iff,
      Finset.subset_iff, List.mem_toFinset]
  simp only [InstanceCheck, hs, WellFormed, StagesWellFormed, PrecedenceWellFormed, List.Nodup,
    List.pairwise_map]
  constructor
  · rintro ⟨h₀, hM, hd, hj, hp, ht⟩
    exact ⟨⟨h₀, fun M h => (hM M h).2, hd⟩, fun M h => (hM M h).1, hj,
      fun q h => ⟨(hp q h).1, (hp q h).2.1⟩,
      { irrefl := fun _ h => (hp _ h).2.2 rfl, trans := fun _ _ _ h k => ht _ h _ k rfl }⟩
  · rintro ⟨⟨h₀, hM, hd⟩, hn, hj, hp, ho⟩
    refine ⟨h₀, fun M h => ⟨hn M h, hM M h⟩, hd, hj, fun q h => ⟨(hp q h).1, (hp q h).2, ?_⟩, ?_⟩
    · intro he
      refine ho.irrefl ⟨q.1, (hp q h).1⟩ ?_
      change (q.1, q.1) ∈ _
      nth_rw 2 [he]
      exact h
    · rintro ⟨i, j⟩ h ⟨_, k⟩ h' rfl
      exact ho.trans ⟨i, (hp _ h).1⟩ ⟨j, (hp _ h).2⟩ ⟨k, (hp _ h').2⟩ h h'

private theorem unit_disjoint (a b : ℕ) :
    Disjoint (Finset.Ico a (a + 1)) (Finset.Ico b (b + 1)) ↔ a ≠ b := by
  simp

private theorem finish_iff {n r : ℕ} (σ : Fin n → Fin r → ℕ) (j : Fin n) (d : ℕ) :
    completionTime (fun _ _ => 1) σ j ≤ d ↔ ∀ s, σ j s < d := by
  simp [completionTime, Finset.sup_le_iff]

/-- If the table of `c` holds the start times `σ` and the machines `a`, then every operation runs on
a machine of its stage and passes `PairCheck` against every operation exactly when `σ` and `a` form
a schedule that obeys the precedence constraints. -/
private theorem schedule_iff (x : Input) (c : Cert) (σ : Job x → Stage x → ℕ)
    (a : Job x → Stage x → Fin x.1)
    (h : ∀ (i : Job x) (s : Stage x), cell c i s = (σ i s, (a i s : ℕ))) :
    (∀ (i : Job x) (s : Stage x), (a i s : ℕ) ∈ x.2.1.getD s [] ∧
        ∀ (j : Job x) (t : Stage x), PairCheck x c i s j t) ↔
      IsMPMOpenShopPrecedenceSchedule x.1 x.2.1 x.2.2.2.1 σ a := by
  simp only [PairCheck, h, IsMPMOpenShopPrecedenceSchedule, IsMPMOpenShopSchedule, unit_disjoint,
    finish_iff, Prec, List.get_eq_getElem, List.getD_eq_getElem _ _ (Fin.isLt _), Fin.val_inj,
    ne_eq, Prod.mk.injEq]
  constructor
  · intro H
    refine ⟨⟨fun i s => (H i s).1, fun i s t ne => ?_, fun i s j t ne e => ?_⟩,
      fun i j hp t s => ((H i s).2 j t).2 hp⟩
    · have := ((H i s).2 i t).1
      tauto
    · have := ((H i s).2 j t).1
      tauto
  · rintro ⟨⟨hm, hj, ho⟩, hp⟩ i s
    refine ⟨hm i s, fun j t => ⟨?_, fun h => hp i j h t s⟩⟩
    by_cases e : i = j
    · subst e
      have := hj i s t
      tauto
    · have := ho i s j t
      tauto

private theorem sum_getD {n : ℕ} {l : List ℕ} (h : l.length = n) :
    ∑ j : Fin n, l.getD j 0 = l.sum := by
  subst h
  simp [← Fin.sum_univ_getElem]

private theorem sound {x : Input} {c : Cert} (h : Accept x c) :
    WellFormed x ∧ MultipurposeOpenShopPrecedenceTotalCompletionTimeFeasible x := by
  obtain ⟨hw, hl, hK, hc⟩ := h
  replace hc (i : Job x) (s : Stage x) := hc i (List.mem_range.mpr i.isLt) s
    (List.mem_range.mpr s.isLt)
  refine ⟨(instanceCheck_iff x).mp hw, fun i s => (cell c i s).1,
    fun i s => ⟨(cell c i s).2, (hc i s).1.1⟩, (schedule_iff x c _ _ fun _ _ => rfl).mp
      fun i s => ⟨(hc i s).1.2.1, fun j t => (hc i s).2 j (List.mem_range.mpr j.isLt) t
        (List.mem_range.mpr t.isLt)⟩, ?_⟩
  refine (Finset.sum_le_sum fun j _ => ?_).trans ((sum_getD hl).trans_le hK)
  exact (finish_iff _ j _).mpr fun s => (hc j s).1.2.2

/-- The completion times of a schedule and the table of its start times and machines. -/
private def certOf {x : Input} (σ : Job x → Stage x → ℕ) (a : Job x → Stage x → Fin x.1) : Cert :=
  (List.ofFn (completionTime (fun _ _ => 1) σ),
    List.ofFn fun i => List.ofFn fun s => (σ i s, (a i s : ℕ)))

private theorem complete {x : Input} {σ : Job x → Stage x → ℕ} {a : Job x → Stage x → Fin x.1}
    (hw : WellFormed x) (hs : IsMPMOpenShopPrecedenceSchedule x.1 x.2.1 x.2.2.2.1 σ a)
    (hK : ∑ j, completionTime (fun _ _ => 1) σ j ≤ x.2.2.2.2) : Accept x (certOf σ a) := by
  have hc (i : Job x) (s : Stage x) : cell (certOf σ a) i s = (σ i s, (a i s : ℕ)) := by
    simp [cell, certOf]
  have hz := (schedule_iff x _ σ a hc).mpr hs
  refine ⟨(instanceCheck_iff x).mpr hw, by simp [certOf], by simpa [certOf, List.sum_ofFn] using hK,
    fun i hi s ht => ?_⟩
  lift i to Job x using List.mem_range.mp hi
  lift s to Stage x using List.mem_range.mp ht
  refine ⟨?_, fun j hj t ht => (hz i s).2 ⟨j, List.mem_range.mp hj⟩ ⟨t, List.mem_range.mp ht⟩⟩
  rw [hc]
  refine ⟨(a i s).isLt, (hz i s).1, ?_⟩
  simpa [certOf] using (finish_iff σ i _).mp le_rfl s

/-- If the total completion time is at most the bound of the instance `x`, then the encoding of
`certOf σ a` has length at most `12 (L + 1) ^ 3`, where `L` is the length of the encoding of
`x`. -/
private theorem length_certOf_le {x : Input} {σ : Job x → Stage x → ℕ}
    {a : Job x → Stage x → Fin x.1} (hK : ∑ j, completionTime (fun _ _ => 1) σ j ≤ x.2.2.2.2) :
    (bitEncode (certOf σ a)).length ≤ 12 * ((bitEncode x).length + 1) ^ 3 := by
  have h₁ := PolyRaw.length_encode_prod x
  have h₂ := PolyRaw.length_encode_prod x.2
  have h₃ := PolyRaw.length_encode_prod x.2.2
  have h₄ := PolyRaw.length_encode_snd_le x.2.2.2
  have hr := PolyRaw.length_le_encode_list x.2.1
  have hn := PolyRaw.length_le_encode_list x.2.2.1
  generalize (bitEncode x).length = L at *
  replace hn : x.2.2.1.length ≤ L := by omega
  replace hr : x.2.1.length ≤ L := by omega
  have hC (j) : completionTime (fun _ _ => 1) σ j ≤ x.2.2.2.2 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hK
  have hc : (bitEncode (certOf σ a).1).length ≤ L * (2 * L + 1) := by
    refine (PolyRaw.length_encode_list_le _ L fun k hk => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hk
      have := PolyRaw.length_encode_nat_mono (hC j)
      omega
    · rw [certOf, List.length_ofFn]
      exact Nat.mul_le_mul_right _ hn
  have ht : (bitEncode (certOf σ a).2).length ≤ L * (2 * (L * (2 * (3 * L + 1) + 1)) + 1) := by
    refine (PolyRaw.length_encode_list_le _ (L * (2 * (3 * L + 1) + 1)) fun k hk => ?_).trans ?_
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
      refine (PolyRaw.length_encode_list_le _ (3 * L + 1) fun p hp => ?_).trans ?_
      · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp
        have hσ := PolyRaw.length_encode_nat_mono (((finish_iff σ i _).mp (hC i) s).le)
        have ha := PolyRaw.length_encode_nat_mono (a i s).isLt.le
        rw [PolyRaw.length_encode_prod]
        dsimp only
        omega
      · rw [List.length_ofFn]
        exact Nat.mul_le_mul_right _ hr
    · rw [certOf, List.length_ofFn]
      exact Nat.mul_le_mul_right _ hn
  rw [PolyRaw.length_encode_prod]
  nlinarith

/-- **`OMPM|prec; p_ij = 1|ΣC_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeOpenShopPrecedenceTotalCompletionTime_mem_NP :
    multipurposeOpenShopPrecedenceTotalCompletionTimeDec ∈ Cslib.Complexity.NP
    := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod c c)
  have dp := polyDecodable_list (polyDecodable_prod d d)
  have cl := polyCanonical_list (polyCanonical_list c)
  have dl := polyDecodable_list (polyDecodable_list d)
  refine mem_NP_of_polyRaw
    (P := fun x => WellFormed x ∧ MultipurposeOpenShopPrecedenceTotalCompletionTimeFeasible x)
    (polyCanonical_prod c (polyCanonical_prod cl (polyCanonical_prod cl (polyCanonical_prod cp c))))
    (polyDecodable_prod d (polyDecodable_prod dl (polyDecodable_prod dl (polyDecodable_prod dp d))))
    (polyCanonical_prod (polyCanonical_list c) (polyCanonical_list cp))
    (polyDecodable_prod (polyDecodable_list d) (polyDecodable_list dp)) (fun x => ?_)
    polyRaw_accept (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 12 * (Polynomial.X + 1) ^ 3) ?_
  · unfold multipurposeOpenShopPrecedenceTotalCompletionTimeDec
    cases bitDecode (α := Input) x <;> simp
  · rintro x ⟨hw, σ, a, hs, hK⟩
    exact ⟨certOf σ a, decide_eq_true (complete hw hs hK), by simpa using length_certOf_le hK⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceTotalCompletionTime
