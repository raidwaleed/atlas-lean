/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# NP membership for parallel batching with chain precedence and total tardiness

A certificate lists the start time of each job. The check asks that the instance is well formed,
that the list has one entry per job, that no start time occurs more than `b` times, that every
precedence pair starts in order, and that the total tardiness is at most `K`. A schedule of a
well-formed instance with total tardiness at most `K` starts each job no later than its due date
plus `K`, so a yes-instance with `ℓ` bits has an accepted certificate of at most `ℓ (2 ℓ + 1)`
bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardiness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open SequencingToMinimizeWeightedTardiness (Task taskLength weight deadline)
open PrecedenceUnitTaskTardiness (Prec)
open ChainsUnitTaskTardiness (ImmediatePredecessor)

/-! ### The check on decoded instances and start times -/

private abbrev Instance := ChainsUnitParallelBatchingTotalTardinessInstance

-- The pair `p` is in `E`, and no job `c` in `J` lies between its two jobs.
private def direct (E : List (ℕ × ℕ)) (J : List ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p ∈ E) && J.all fun c => !(decide ((p.1, c) ∈ E) && decide ((c, p.2) ∈ E))

-- On the jobs in `J`, the pairs in `E` form a strict partial order in which every job has at most
-- one immediate predecessor and at most one immediate successor.
private def chains (E : List (ℕ × ℕ)) (J : List ℕ) : Bool :=
  J.all fun a => !decide ((a, a) ∈ E) && J.all fun b => J.all fun c =>
    (!(decide ((a, b) ∈ E) && decide ((b, c) ∈ E)) || decide ((a, c) ∈ E)) &&
    (!(direct E J (b, a) && direct E J (c, a)) || decide (b = c)) &&
    (!(direct E J (a, b) && direct E J (a, c)) || decide (b = c))

-- The instance is well formed.
private def inputOk (i : Instance) : Bool :=
  i.1.1.1.all (fun j => decide (0 < j.1) && decide (0 < j.2.1) && decide (0 < j.2.2)) &&
    decide (0 < i.1.1.2) && i.1.1.1.all (fun j => decide (j.1 = 1) && decide (j.2.1 = 1)) &&
    i.1.2.all (fun p => decide (p.1 < i.1.1.1.length) && decide (p.2 < i.1.1.1.length)) &&
    chains i.1.2 (List.range i.1.1.1.length) && decide (0 < i.2) && decide (i.2 < i.1.1.1.length)

-- The instance `i` is well formed, and the start times `s` give a schedule of it that keeps to the
-- batch capacity, the precedence pairs and the bound on the total tardiness.
private def check (i : Instance) (s : List ℕ) : Bool :=
  inputOk i && decide (s.length = i.1.1.1.length) &&
    s.all (fun u => decide (s.count u ≤ i.2)) &&
    i.1.2.all (fun p => decide (s.getD p.1 0 < s.getD p.2 0)) &&
    decide (((i.1.1.1.zip s).map fun q => q.2 + 1 - q.1.2.2).sum ≤ i.1.1.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip

private theorem polyCheck : PolyRaw fun z : Instance × List ℕ => check z.1 z.2 := by
  simp only [check, inputOk, chains, direct, List.count_eq_length_filter, beq_eq_decide]
  fun_prop

/-! ### Relating the check to the model -/

variable {i : Instance}

private theorem inputOk_iff : inputOk i = true ↔ WellFormed i := by
  have ho : IsStrictOrder (Task i.1.1) (Prec i.1) ↔ (∀ a, ¬Prec i.1 a a) ∧
      ∀ a b c, Prec i.1 a b → Prec i.1 b c → Prec i.1 a c :=
    ⟨fun h => ⟨h.irrefl, h.trans⟩, fun h => { irrefl := h.1, trans := h.2 }⟩
  simp only [inputOk, chains, direct, WellFormed, ChainsUnitTaskTardiness.WellFormed,
    PrecedenceUnitTaskTardiness.WellFormed, SequencingToMinimizeWeightedTardiness.WellFormed, ho,
    ChainsUnitTaskTardiness.IsChainLike, ImmediatePredecessor, Prec, Fin.forall_iff, Fin.ext_iff,
    List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, decide_eq_true_eq, ← imp_iff_not_or, and_imp, forall_and, and_assoc]

-- Every job of a well-formed instance has length and weight `1`.
private theorem units (hw : WellFormed i) (t : Task i.1.1) :
    taskLength i.1.1 t = 1 ∧ weight i.1.1 t = 1 :=
  hw.1.1.2.1 _ (List.get_mem _ t)

-- The total tardiness of a well-formed instance, as a sum over all jobs.
private theorem charge_eq (hw : WellFormed i) (σ : Task i.1.1 → ℕ) :
    (∑ t ∈ Finset.univ.filter (fun t => deadline i.1.1 t < σ t + taskLength i.1.1 t),
      (σ t + taskLength i.1.1 t - deadline i.1.1 t) * weight i.1.1 t) =
    ∑ t, (σ t + 1 - deadline i.1.1 t) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(units hw t).1, (units hw t).2, Nat.mul_one]
  split <;> omega

-- The check accepts the start times `σ` exactly when the instance is well formed and `σ` is a
-- schedule as in `ChainsUnitParallelBatchingTotalTardinessFeasible`.
private theorem check_ofFn (σ : Task i.1.1 → ℕ) : check i (List.ofFn σ) = true ↔ WellFormed i ∧
    (∀ u, (Finset.univ.filter fun t => σ t = u).card ≤ i.2) ∧
    (∀ t t', Prec i.1 t t' → σ t + taskLength i.1.1 t ≤ σ t') ∧
    ∑ t ∈ Finset.univ.filter (fun t => deadline i.1.1 t < σ t + taskLength i.1.1 t),
      (σ t + taskLength i.1.1 t - deadline i.1.1 t) * weight i.1.1 t ≤ i.1.1.2 := by
  have hs : ((i.1.1.1.zip (List.ofFn σ)).map fun q => q.2 + 1 - q.1.2.2).sum =
      ∑ t, (σ t + 1 - deadline i.1.1 t) := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp) (by simp [deadline]))
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, inputOk_iff,
    List.length_ofFn, and_true, and_assoc, hs, List.count_ofFn]
  refine and_congr_right fun hw => ?_
  rw [charge_eq hw]
  refine and_congr ⟨fun h u => ?_, fun h u _ => h u⟩ (and_congr_left' ⟨fun h t t' ht => ?_,
    fun h p hp => ?_⟩)
  · by_cases hu : u ∈ List.ofFn σ
    · exact h u hu
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ ht =>
        hu (List.mem_ofFn.mpr ⟨t, ht⟩))]
      exact Nat.zero_le _
  · simpa [(units hw t).1] using h _ ht
  · obtain ⟨h₁, h₂⟩ := hw.1.1.2.2.1 p hp
    simpa [h₁, h₂, (units hw _).1] using h ⟨p.1, h₁⟩ ⟨p.2, h₂⟩ hp

private theorem sound {s : List ℕ} (h : check i s = true) :
    WellFormed i ∧ ChainsUnitParallelBatchingTotalTardinessFeasible i := by
  have hl : s.length = i.1.1.1.length := by simp_all [check]
  have hs : s = List.ofFn fun t : Task i.1.1 => s.getD t 0 :=
    List.ext_getElem (by simp [hl]) (by simp +contextual)
  rw [hs] at h
  exact ((check_ofFn _).mp h).imp_right fun h => ⟨_, h⟩

-- For a well-formed instance with `ℓ` bits, the list of the start times of a feasible schedule
-- passes the check and has at most `ℓ (2 ℓ + 1)` bits.
private theorem complete (hw : WellFormed i)
    (hf : ChainsUnitParallelBatchingTotalTardinessFeasible i) :
    ∃ s, check i s = true ∧
      (bitEncode s).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨σ, hσ⟩ := hf
  have hsum := hσ.2.2
  refine ⟨_, (check_ofFn σ).mpr ⟨hw, hσ⟩, (PolyRaw.length_encode_list_le _ _ fun a ha => ?_).trans
    (Nat.mul_le_mul_right _ ?_)⟩
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
    rw [charge_eq hw] at hsum
    have ht : σ t ≤ deadline i.1.1 t + i.1.1.2 := by
      have := (Finset.single_le_sum (f := fun t => σ t + 1 - deadline i.1.1 t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans hsum
      omega
    have hd := PolyRaw.length_encode_mem_le (List.get_mem i.1.1.1 t)
    refine (PolyRaw.length_encode_nat_mono ht).trans ((PolyRaw.length_encode_add_le _ _).trans ?_)
    simp only [PolyRaw.length_encode_prod, deadline] at hd ⊢
    omega
  · have := PolyRaw.length_le_encode_list i.1.1.1
    simp only [PolyRaw.length_encode_prod, List.length_ofFn]
    omega

/-- **PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|ΣT_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem chainsUnitParallelBatchingTotalTardiness_mem_NP :
    chainsUnitParallelBatchingTotalTardinessDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have hp := polyCanonical_prod hn hn
  have hd := polyDecodable_nat
  have hq := polyDecodable_prod hd hd
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_prod (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod hn hp)) hn) (polyCanonical_list hp)) hn)
    (polyDecodable_prod (polyDecodable_prod (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod hd hq)) hd) (polyDecodable_list hq)) hd)
    (polyCanonical_list hn) (polyDecodable_list hd)
    (P := fun i => WellFormed i ∧ ChainsUnitParallelBatchingTotalTardinessFeasible i) (fun x => ?_)
    polyCheck (fun _ _ => sound) (Polynomial.X * (2 * Polynomial.X + 1)) fun i ⟨hw, hf⟩ => by
      simpa using complete hw hf
  cases hx : bitDecode (α := Instance) x <;>
    simp [chainsUnitParallelBatchingTotalTardinessDec, hx]

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardiness
