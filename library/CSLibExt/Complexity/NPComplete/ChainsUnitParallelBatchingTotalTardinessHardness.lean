/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|ΣT_i` is NP-complete

Source:
P. Brucker, A. Gladky, H. Hoogeveen, M. Y. Kovalyov, C. N. Potts, T. Tautenhahn and
S. L. van de Velde, "Scheduling a batching machine", Journal of Scheduling 1 (1998), 31-54,
doi:10.1002/(SICI)1099-1425(199806)1:1<31::AID-JOS4>3.0.CO;2-R (the parallel batching model);
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
class "Parallel batching problems"
(`1|chains;p_i=1;p-batch;b<n|ΣT_i`, minimal NP-hard in the strong sense,
by reduction from the single machine problem `1|chains;p_i=1|ΣT_i`);
J. Y.-T. Leung and G. H. Young, "Minimizing total tardiness on a single machine with
precedence constraints", ORSA Journal on Computing 2 (1990), 346-352,
doi:10.1287/ijoc.2.4.346 (`1|chains, p_j = 1|ΣT_j`).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardinessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ChainsUnitTaskTardinessHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|ΣT_i` is NP-complete

INSTANCE: `n` jobs, each with unit processing time `p_i = 1` and a due date `d_i`, to be
processed in batches on a single machine; a batch capacity `b ∈ ℤ⁺` with `b < n`; a precedence
relation on the jobs consisting of chains (every job has at most one immediate predecessor and
at most one immediate successor): if `i` precedes `j`, then `j` cannot start before `i` is
completed; and a bound `K`. QUESTION: is there a feasible schedule whose total tardiness
`Σ_i T_i` is at most `K`, where `T_i = max(0, C_i - d_i)` for the completion time `C_i` of job
`i`?

Parallel batching (Brucker et al. 1998; Brucker and Knust): the jobs are processed on a single
machine in batches of at most `b` jobs, one batch after another; all jobs of a batch start and
complete at the same time, and the processing time of a batch is the largest processing time of
its jobs, here `1`. A schedule is given by the start time `σ(t)` of the batch of each job `t`:
the jobs with the same start time form one batch, which occupies `[σ(t), σ(t) + 1)`, so batches
with different integral start times do not overlap, and a batch holds at most `b` jobs. For a
fixed sequence of batches the earliest start times are integral and no later than any other
start times, so integral start times lose no generality. The bounded case `b < n` (`n` jobs) is
part of the instance class.

The instance extends that of `1|chains, p_j = 1|ΣT_j` (`ChainsUnitTaskTardinessDefs`, the case
of a single job per time slot, `b = 1`) by the batch capacity `b`; that module's job data (length,
weight and due date of each job), precedence relation (the listed pairs `(t, t')` with `t`
preceding `t'`) and well-formedness (unit lengths and unit weights, positive due dates and
positive `K`, a strict partial order that is chain-like) are reused unchanged, and `WellFormed`
adds `0 < b < n`. The tardiness sum is written as in that module, over the late jobs, with the
weights, all `1`. Binary encoding of all numbers (the problem is NP-complete in the strong
sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module gives a polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`).
Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardinessMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardiness

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open PrecedenceUnitTaskTardiness (PrecedenceUnitTaskTardinessInstance Prec
  PrecedenceUnitTaskTardinessFeasible)
open SequencingToMinimizeWeightedTardiness (Task taskLength)

/-! ### One job per batch -/

-- With unit jobs and the capacity `1`, the batch schedules are the one-processor schedules.
private theorem capacity_one {i : PrecedenceUnitTaskTardinessInstance} (hn : 1 < i.1.1.length) :
    WellFormed (i, 1) ∧ ChainsUnitParallelBatchingTotalTardinessFeasible (i, 1) ↔
      ChainsUnitTaskTardiness.WellFormed i ∧ PrecedenceUnitTaskTardinessFeasible i := by
  refine (and_congr_left' (and_iff_left ⟨one_pos, hn⟩)).trans (and_congr_right fun hi =>
    exists_congr fun σ => and_congr_left fun _ =>
      ⟨fun h => ⟨fun a b hab => ?_, fun t t' h' => ?_⟩, fun h u => ?_⟩)
  · exact Finset.card_le_one.1 (h (σ b)) a (by simpa using hab) b (by simp)
  · rw [taskLength, (hi.1.2.1 _ (List.get_mem _ t')).1]
    exact h'
  · exact Finset.card_le_one.2 fun a ha b hb =>
      h.1 ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)

/-! ### At most one job -/

-- Without precedence pairs, a well-formed instance is a yes-instance if its jobs are on time when
-- job `t`, counted from `0`, starts at time `t`.
private theorem yes_iff_of_nil {J : List (ℕ × ℕ × ℕ)} {K : ℕ}
    (hd : (∀ x ∈ J, 0 < x.2.2) → ∀ t : Fin J.length, (t : ℕ) < (J.get t).2.2) :
    ChainsUnitTaskTardiness.WellFormed ((J, K), []) ∧
        PrecedenceUnitTaskTardinessFeasible ((J, K), []) ↔
      (∀ x ∈ J, x.1 = 1 ∧ x.2.1 = 1 ∧ 0 < x.2.2) ∧ 0 < K := by
  constructor
  · rintro ⟨⟨⟨⟨hp, hK⟩, hu, -⟩, -⟩, -⟩
    exact ⟨fun x hx => ⟨(hu x hx).1, (hu x hx).2, (hp x hx).2.2⟩, hK⟩
  · rintro ⟨h, hK⟩
    have hP (t t' : Task (J, K)) : ¬ Prec ((J, K), []) t t' := List.not_mem_nil
    have hl (t : Task (J, K)) : taskLength (J, K) t = 1 := (h _ (List.get_mem J t)).1
    refine ⟨⟨⟨⟨fun x hx => ?_, hK⟩, fun x hx => ⟨(h x hx).1, (h x hx).2.1⟩, by simp,
      { irrefl := fun t => hP t t, trans := fun t t' _ h' => (hP t t' h').elim }⟩,
      fun t a _ ha => (hP a t ha.1).elim, fun t a _ ha => (hP t a ha.1).elim⟩,
      fun t => t, ⟨Fin.val_injective, fun t t' h' => ?_⟩, fun t t' h' => (hP t t' h').elim, ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := h x hx
      omega
    · rw [hl]
      exact h'
    · rw [Finset.filter_false_of_mem fun t _ => ?_]
      · simp
      · rw [hl]
        exact not_lt.2 (hd (fun x hx => (h x hx).2.2) t)

-- For `n ≤ 1` jobs there is no capacity `0 < b < n`, so add two jobs, due at time `3`. A listed
-- pair makes such an instance malformed, and as a loop it still does.
private def pad (i : PrecedenceUnitTaskTardinessInstance) : PrecedenceUnitTaskTardinessInstance :=
  ((i.1.1 ++ List.replicate 2 (1, 1, 3), i.1.2), i.2.map fun _ => (0, 0))

private theorem pad_correct {i : PrecedenceUnitTaskTardinessInstance} (hn : i.1.1.length ≤ 1) :
    ChainsUnitTaskTardiness.WellFormed (pad i) ∧ PrecedenceUnitTaskTardinessFeasible (pad i) ↔
      ChainsUnitTaskTardiness.WellFormed i ∧ PrecedenceUnitTaskTardinessFeasible i := by
  obtain ⟨⟨J, K⟩, _ | ⟨e, E⟩⟩ := i
  · change J.length ≤ 1 at hn
    simp only [pad, List.map_nil]
    rw [yes_iff_of_nil, yes_iff_of_nil]
    · simp [or_imp, forall_and]
    · intro hJ t
      have := hJ _ (List.get_mem _ t)
      omega
    · intro hJ t
      have ht := t.isLt
      have h₀ := hJ _ (List.get_mem _ t)
      by_cases h : (t : ℕ) < J.length
      · omega
      · simp only [List.length_append, List.length_replicate] at ht
        simp only [List.get_eq_getElem, List.getElem_append_right (not_lt.1 h),
          List.getElem_replicate]
        omega
  · have loop {j : PrecedenceUnitTaskTardinessInstance}
        (hj : ChainsUnitTaskTardiness.WellFormed j) : (0, 0) ∉ j.2 :=
      fun h => hj.1.2.2.2.irrefl ⟨0, (hj.1.2.2.1 _ h).1⟩ h
    refine iff_of_false (fun h => loop h.1 (by simp [pad])) fun h => loop h.1 ?_
    have := h.1.1.2.2.1 e List.mem_cons_self
    have he : e = (0, 0) := Prod.ext (by omega) (by omega)
    exact he ▸ List.mem_cons_self

/-! ### The reduction -/

-- The batching instance, with the capacity `1`.
private def toBatching (i : PrecedenceUnitTaskTardinessInstance) :
    ChainsUnitParallelBatchingTotalTardinessInstance :=
  (if 1 < i.1.1.length then i else pad i, 1)

private theorem toBatching_correct (i : PrecedenceUnitTaskTardinessInstance) :
    WellFormed (toBatching i) ∧ ChainsUnitParallelBatchingTotalTardinessFeasible (toBatching i) ↔
      ChainsUnitTaskTardiness.WellFormed i ∧ PrecedenceUnitTaskTardinessFeasible i := by
  unfold toBatching
  split_ifs with hn
  · exact capacity_one hn
  · exact (capacity_one (by simp [pad])).trans (pad_correct (not_lt.1 hn))

private theorem polyRaw_toBatching : PolyRaw toBatching := by
  have hJ : PolyRaw fun i : PrecedenceUnitTaskTardinessInstance => i.1.1 :=
    PolyRaw.fst.comp PolyRaw.fst
  have hpad : PolyRaw pad := ((hJ.append (.const _)).pair (PolyRaw.fst.comp PolyRaw.snd)).pair
    (PolyRaw.listMap PolyRaw.snd (.const _))
  exact ((PolyRaw.ite (((PolyRaw.const 1).pair (hJ.comp PolyRaw.length)).comp PolyRaw.natLt)
    PolyRaw.id hpad).pair (PolyRaw.const 1)).congr fun i => by simp [toBatching]

/-- **SAT reduces to PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|ΣT_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification (reduction from
`1|chains;p_i=1|ΣT_i`, Leung and Young 1990). -/
public theorem satDec_polyManyOneRed_chainsUnitParallelBatchingTotalTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chainsUnitParallelBatchingTotalTardinessDec := by
  have hc : PolyCanonical PrecedenceUnitTaskTardinessInstance :=
    have hn := polyCanonical_nat
    polyCanonical_prod (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn
      (polyCanonical_prod hn hn))) hn) (polyCanonical_list (polyCanonical_prod hn hn))
  have hd : FrameLoop.PolyDecodable PrecedenceUnitTaskTardinessInstance :=
    have hn := FrameLoop.polyDecodable_nat
    FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_prod hn (FrameLoop.polyDecodable_prod hn hn))) hn)
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod hn hn))
  refine ChainsUnitTaskTardiness.satDec_polyManyOneRed_chainsUnitTaskTardiness.trans
    ⟨_, (PolyRaw.decodeElim hc hd polyRaw_toBatching ((([], 0), []), 0)).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := PrecedenceUnitTaskTardinessInstance) x with
  | none =>
    simp [ChainsUnitTaskTardiness.chainsUnitTaskTardinessDec,
      chainsUnitParallelBatchingTotalTardinessDec, hx, WellFormed]
  | some i =>
    simp only [ChainsUnitTaskTardiness.chainsUnitTaskTardinessDec,
      chainsUnitParallelBatchingTotalTardinessDec, hx, Function.comp_apply, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.2 (toBatching_correct i).symm

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardiness
