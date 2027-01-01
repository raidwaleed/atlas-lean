/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TWO-MACHINE MULTIPURPOSE-MACHINE SCHEDULING WITH CHAINS AND UNIT TIMES, total tardiness
(`PMPM2|chains;p_i=1|ΣT_i`) is NP-complete

Source:
J. Y.-T. Leung and G. H. Young, "Minimizing total tardiness on a single machine with
precedence constraints", ORSA Journal on Computing 2 (1990), 346-352,
doi:10.1287/ijoc.2.4.346 (`1|chains, pⱼ = 1|∑ Tⱼ`);
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (multi-purpose
machines);
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
class "Multi-purpose machine problems" (`PMPM2|chains; p_i=1|ΣT_i`, minimal NP-hard in the
strong sense, as a single-machine problem).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardinessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ChainsUnitTaskTardinessHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# TWO-MACHINE MULTIPURPOSE-MACHINE SCHEDULING WITH CHAINS AND UNIT TIMES, total tardiness, is
NP-complete

INSTANCE: `m = 2` identical parallel machines; jobs `1, …, n`, each with processing time
`pᵢ = 1`, a nonempty set `μᵢ ⊆ {M₁, M₂}` of eligible machines and a due date `dᵢ ∈ ℤ₀⁺`;
precedence constraints that form a set of chains (every job has at most one immediate
predecessor and at most one immediate successor), where `i` preceding `j` means that `j` cannot
start before `i` is completed; and a bound `K ∈ ℤ₀⁺`. QUESTION: is there a schedule, every job on
one machine of its set, whose total tardiness `Σᵢ max(0, Cᵢ - dᵢ)` is at most `K`, where `Cᵢ` is
the completion time of job `i`?

This is `PMPM2|chains; p_i=1|ΣT_i` in the Brucker-Knust classification. When every job has the
machine set `{M₁}`, it is the single-machine problem `1|chains, p_j = 1|ΣT_j`
(`ChainsUnitTaskTardinessDefs`), which Leung and Young prove NP-hard in the strong sense; the
Brucker-Knust classification records this entry as minimal NP-hard in the strong sense for that
reason. The machines, jobs, machine sets and chains are those of `PMPM2|chains; p_i=1|C_max`
(`MultipurposeParallelTwoMachinesUnitChainsMakespanDefs`): an instance is that module's
instance (an MPM job-shop instance with `m = 2` in which every job is one unit operation, its
bound component being `K`, together with the precedence arcs) and the due dates, one per job,
listed in job order; `WellFormed` is that module's well-formedness (machine sets nonempty and in
`{1, 2}`, unit single-operation jobs, acyclic arcs naming jobs that form chains) plus one due
date per job. A schedule is an MPM schedule (`MultiPurposeJobShopThreeJobs.IsMPMJobShopSchedule`)
obeying the arcs, as in that module. Every job has exactly one operation, so the total tardiness
is the sum over the operations `t` of `σ t + 1 - d_j` for the job `j` of `t`, where natural
subtraction gives `max(0, C_j - d_j)`. Integral start times lose no generality, since the data
are integers; membership in NP holds because removing a time slot in which no job runs keeps a
schedule feasible and increases no tardiness, so a schedule meeting `K` can be taken with all
start times below `n`. Binary encoding of all numbers; the source proves NP-hardness in the
strong sense, which this statement does not record.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module proves the polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`). For membership in `Cslib.Complexity.NP`, see
`CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardinessMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardiness

open ChainsUnitTaskTardiness (IsChainLike chainsUnitTaskTardinessDec)
open MultiPurposeJobShopThreeJobs (Operation eligible opLength)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)
open PrecedenceUnitTaskTardiness (PrecedenceUnitTaskTardinessFeasible
  PrecedenceUnitTaskTardinessInstance)
open Relation (TransGen)
open SequencingToMinimizeWeightedTardiness (Task deadline taskLength weight)
open UnitFlowShopPrecedenceMakespan (Prec)

/-! ### The instance -/

-- Tests whether the pair `p` is missing from `A`.
private def lacks (A : List (ℕ × ℕ)) (p : ℕ × ℕ) : Bool :=
  (A.flatMap fun q => if q.1 == p.1 && q.2 == p.2 then [q] else []).length == 0

private theorem lacks_iff {A : List (ℕ × ℕ)} {p : ℕ × ℕ} : lacks A p ↔ p ∉ A := by
  simp only [lacks, beq_iff_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  grind

-- One entry for each violation of the conditions on the single-machine instance that the jobs, the
-- pairs and the bound of `onFirst` do not show: the bound is positive; every task has length and
-- weight `1` and a positive deadline; and if `(a, b)` and `(b, c)` are listed, then so is `(a, c)`.
private def defects (i : PrecedenceUnitTaskTardinessInstance) : List ℕ :=
  (if i.1.2 == 0 then [0] else []) ++
    ((i.1.1.flatMap fun x => if x.1 == 1 && x.2.1 == 1 && 0 < x.2.2 then [] else [0]) ++
      i.2.flatMap fun a => i.2.flatMap fun b =>
        if a.2 == b.1 && lacks i.2 (a.1, b.2) then [0] else [])

private theorem defects_eq_nil {i : PrecedenceUnitTaskTardinessInstance} : defects i = [] ↔
    0 < i.1.2 ∧ (∀ x ∈ i.1.1, x.1 = 1 ∧ x.2.1 = 1 ∧ 0 < x.2.2) ∧
      ∀ a ∈ i.2, ∀ b ∈ i.2, a.2 = b.1 → (a.1, b.2) ∈ i.2 := by
  simp [defects, lacks_iff, Nat.pos_iff_ne_zero]

-- Every task becomes a job with one unit operation, which only machine `1` can process. The pairs,
-- the deadlines and the bound stay. A well-formed instance has exactly one due date for each job,
-- so any defect, added as one more due date, makes the instance malformed.
private def onFirst (i : PrecedenceUnitTaskTardinessInstance) :
    MultipurposeParallelTwoMachinesUnitChainsTardinessInstance :=
  (((2, i.1.1.map fun _ => [(1, [1])], i.1.2), i.2), i.1.1.map (fun x => x.2.2) ++ defects i)

/-! ### Correctness -/

-- When the listed pairs are transitively closed, they are the whole precedence relation, so both
-- problems have the same immediate predecessors.
private theorem chains_iff {i : PrecedenceUnitTaskTardinessInstance} {n : ℕ}
    (hn : n = i.1.1.length) (h : ∀ a ∈ i.2, ∀ b ∈ i.2, a.2 = b.1 → (a.1, b.2) ∈ i.2) :
    ((∀ j : Fin n, ¬ TransGen (Prec i.2) j j) ∧
      (∀ j a b : Fin n, ImmediatePredecessor i.2 j a → ImmediatePredecessor i.2 j b → a = b) ∧
        ∀ j a b : Fin n, ImmediatePredecessor i.2 a j → ImmediatePredecessor i.2 b j → a = b) ↔
      IsStrictOrder (Task i.1) (PrecedenceUnitTaskTardiness.Prec i) ∧ IsChainLike i := by
  subst hn
  have htr : IsTrans (Fin i.1.1.length) (Prec i.2) := ⟨fun a b c hab hbc => h _ hab _ hbc rfl⟩
  simp only [ImmediatePredecessor, Relation.transGen_eq_self]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨{ irrefl := h₁, trans := htr.trans }, h₃, h₂⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨h₁.irrefl, h₃, h₂⟩⟩

private theorem wellFormed_onFirst {i : PrecedenceUnitTaskTardinessInstance} :
    WellFormed (onFirst i) ↔ ChainsUnitTaskTardiness.WellFormed i := by
  have hn : (onFirst i).1.1.2.1.length = i.1.1.length := List.length_map _
  constructor
  · rintro ⟨⟨-, -, ⟨hA, hj⟩, hs, hp⟩, hD⟩
    obtain ⟨hK, hT, htr⟩ := defects_eq_nil.1 (by simpa [onFirst] using hD)
    obtain ⟨ho, hc⟩ := (chains_iff hn htr).1 ⟨hj, hs, hp⟩
    exact ⟨⟨⟨fun x hx => by have := hT x hx; omega, hK⟩,
      fun x hx => ⟨(hT x hx).1, (hT x hx).2.1⟩, hn ▸ hA, ho⟩, hc⟩
  · rintro ⟨⟨⟨hT, hK⟩, hT', hA, ho⟩, hc⟩
    have htr : ∀ a ∈ i.2, ∀ b ∈ i.2, a.2 = b.1 → (a.1, b.2) ∈ i.2 := fun a ha b hb hab =>
      ho.trans ⟨a.1, (hA a ha).1⟩ ⟨a.2, (hA a ha).2⟩ ⟨b.2, (hA b hb).2⟩ ha
        (show (a.2, b.2) ∈ i.2 from hab ▸ hb)
    have hD := defects_eq_nil.2
      ⟨hK, fun x hx => ⟨(hT' x hx).1, (hT' x hx).2, (hT x hx).2.2⟩, htr⟩
    obtain ⟨hj, hs, hp⟩ := (chains_iff hn htr).2 ⟨ho, hc⟩
    refine ⟨⟨⟨rfl, ?_⟩, ?_, ⟨hn ▸ hA, hj⟩, hs, hp⟩, ?_⟩ <;> simp [onFirst, hD]

private theorem feasible_onFirst {i : PrecedenceUnitTaskTardinessInstance}
    (h : ChainsUnitTaskTardiness.WellFormed i) :
    MultipurposeParallelTwoMachinesUnitChainsTardinessFeasible (onFirst i) ↔
      PrecedenceUnitTaskTardinessFeasible i := by
  have hl (t : Task i.1) : taskLength i.1 t = 1 := (h.1.2.1 _ (List.get_mem _ t)).1
  have hw (t : Task i.1) : weight i.1 t = 1 := (h.1.2.1 _ (List.get_mem _ t)).2
  have hop (t : Operation (onFirst i).1.1) :
      ((onFirst i).1.1.2.1.get t.1).get t.2 = (1, [1]) := by simp [onFirst]
  have hp (t : Operation (onFirst i).1.1) : opLength (onFirst i).1.1 t = 1 := by
    rw [opLength, hop]
  have hm (t : Operation (onFirst i).1.1) : eligible (onFirst i).1.1 t = [1] := by
    rw [eligible, hop]
  have hu (j) : Unique (Fin ((onFirst i).1.1.2.1.get j).length) :=
    (finCongr (congrArg List.length (List.getElem_map _))).unique (β := Fin 1)
  -- the task of an operation; machine `1` processes all of them, so the schedules correspond
  let e : Operation (onFirst i).1.1 ≃ Task i.1 :=
    (Equiv.sigmaUnique _ _).trans (finCongr (List.length_map _))
  have hd (t : Operation (onFirst i).1.1) : dueDate (onFirst i) t.1 = deadline i.1 (e t) := by
    have ht : (t.1 : ℕ) < (i.1.1.map fun x => x.2.2).length := by
      rw [List.length_map]
      exact (e t).2
    exact (List.getD_append _ _ _ _ ht).trans
      ((List.getD_eq_getElem _ _ ht).trans (List.getElem_map _))
  have hsum (σ : Task i.1 → ℕ) :
      ∑ t ∈ Finset.univ.filter (fun t => deadline i.1 t < σ t + taskLength i.1 t),
        (σ t + taskLength i.1 t - deadline i.1 t) * weight i.1 t =
      ∑ t : Operation (onFirst i).1.1,
        (σ (e t) + opLength (onFirst i).1.1 t - dueDate (onFirst i) t.1) := by
    simp only [Finset.sum_filter, hl, hw, hp, hd, mul_one]
    rw [e.sum_comp fun t => σ t + 1 - deadline i.1 t]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> omega
  constructor
  · rintro ⟨a, σ, ⟨ha, hov, -⟩, hprec, (hK : _ ≤ i.1.2)⟩
    have ha' (t) : a t = 1 := by simpa [hm] using ha t
    refine ⟨σ ∘ e.symm, ⟨fun t t' ht => ?_, fun t t' ht => ?_⟩, fun t t' ht => ?_, ?_⟩
    · by_contra hne
      have := hov _ _ (e.symm.injective.ne hne) (by rw [ha', ha']) (by rw [hp]; exact one_pos)
        (by rw [hp]; exact one_pos)
      simp only [Function.comp_apply, hp] at ht this
      omega
    · rwa [hl]
    · have := hprec (e.symm t) (e.symm t') ht
      rwa [hp, ← hl t] at this
    · rw [hsum]
      simpa using hK
  · rintro ⟨σ, ⟨hσ, -⟩, hprec, hK⟩
    refine ⟨fun _ => 1, σ ∘ e, ⟨fun t => ?_, fun t t' hne _ _ _ => ?_, fun j k k' hk => ?_⟩,
      fun t t' ht => ?_, (hsum σ).symm.trans_le hK⟩
    · simp [hm]
    · have := hσ.ne (e.injective.ne hne)
      simp only [Function.comp_apply, hp]
      omega
    · have := congrArg Fin.val (Subsingleton.elim k k')
      omega
    · have := hprec (e t) (e t') ht
      rwa [hl, ← hp t] at this

/-! ### Polynomial time -/

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open PolyRaw (append boolOp const fst ite length listFlatMap listMap natEq natLt nil pair singleton
  snd)

private theorem polyEq {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw fun a => f a == g a := (pair hf hg).comp natEq

private theorem polyLacks : PolyRaw fun q : List (ℕ × ℕ) × (ℕ × ℕ) => lacks q.1 q.2 := by
  have h : PolyRaw fun r : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      r.2.1 == r.1.2.1 && r.2.2 == r.1.2.2 :=
    boolOp and (polyEq (snd.comp fst) ((fst.comp snd).comp fst))
      (polyEq (snd.comp snd) ((fst.comp snd).comp snd))
  exact polyEq ((listFlatMap fst (ite h (singleton snd) nil)).comp length) (const 0)

private theorem polyOnFirst : PolyRaw onFirst := by
  have hT : PolyRaw fun i : PrecedenceUnitTaskTardinessInstance => i.1.1 := fst.comp fst
  have hK : PolyRaw fun i : PrecedenceUnitTaskTardinessInstance => i.1.2 := fst.comp snd
  have hA : PolyRaw fun i : PrecedenceUnitTaskTardinessInstance => i.2 := snd
  have hD : PolyRaw defects := by
    refine append (ite (polyEq hK (const 0)) (const _) nil) (append
      (listFlatMap hT (ite ?_ nil (const _)))
      (listFlatMap hA (listFlatMap (fst.comp hA) (ite ?_ (const _) nil))))
    · exact boolOp and (boolOp and (polyEq (snd.comp fst) (const 1))
        (polyEq ((snd.comp snd).comp fst) (const 1)))
        ((pair (const 0) ((snd.comp snd).comp snd)).comp natLt)
    · exact boolOp and (polyEq ((fst.comp snd).comp snd) (snd.comp fst))
        ((pair ((fst.comp fst).comp hA) (pair ((fst.comp snd).comp fst) (snd.comp snd))).comp
          polyLacks)
  exact pair (pair (pair (const 2) (pair (listMap hT (const _)) hK)) hA)
    (append (listMap hT ((snd.comp snd).comp snd)) hD)

/-! ### The reduction -/

/-- **SAT reduces to `PMPM2|chains; p_i=1|ΣT_i`.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Leung and Young (1990), for the single-machine case in
which every machine set is `{M₁}`; Brucker-Knust classification. -/
public theorem satDec_polyManyOneRed_multipurposeParallelTwoMachinesUnitChainsTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeParallelTwoMachinesUnitChainsTardinessDec := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  refine ChainsUnitTaskTardiness.satDec_polyManyOneRed_chainsUnitTaskTardiness.trans
    ⟨fun x => bitEncode ((bitDecode x).elim (((0, [], 0), []), []) onFirst),
      (PolyRaw.decodeElim ?_ ?_ polyOnFirst _).comp polyEncode, fun x => ?_⟩
  · exact polyCanonical_prod (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod hc (polyCanonical_prod hc hc))) hc)
      (polyCanonical_list (polyCanonical_prod hc hc))
  · exact polyDecodable_prod (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod hd (polyDecodable_prod hd hd))) hd)
      (polyDecodable_list (polyDecodable_prod hd hd))
  · simp only [chainsUnitTaskTardinessDec, multipurposeParallelTwoMachinesUnitChainsTardinessDec,
      bitDecode_bitEncode]
    cases bitDecode (α := PrecedenceUnitTaskTardinessInstance) x with
    | none =>
      exact (decide_eq_false_iff_not.2 fun h => absurd h.1.1.1.1 (by decide)).symm
    | some i =>
      rw [decide_eq_decide, Option.elim_some, wellFormed_onFirst]
      exact and_congr_right fun h => (feasible_onFirst h).symm

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardiness
