/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Unit-time multiprocessor-task open shop with chains and a bound on late jobs

A certificate is a table of start times, one row for each job and one entry for each stage;
missing entries read as zero. Two unit operations overlap exactly when their starts agree, and a
job is late exactly when some start is at least its due date. So the verifier compares start times
of pairs of operations and counts the late jobs. A table that passes the whole check rules out
cycles in the chain arcs. Ranking the occupied time slots of a schedule that obeys the machine, job
and chain constraints, with `n` jobs and `r` stages, gives another such schedule with no new late
job and all starts below `n * r`; completeness uses its table.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobs

open MultiprocessorTaskOpenShopChainsTardiness (MultiprocessorTaskOpenShopChainsTardinessInstance
  dueDate)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopPrecedenceSchedule
  IsMPTOpenShopSchedule)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec UnitJobs)
open F3UnitChainsLateJobs (ChainsWellFormed)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise

/-! ### The check on decoded instances -/

private abbrev Inst := MultiprocessorTaskOpenShopChainsTardinessInstance
private abbrev Cert := List (List ℕ)

-- A short table still determines a total schedule: missing entries start at zero.
private def start (w : Cert) (j s : ℕ) : ℕ := (w.getD j []).getD s 0

-- Every requirement of `WellFormed` except that the chain arcs form no cycle.
private def formationCheck (i : Inst) : Bool :=
  decide (i.1 = 2) && !i.2.1.isEmpty && i.2.1.all (fun m => m.all fun a => decide (a < i.1)) &&
    decide (i.2.1.Pairwise fun l m =>
      (!(l.all (fun a => decide (a ∈ m)) && m.all fun a => decide (a ∈ l))) = true) &&
    i.2.2.1.all (fun j => decide (j.1.length = i.2.1.length) && j.1.all fun p => decide (p = 1)) &&
    decide (i.2.2.2.1.dedup = i.2.2.2.1) &&
    i.2.2.2.1.all (fun a => decide (a.1 < i.2.2.1.length) && decide (a.2 < i.2.2.1.length)) &&
    i.2.2.2.1.all (fun a => i.2.2.2.1.all fun b => !decide (a.1 = b.1) || decide (a = b)) &&
    i.2.2.2.1.all (fun a => i.2.2.2.1.all fun b => !decide (a.2 = b.2) || decide (a = b)) &&
    decide (0 < i.2.2.1.length)

-- Operations `(j, s)` and `(k, t)` with one start time are equal if they share the job or a
-- machine, and a chain arc from `j` to `k` puts the first operation before the second.
private def pairCheck (i : Inst) (w : Cert) (j s k t : ℕ) : Bool :=
  (!decide (start w j s = start w k t) ||
    !(decide (j = k) || (i.2.1.getD s []).any fun a => decide (a ∈ i.2.1.getD t [])) ||
      decide (j = k) && decide (s = t)) &&
    (!decide ((j, k) ∈ i.2.2.2.1) || decide (start w j s < start w k t))

private def scheduleCheck (i : Inst) (w : Cert) : Bool :=
  (List.range i.2.2.1.length).all fun j => (List.range i.2.1.length).all fun s =>
    (List.range i.2.2.1.length).all fun k => (List.range i.2.1.length).all fun t =>
      pairCheck i w j s k t

private def lateJobs (i : Inst) (w : Cert) : List ℕ :=
  (List.range i.2.2.1.length).filter fun j => (List.range i.2.1.length).any fun s =>
    decide ((i.2.2.1.getD j ([], 0)).2 ≤ start w j s)

private def check (i : Inst) (w : Cert) : Bool :=
  formationCheck i && scheduleCheck i w && decide ((lateJobs i w).length ≤ i.2.2.2.2)

private theorem polyCheck : PolyRaw fun z : Inst × Cert => check z.1 z.2 := by
  simp only [check, formationCheck, scheduleCheck, pairCheck, lateJobs, start]
  fun_prop

/-! ### Correctness on decoded inputs -/

private abbrev Job (i : Inst) := Fin i.2.2.1.length
private abbrev Stage (i : Inst) := Fin i.2.1.length
private abbrev Schedule (i : Inst) := Job i → Stage i → ℕ

private def valid (i : Inst) (σ : Schedule i) :=
  IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 σ

private def late (i : Inst) (σ : Schedule i) :=
  Finset.univ.filter fun j => dueDate i j < completionTime (fun _ _ => 1) σ j

private theorem mem_late {i : Inst} {σ : Schedule i} {j : Job i} :
    j ∈ late i σ ↔ ∃ s, dueDate i j ≤ σ j s := by
  simp [late, completionTime, Finset.lt_sup_iff]

private theorem valid_iff {i : Inst} {σ : Schedule i} : valid i σ ↔
    ∀ j s k t, (σ j s = σ k t → (j = k ∨ ∃ a ∈ i.2.1.get s, a ∈ i.2.1.get t) → j = k ∧ s = t) ∧
      (Prec i.2.2.2.1 j k → σ j s < σ k t) := by
  simp only [valid, IsMPTOpenShopPrecedenceSchedule, IsMPTOpenShopSchedule,
    Nat.Ico_succ_singleton, Finset.disjoint_singleton, completionTime, Finset.sup_le_iff,
    Finset.mem_univ, forall_const, Nat.succ_le_iff]
  constructor
  · rintro ⟨⟨hjob, hmach⟩, hp⟩ j s k t
    refine ⟨fun he => ?_, fun h => hp j k h t s⟩
    rintro (rfl | ha)
    · exact ⟨rfl, of_not_not fun hn => hjob j s t hn he⟩
    · exact Prod.mk.inj (of_not_not fun hn => hmach j s k t hn ha he)
  · intro h
    exact ⟨⟨fun j s t hn he => hn ((h j s j t).1 he (.inl rfl)).2,
      fun j s k t hn ha he => hn (Prod.ext_iff.mpr ((h j s k t).1 he (.inr ha)))⟩,
      fun j k hp t s => (h j s k t).2 hp⟩

private theorem formation_iff {i : Inst} : (formationCheck i = true ∧
    ∀ j, ¬ Relation.TransGen (fun j k => (j, k) ∈ i.2.2.2.1) j j) ↔ WellFormed i := by
  have hs (l m : List ℕ) : l.toFinset ≠ m.toFinset ↔
      (!(l.all (fun a => decide (a ∈ m)) && m.all fun a => decide (a ∈ l))) = true := by
    simp only [ne_eq, Finset.ext_iff, List.mem_toFinset, iff_def, forall_and, Bool.not_eq_true',
      Bool.eq_false_iff, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  simp only [formationCheck, WellFormed, MultiprocessorTaskOpenShopChainsTardiness.WellFormed,
    StagesWellFormed, UnitJobs, ChainsWellFormed, List.nodup_iff_pairwise_ne (l := List.map _ _),
    List.pairwise_map, hs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true' (List.isEmpty _), Bool.not_eq_true' (decide _),
    decide_eq_false_iff_not, ← imp_iff_not_or, List.isEmpty_eq_false_iff, List.dedup_eq_self,
    List.forall_mem_map]
  tauto

private theorem check_iff {i : Inst} {w : Cert} {σ : Schedule i}
    (hσ : ∀ (j : Job i) (s : Stage i), start w j s = σ j s) :
    check i w = true ↔ formationCheck i = true ∧ valid i σ ∧ (late i σ).card ≤ i.2.2.2.2 := by
  have hl : (lateJobs i w).length = (late i σ).card := by
    rw [lateJobs, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
      ← Finset.card_map Fin.valEmbedding]
    congr 1
    ext j
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_map, mem_late,
      Fin.exists_iff, ← hσ, dueDate]
    constructor
    · rintro ⟨hj, h⟩
      exact ⟨j, hj, by simpa [hj] using h, rfl⟩
    · rintro ⟨_, hj, h, rfl⟩
      exact ⟨hj, by simpa [hj] using h⟩
  have hv : scheduleCheck i w = true ↔ valid i σ := by
    simp only [scheduleCheck, List.all_eq_true, List.mem_range, valid_iff, Fin.forall_iff]
    refine forall₂_congr fun j hj => forall₂_congr fun s hs => forall₂_congr fun k hk =>
      forall₂_congr fun t ht => ?_
    simp [pairCheck, ← hσ, hs, ht, Prec, imp_iff_not_or, or_assoc]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, hl, hv, and_assoc]

-- Soundness: the starts at the first stage strictly increase along every chain arc, so the arcs
-- form no cycle.
private theorem check_sound {i : Inst} {w : Cert} (h : check i w = true) :
    WellFormed i ∧ MultiprocessorTaskOpenShopChainsLateJobsFeasible i := by
  obtain ⟨hf, hv, hk⟩ := (check_iff (σ := fun j s => start w j s) fun _ _ => rfl).mp h
  refine ⟨formation_iff.mp ⟨hf, fun j hj => ?_⟩, _, hv, hk⟩
  have step (a b : ℕ) (hab : (a, b) ∈ i.2.2.2.1) : start w a 0 < start w b 0 := by
    simp only [formationCheck, Bool.and_eq_true] at hf
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hs⟩, -⟩, -⟩, -⟩, -⟩, ha⟩, -⟩, -⟩, -⟩ := hf
    replace hs : 0 < i.2.1.length := by simpa [List.length_pos_iff] using hs
    obtain ⟨ha, hb⟩ : a < i.2.2.1.length ∧ b < i.2.2.1.length := by
      simpa using List.all_eq_true.mp ha _ hab
    exact (valid_iff.mp hv ⟨a, ha⟩ ⟨0, hs⟩ ⟨b, hb⟩ ⟨0, hs⟩).2 hab
  exact lt_irrefl _ (Relation.transGen_eq_self (r := (· < · : ℕ → ℕ → Prop)) ▸
    hj.lift (start w · 0) step)

/-! ### Removing idle slots and the certificate of a schedule -/

private theorem compress {i : Inst} {σ : Schedule i} (hv : valid i σ) :
    ∃ τ : Schedule i, valid i τ ∧ late i τ ⊆ late i σ ∧
      ∀ j s, τ j s < i.2.2.1.length * i.2.1.length := by
  let times := Finset.univ.image (fun p : Job i × Stage i => σ p.1 p.2)
  let before (t : ℕ) := times.filter (· < t)
  have mem (j : Job i) (s : Stage i) : σ j s ∈ times :=
    Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
  let τ : Schedule i := fun j s => (before (σ j s)).card
  have mono {j s k t} (h : σ j s < σ k t) : τ j s < τ k t := by
    apply Finset.card_lt_card
    refine ⟨fun _ hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
      lt_trans (Finset.mem_filter.mp hx).2 h⟩, fun hsub => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨mem j s, h⟩))).2
  refine ⟨τ, valid_iff.mpr ?_, ?_, ?_⟩
  · intro j s k t
    have hp := valid_iff.mp hv j s k t
    refine ⟨fun he => hp.1 ?_, fun h => mono (hp.2 h)⟩
    exact le_antisymm (not_lt.mp fun h => (mono h).ne he.symm)
      (not_lt.mp fun h => (mono h).ne he)
  · intro j hj
    obtain ⟨s, hs⟩ := mem_late.mp hj
    have hle : τ j s ≤ σ j s := by
      rw [← Finset.card_range (σ j s)]
      exact Finset.card_le_card fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    exact mem_late.mpr ⟨s, hs.trans hle⟩
  · intro j s
    have hlt : before (σ j s) ⊂ times :=
      ⟨Finset.filter_subset _ _, fun h => lt_irrefl _ (Finset.mem_filter.mp (h (mem j s))).2⟩
    apply (Finset.card_lt_card hlt).trans_le
    simpa [Job, Stage] using (Finset.card_image_le (s := Finset.univ)
      (f := fun p : Job i × Stage i => σ p.1 p.2))

-- The table of the start times of a schedule.
private def certificate (i : Inst) (σ : Schedule i) : Cert :=
  List.ofFn fun j => List.ofFn (σ j)

private theorem check_complete {i : Inst} {σ : Schedule i} (hw : WellFormed i) (hv : valid i σ)
    (hk : (late i σ).card ≤ i.2.2.2.2) : check i (certificate i σ) = true := by
  refine (check_iff (σ := σ) fun j s => ?_).mpr ⟨(formation_iff.mpr hw).1, hv, hk⟩
  simp [start, certificate, List.getD_eq_getElem?_getD, j.isLt, s.isLt]

-- If all starts of `σ` are below the number of jobs times the number of stages, then its table has
-- an encoding of length at most `ℓ * (2 * (ℓ * (2 * ℓ ^ 2 + 1)) + 1)`, where `ℓ` is the length of
-- the encoding of `i`.
private theorem length_certificate_le {i : Inst} {σ : Schedule i}
    (ht : ∀ j s, σ j s < i.2.2.1.length * i.2.1.length) :
    (bitEncode (certificate i σ)).length ≤ (bitEncode i).length *
      (2 * ((bitEncode i).length * (2 * (bitEncode i).length ^ 2 + 1)) + 1) := by
  have hj : i.2.2.1.length ≤ (bitEncode i).length :=
    (PolyRaw.length_le_encode_list _).trans ((PolyRaw.length_encode_fst_le i.2.2).trans
      ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)))
  have hs : i.2.1.length ≤ (bitEncode i).length :=
    (PolyRaw.length_le_encode_list _).trans ((PolyRaw.length_encode_fst_le i.2).trans
      (PolyRaw.length_encode_snd_le i))
  refine (PolyRaw.length_encode_list_le _ _ fun row hrow => ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [certificate] using hj))
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
  refine (list_nat_encode_length_le _ _ fun a ha => ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using hs))
  obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ha
  exact Nat.size_le.mpr (((ht j s).trans_le ((Nat.mul_le_mul hj hs).trans_eq (sq _).symm)).trans
    Nat.lt_two_pow_self)

/-- **`OMPT2|chains; p_ij = 1|ΣU_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopChainsLateJobs_mem_NP :
    multiprocessorTaskOpenShopChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  have hn : PolyCanonical (List (List ℕ)) :=
    polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hn' : PolyDecodable (List (List ℕ)) :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
        polyCanonical_nat)) (polyCanonical_prod (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat))))
    (by repeat' first
      | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat)
    hn hn' (P := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopChainsLateJobsFeasible i)
    (fun x => ?_) polyCheck (fun _ _ => check_sound)
    (Polynomial.X * (2 * (Polynomial.X * (2 * Polynomial.X ^ 2 + 1)) + 1)) ?_
  · unfold multiprocessorTaskOpenShopChainsLateJobsDec
    cases bitDecode (α := Inst) x <;> simp
  · rintro i ⟨hw, σ, hs, hk⟩
    obtain ⟨τ, ht, hl, hb⟩ := compress (i := i) (σ := σ) hs
    exact ⟨certificate i τ, check_complete hw ht ((Finset.card_le_card hl).trans hk),
      by simpa using length_certificate_le hb⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobs
