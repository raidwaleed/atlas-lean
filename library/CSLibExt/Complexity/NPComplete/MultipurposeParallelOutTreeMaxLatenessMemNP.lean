/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# NP membership for unit-time multipurpose parallel scheduling with out-tree precedence

The certificate lists the machine and the start of every job, and the pairs `(j, k)` of jobs such
that `k` is a strict descendant of `j`. The start times give a strict ranking on arcs. Thus a local
last-arc equation determines the descendant relation uniquely, even in the presence of redundant
arcs. We test uniqueness of immediate predecessors in that relation, not uniqueness of incoming
arcs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_sublist)
open MultiPurposeJobShopThreeJobs (MPMWellFormed Operation opLength)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)

/-! ### The certificate and the local tests -/

private abbrev Inst := MultipurposeParallelOutTreeMaxLatenessInstance
-- The machine and the start of each job, and the listed pairs of jobs.
private abbrev Cert := List (ℕ × ℕ) × List (ℕ × ℕ)

private abbrev ids (i : Inst) : List ℕ := List.range i.1.2.1.length
private abbrev row (w : Cert) (j : ℕ) : ℕ × ℕ := w.1.getD j (0, 0)

-- The pair `(j, k)` is listed, and no job lies between `j` and `k` in the listed relation.
private def covers (i : Inst) (w : Cert) (j k : ℕ) : Prop :=
  (j, k) ∈ w.2 ∧ ∀ c ∈ ids i, ¬ ((j, c) ∈ w.2 ∧ (c, k) ∈ w.2)

private def localTest (i : Inst) (w : Cert) (j : ℕ) : Prop :=
  (∀ o ∈ i.1.2.1.getD j [], (row w j).1 ∈ o.2) ∧
    (row w j).2 + i.2.2.2.2 < i.2.2.1.getD j 0 + i.2.2.2.1

private def pairTest (i : Inst) (w : Cert) (j k : ℕ) : Prop :=
  (row w j = row w k → j = k) ∧
  ((j, k) ∈ i.2.1 → (row w j).2 < (row w k).2) ∧
  ((j, k) ∈ w.2 ↔ (j, k) ∈ i.2.1 ∨ ∃ c ∈ ids i, (j, c) ∈ w.2 ∧ (c, k) ∈ i.2.1) ∧
  ∀ b ∈ ids i, covers i w j k → covers i w b k → j = b

private def valid (i : Inst) (w : Cert) : Prop :=
  (MPMWellFormed i.1.1 i.1 ∧ i.1.2.1 ≠ [] ∧
    (∀ job ∈ i.1.2.1, job.length = 1 ∧ ∀ o ∈ job, o.1 = 1) ∧ i.1.2.2 = 0 ∧
    i.2.2.1.length = i.1.2.1.length ∧
    ∀ e ∈ i.2.1, e.1 < i.1.2.1.length ∧ e.2 < i.1.2.1.length) ∧
  ∀ j ∈ ids i, localTest i w j ∧ ∀ k ∈ ids i, pairTest i w j k

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

open Classical in
private theorem polyValid : PolyRaw fun z : Inst × Cert => decide (valid z.1 z.2) := by
  have imp (p q : Prop) [Decidable (p → q)] [Decidable p] [Decidable q] :
      decide (p → q) = (!decide p || decide q) := by by_cases p <;> simp [*]
  simp only [valid, MPMWellFormed, localTest, pairTest, covers, ne_eq, Bool.decide_and,
    Bool.decide_or, imp, Bool.decide_iff_dist, Bool.beq_eq_decide_eq, List.decide_forall_mem,
    List.decide_exists_mem]
  fun_prop

/-! ### Soundness of the descendant relation and the schedule -/

private abbrev Job (i : Inst) := Fin i.1.2.1.length

variable {i : Inst} {w : Cert}

private theorem covers_iff
    (hr : ∀ a b : Job i, (a.1, b.1) ∈ w.2 ↔ Relation.TransGen (Prec i.2.1) a b) (a b : Job i) :
    covers i w a b ↔ ImmediatePredecessor i.2.1 a b := by
  simp only [covers, ImmediatePredecessor, ← hr, Fin.forall_iff, List.mem_range]

private theorem valid.sound (h : valid i w) :
    WellFormed i ∧ MultipurposeParallelOutTreeMaxLatenessFeasible i := by
  obtain ⟨⟨hm, hne, hu, hz, hd, he⟩, hj⟩ := h
  have job (j : Job i) := (hj j (List.mem_range.2 j.2)).1
  have pair (j k : Job i) := (hj j (List.mem_range.2 j.2)).2 k (List.mem_range.2 k.2)
  have unit (t : Operation i.1) : opLength i.1 t = 1 :=
    (hu _ (List.get_mem _ t.1)).2 _ (List.get_mem _ t.2)
  have lt (a b : Job i) (h : Relation.TransGen (Prec i.2.1) a b) : (row w a).2 < (row w b).2 := by
    induction h with
    | single e => exact (pair _ _).2.1 e
    | tail _ e ih => exact ih.trans ((pair _ _).2.1 e)
  have paths (a b : Job i) : (a.1, b.1) ∈ w.2 ↔ Relation.TransGen (Prec i.2.1) a b := by
    constructor
    · induction b using (measure fun t : Job i => (row w t).2).wf.induction with
      | h b ih =>
        intro hab
        rcases (pair a b).2.2.1.1 hab with e | ⟨c, hc, hac, e⟩
        · exact .single e
        · let t : Job i := ⟨c, List.mem_range.1 hc⟩
          exact .tail (ih t ((pair t b).2.1 e) hac) e
    · intro hab
      induction hab with
      | @single b e => exact (pair a b).2.2.1.2 (.inl e)
      | @tail c b _ e ih => exact (pair a b).2.2.1.2 (.inr ⟨c, List.mem_range.2 c.2, ih, e⟩)
  refine ⟨⟨hm, hne, hu, hz, hd, ⟨he, fun j h => (lt j j h).false⟩, fun k a b ha hb =>
    Fin.ext ((pair a k).2.2.2 b (List.mem_range.2 b.2) ((covers_iff paths a k).2 ha)
      ((covers_iff paths b k).2 hb))⟩, fun t => (row w t.1).1, fun t => (row w t.1).2,
    ⟨fun t => ?_, ?_, ?_⟩, fun t t' e => ?_, fun t => ?_⟩
  · have := (job t.1).1
    rw [List.getD_eq_getElem _ _ t.1.2] at this
    exact this _ (List.get_mem _ t.2)
  · rintro ⟨a, u⟩ ⟨b, v⟩ hne hm _ _
    rw [unit, unit]
    refine lt_or_gt_of_ne (α := ℕ) fun hs => hne ?_
    obtain rfl : a = b := Fin.ext ((pair a b).1 (Prod.ext hm hs))
    have := (hu _ (List.get_mem _ a)).1
    exact congrArg _ (Fin.ext (by omega))
  · intro j k k' hk
    have := (hu _ (List.get_mem _ j)).1
    omega
  · rw [unit]
    exact (pair t.1 t'.1).2.1 e
  · have := (job t.1).2
    rw [unit]
    dsimp only
    omega

/-! ### A certificate from a schedule -/

private def pairs (i : Inst) : List (ℕ × ℕ) := (ids i).flatMap fun j => (ids i).map fun k => (j, k)

-- At least every machine, and at least every start in a schedule that meets the lateness bound.
private def top (i : Inst) : ℕ := i.1.1 + (i.2.2.1.sum + i.2.2.2.1)

private theorem polyBound : PolyRaw fun i : Inst => (top i, pairs i) := by
  unfold top pairs
  fun_prop

-- A well-formed instance with a feasible schedule has a valid certificate with one row per job, no
-- machine or start above `top i`, and a sublist of `pairs i` as its listed pairs.
private theorem complete (hw : WellFormed i)
    (hf : MultipurposeParallelOutTreeMaxLatenessFeasible i) :
    ∃ w : Cert, valid i w ∧ w.1.length = i.1.2.1.length ∧
      (∀ r ∈ w.1, r.1 ≤ top i ∧ r.2 ≤ top i) ∧ w.2.Sublist (pairs i) := by
  classical
  obtain ⟨a, σ, hs, hp, hl⟩ := hf
  obtain ⟨hm, hne, hu, hz, hd, he, ht⟩ := hw
  have unit (t : Operation i.1) : opLength i.1 t = 1 :=
    (hu _ (List.get_mem _ t.1)).2 _ (List.get_mem _ t.2)
  have len (j : Job i) := (hu _ (List.get_mem _ j)).1
  let op (j : Job i) : Operation i.1 := ⟨j, ⟨0, by rw [len]; decide⟩⟩
  let w : Cert := (List.ofFn fun j => (a (op j), σ (op j)), (pairs i).filter fun p =>
    ∃ x y : Job i, Relation.TransGen (Prec i.2.1) x y ∧ (x.1, y.1) = p)
  have hrow (j : Job i) : row w j = (a (op j), σ (op j)) := by simp [w, row]
  have hr (x y : Job i) : (x.1, y.1) ∈ w.2 ↔ Relation.TransGen (Prec i.2.1) x y := by
    simp [w, pairs, Fin.val_inj]
  have hlate (j : Job i) : σ (op j) + 1 + i.2.2.2.2 ≤ i.2.2.1.getD j 0 + i.2.2.2.1 :=
    unit (op j) ▸ hl (op j)
  refine ⟨w, ⟨⟨hm, hne, hu, hz, hd, he.1⟩, ?_⟩, by simp [w], fun r hr => ?_, List.filter_sublist⟩
  · suffices ∀ j : Job i, localTest i w j ∧ ∀ k : Job i, pairTest i w j k from fun j hj =>
      (this ⟨j, List.mem_range.1 hj⟩).imp_right fun h k hk => h ⟨k, List.mem_range.1 hk⟩
    refine fun j => ⟨⟨fun o ho => ?_, ?_⟩, fun k => ⟨fun h => ?_, fun e => ?_, ?_, ?_⟩⟩
    · rw [List.getD_eq_getElem _ _ j.2] at ho
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ho
      obtain rfl : m = 0 := by have : i.1.2.1[j.1].length = 1 := len j; omega
      exact hrow j ▸ hs.1 (op j)
    · have := hlate j
      rw [hrow]
      dsimp only
      omega
    · obtain ⟨hm, ht⟩ := Prod.mk.inj ((hrow j).symm.trans (h.trans (hrow k)))
      by_contra hjk
      have := hs.2.1 (op j) (op k) (fun e => hjk (congrArg (fun t => t.1.val) e)) hm
        (by simp [unit]) (by simp [unit])
      rw [unit, unit, ht] at this
      omega
    · have := hp (op j) (op k) e
      rw [unit] at this
      rwa [hrow, hrow]
    · rw [hr]
      refine ⟨fun h => ?_, ?_⟩
      · cases h with
        | single e => exact .inl e
        | @tail c _ hjc e => exact .inr ⟨c, List.mem_range.2 c.2, (hr j c).2 hjc, e⟩
      · rintro (e | ⟨c, hc, h, e⟩)
        · exact .single e
        · exact .tail ((hr j ⟨c, List.mem_range.1 hc⟩).1 h) e
    · intro b hb hj hb'
      exact congrArg Fin.val (ht k j ⟨b, List.mem_range.1 hb⟩ ((covers_iff hr j k).1 hj)
        ((covers_iff hr ⟨b, List.mem_range.1 hb⟩ k).1 hb'))
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hr
    have hj : j.1 < i.2.2.1.length := hd.symm ▸ j.2
    have hlate := hlate j
    rw [List.getD_eq_getElem _ _ hj] at hlate
    have := List.le_sum_of_mem (List.getElem_mem hj)
    have := (hm.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ (op j).2) _ (hs.1 (op j))).2
    unfold top
    dsimp only
    omega

/-- **`PMPM|outtree; pᵢ = 1|L_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeParallelOutTreeMaxLateness_mem_NP :
    multipurposeParallelOutTreeMaxLatenessDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨q, hq⟩ := polyBound.length_bound
  refine mem_NP_of_polyRaw (α := Inst) (β := Cert) ?_ ?_ ?_ ?_
    (P := fun i => WellFormed i ∧ MultipurposeParallelOutTreeMaxLatenessFeasible i) (fun x => ?_)
    polyValid (fun _ _ h => valid.sound (of_decide_eq_true h))
    (2 * (Polynomial.X * (2 * (3 * q + 1) + 1)) + 1 + q) ?_
  iterate 2
    · repeat first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
    · repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases hx : bitDecode (α := Inst) x <;> simp [multipurposeParallelOutTreeMaxLatenessDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨w, hv, hn, hr, hp⟩ := complete hw hf
    refine ⟨w, decide_eq_true hv, ?_⟩
    have hq := hq i
    rw [PolyRaw.length_encode_prod] at hq ⊢
    dsimp only at hq
    have hpairs := length_bitEncode_sublist hp
    have hlen : w.1.length ≤ (bitEncode i).length := hn.trans_le <|
      (PolyRaw.length_le_encode_list _).trans <| (PolyRaw.length_encode_fst_le i.1.2).trans <|
        (PolyRaw.length_encode_snd_le i.1).trans (PolyRaw.length_encode_fst_le i)
    have hrows := (PolyRaw.length_encode_list_le w.1 (3 * q.eval (bitEncode i).length + 1)
      fun r h => by
        have := PolyRaw.length_encode_nat_mono (hr r h).1
        have := PolyRaw.length_encode_nat_mono (hr r h).2
        rw [PolyRaw.length_encode_prod]
        omega).trans (Nat.mul_le_mul_right _ hlen)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    omega

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness
