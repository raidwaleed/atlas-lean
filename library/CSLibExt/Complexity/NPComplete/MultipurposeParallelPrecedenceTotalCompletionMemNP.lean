/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Unit jobs on eligible parallel machines: NP membership for total completion time

The certificate lists a machine and a positive **completion** time per job. Distinct pairs
exclude collisions, and strict increase along arcs certifies acyclicity as well as precedence.
The check on the decoded instance and certificate adds and compares binary numbers and never
iterates up to the bound. A well-formed instance with a feasible schedule has an accepted
certificate of encoded length at most the square of that of the instance, so the shared theorem on
verifiers for decoded values gives membership in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletion

open MultiPurposeJobShopThreeJobs (Operation opLength)
open UnitFlowShopPrecedenceMakespan (Prec)
open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := MultipurposeParallelPrecedenceTotalCompletionInstance

/-- The machine and the completion time that `S` lists for job `j`, `(0, 0)` when `S` has no entry
at position `j`. -/
private def slot (S : List (ℕ × ℕ)) (j : ℕ) : ℕ × ℕ := S.getD j (0, 0)

/-- The check, for an instance with `m` machines and bound `K`, of a list `S` of machines and
completion times in the order of the jobs; further entries are ignored. The number `m` is positive;
every job is one operation, of processing time `1`, with eligible machines among `1, …, m`; `S`
gives every job an eligible machine and a positive completion time, and no two jobs the same pair;
every arc names jobs, and the completion time strictly increases along it; the completion times of
the jobs add up to at most `K`. -/
private def check (i : Input) (S : List (ℕ × ℕ)) : Bool :=
  let js := List.range i.1.2.1.length
  decide (0 < i.1.1) && decide (∀ job ∈ i.1.2.1, job.length = 1 ∧ ∀ o ∈ job, o.1 = 1) &&
  decide (∀ job ∈ i.1.2.1, ∀ o ∈ job, ∀ a ∈ o.2, 1 ≤ a ∧ a ≤ i.1.1) &&
  decide (∀ j ∈ js, 0 < (slot S j).2 ∧ ∀ o ∈ i.1.2.1.getD j [], (slot S j).1 ∈ o.2) &&
  decide (∀ j ∈ js, ∀ k ∈ js, slot S j = slot S k → j = k) &&
  decide (∀ a ∈ i.2, a.1 < i.1.2.1.length ∧ a.2 < i.1.2.1.length) &&
  decide (∀ a ∈ i.2, (slot S a.1).2 < (slot S a.2).2) &&
  decide ((js.map fun j => (slot S j).2).sum ≤ i.1.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw fun z : Input × List (ℕ × ℕ) => check z.1 z.2 := by
  unfold check slot
  simp only [Bool.decide_and, Bool.decide_or, decide_not, imp_iff_not_or, List.decide_forall_mem]
  fun_prop

/-- When every job is a single operation, projecting an operation to its job is a bijection. -/
private def jobEquiv {i : Input} (h : ∀ job ∈ i.1.2.1, job.length = 1) :
    Operation i.1 ≃ Fin i.1.2.1.length :=
  letI (j : Fin i.1.2.1.length) : Unique (Fin (i.1.2.1.get j).length) :=
    (finCongr (h _ (List.get_mem _ j))).unique
  Equiv.sigmaUnique _ _

/-- An instance with a certificate that passes the check is well formed and has a feasible
schedule: each job starts one time unit before its listed completion time. -/
private theorem sound (i : Input) (S : List (ℕ × ℕ)) (h : check i S = true) :
    WellFormed i ∧ MultipurposeParallelPrecedenceTotalCompletionFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.mem_range, and_assoc] at h
  obtain ⟨hm, hjob, hmach, hslot, hinj, harc, hlt, hsum⟩ := h
  let e := jobEquiv fun job hj => (hjob job hj).1
  have unit (t : Operation i.1) : opLength i.1 t = 1 :=
    (hjob _ (List.get_mem _ t.1)).2 _ (List.get_mem _ t.2)
  have mem (j : Fin i.1.2.1.length) (o) (ho : o ∈ i.1.2.1.get j) : (slot S j).1 ∈ o.2 :=
    (hslot j j.isLt).2 o (by rwa [List.getD_eq_get])
  have pos (t : Operation i.1) := (hslot t.1 t.1.isLt).1
  have inc (j k : Fin i.1.2.1.length) (h : Prec i.2 j k) : (slot S j).2 < (slot S k).2 :=
    hlt _ h
  refine ⟨⟨hm, ⟨rfl, ?_, ?_, hmach⟩, hjob, harc, fun j h => ?_⟩,
    fun t => (slot S t.1).1, fun t => (slot S t.1).2 - 1,
    ⟨fun t => mem t.1 _ (List.get_mem _ t.2), ?_, ?_⟩, ?_, ?_⟩
  · exact fun job hj => List.ne_nil_of_length_eq_add_one (hjob job hj).1
  · intro job hj o ho
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    exact List.ne_nil_of_mem (mem j o ho)
  · have := Relation.TransGen.lift (p := (· < ·)) (fun j : Fin _ => (slot S j).2) inc _ _ h
    rw [Relation.transGen_eq_self] at this
    exact lt_irrefl _ this
  · intro t u hne he _ _
    have hd : (slot S t.1).2 ≠ (slot S u.1).2 := fun h => hne (e.injective (Fin.ext
      (hinj _ t.1.isLt _ u.1.isLt (Prod.ext he h))))
    have := pos t
    have := pos u
    simp only [unit]
    omega
  · intro j k l h
    have := (hjob _ (List.get_mem _ j)).1
    omega
  · intro t u h
    have := inc _ _ h
    have := pos t
    simp only [unit]
    omega
  · refine le_of_eq_of_le (Fintype.sum_equiv e _ (fun j => (slot S j).2) fun t => ?_)
      ((Finset.sum_range _).symm.trans_le hsum)
    rw [unit, Nat.sub_add_cancel (pos t)]
    rfl

/-- A well-formed instance with a feasible schedule has a certificate that passes the check, of
encoded length at most the square of the encoded length of the instance. -/
private theorem complete (i : Input)
    (h : WellFormed i ∧ MultipurposeParallelPrecedenceTotalCompletionFeasible i) :
    ∃ S, check i S = true ∧
      (bitEncode S).length ≤ (Polynomial.X ^ 2 : Polynomial ℕ).eval (bitEncode i).length := by
  obtain ⟨⟨hm, ⟨-, -, -, hmach⟩, hjob, harc, -⟩, a, σ, ⟨ha, hd, -⟩, hp, hsum⟩ := h
  let e := jobEquiv fun job hj => (hjob job hj).1
  have unit (t : Operation i.1) : opLength i.1 t = 1 :=
    (hjob _ (List.get_mem _ t.1)).2 _ (List.get_mem _ t.2)
  let f (j : Fin i.1.2.1.length) := (a (e.symm j), σ (e.symm j) + 1)
  have hf {j : ℕ} (hj : j < i.1.2.1.length) : slot (List.ofFn f) j = f ⟨j, hj⟩ := by
    simp [slot, hj]
  have total : ∑ j, (f j).2 ≤ i.1.2.2 :=
    le_of_eq_of_le (Fintype.sum_equiv e.symm _ _ fun j => by rw [unit]) hsum
  refine ⟨List.ofFn f, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.mem_range, and_assoc]
    refine ⟨hm, hjob, hmach, fun j hj => ?_, fun j hj k hk h => ?_, harc, fun b hb => ?_, ?_⟩
    · rw [hf hj]
      refine ⟨Nat.succ_pos _, fun o ho => ?_⟩
      rw [List.getD_eq_getElem _ _ hj] at ho
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ho
      change a (e.symm (e ⟨⟨j, hj⟩, k⟩)) ∈ _
      rw [e.symm_apply_apply]
      exact ha ⟨⟨j, hj⟩, k⟩
    · rw [hf hj, hf hk] at h
      obtain ⟨he, ht⟩ := Prod.mk.inj h
      by_contra hne
      have := hd (e.symm ⟨j, hj⟩) (e.symm ⟨k, hk⟩) (by simpa using hne) he
      simp only [unit] at this
      omega
    · obtain ⟨hj, hk⟩ := harc b hb
      rw [hf hj, hf hk]
      have := hp (e.symm ⟨b.1, hj⟩) (e.symm ⟨b.2, hk⟩) hb
      rw [unit] at this
      exact Nat.succ_lt_succ this
    · refine le_of_eq_of_le (Finset.sum_range _) (le_of_eq_of_le ?_ total)
      exact Finset.sum_congr rfl fun j _ => by rw [hf j.isLt]
  · have hn := PolyRaw.length_le_encode_list i.1.2.1
    have hB (p) (hp : p ∈ List.ofFn f) : (bitEncode p).length ≤
        2 * (bitEncode i.1.1).length + 1 + (bitEncode i.1.2.2).length := by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      have := PolyRaw.length_encode_nat_mono
        (hmach _ (List.get_mem _ (e.symm j).1) _ (List.get_mem _ (e.symm j).2) _ (ha (e.symm j))).2
      have := PolyRaw.length_encode_nat_mono ((Finset.single_le_sum
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans total)
      simp only [f, PolyRaw.length_encode_prod] at this ⊢
      omega
    refine (PolyRaw.length_encode_list_le _ _ hB).trans ?_
    rw [Polynomial.eval_pow, Polynomial.eval_X, sq, List.length_ofFn]
    refine Nat.mul_le_mul ?_ ?_ <;> simp only [PolyRaw.length_encode_prod] <;> omega

/-- **`PMPM|prec; pᵢ = 1|∑Cᵢ` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeParallelPrecedenceTotalCompletion_mem_NP :
    multipurposeParallelPrecedenceTotalCompletionDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have cj := polyCanonical_list (polyCanonical_list (polyCanonical_prod cn (polyCanonical_list cn)))
  have dn := polyDecodable_nat
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  have dj := polyDecodable_list (polyDecodable_list (polyDecodable_prod dn (polyDecodable_list dn)))
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ MultipurposeParallelPrecedenceTotalCompletionFeasible i)
    (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod cj cn)) cp)
    (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod dj dn)) dp) cp dp
    (fun x => ?_) polyRaw_check sound _ complete
  cases hx : bitDecode (α := Input) x <;>
    simp [multipurposeParallelPrecedenceTotalCompletionDec, hx]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletion
