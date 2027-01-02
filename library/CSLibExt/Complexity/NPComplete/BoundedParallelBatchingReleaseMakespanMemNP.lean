/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn

/-!
# Bounded parallel-batching makespan with release dates belongs to NP

In a feasible schedule for a well-formed instance, distinct occupied batches have distinct
starts because processing times are positive. Use the starts as batch indices. For each job
the certificate lists its start `t` and the sum `t + p` for that job, not necessarily the
completion time of its batch. Bounding every such sum by each later start and by the deadline
bounds their maximum, exactly the batch completion time.

The verifier checks capacity by counting occurrences of each start in the decoded rows.
Starts absent from the list have count zero, so the check need not enumerate the time horizon.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespan

open BoundedParallelBatchingReleaseCompletion
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := BoundedParallelBatchingReleaseCompletionInstance
private abbrev Row := ℕ × ℕ

/-- The decoded checks, with one row per job in input order. -/
private abbrev Valid (i : Instance) (r : List Row) : Prop :=
  0 < i.1 ∧ i.1 < numJobs i ∧ 0 < i.2.2 ∧ numJobs i = r.length ∧
  (∀ a ∈ i.2.1.zip r, 0 < a.1.1 ∧ a.1.2 ≤ a.2.1 ∧ a.2.1 + a.1.1 = a.2.2 ∧ a.2.2 ≤ i.2.2) ∧
  (∀ a ∈ r, ∀ b ∈ r, a.1 < b.1 → a.2 ≤ b.1) ∧
  ∀ k ∈ r.map Prod.fst, (r.map Prod.fst).count k ≤ i.1

private theorem valid_rows (i : Instance) (f : Fin (numJobs i) → Row) :
    Valid i (List.ofFn f) ↔ WellFormed i ∧
      (∀ j, release i j ≤ (f j).1 ∧ (f j).1 + proc i j = (f j).2 ∧ (f j).2 ≤ i.2.2) ∧
      (∀ j l, (f j).1 < (f l).1 → (f j).2 ≤ (f l).1) ∧
      ∀ k, (Finset.univ.filter fun j => (f j).1 = k).card ≤ i.1 := by
  have hz : i.2.1.zip (List.ofFn f) = List.ofFn (fun j => (i.2.1.get j, f j)) := by
    apply List.ext_getElem
    · simp [numJobs]
    · intro j h₁ h₂
      simp [List.getElem_zip]
  have hp : (∀ a ∈ i.2.1, 0 < a.1) ↔ ∀ j, 0 < proc i j := by
    simp [List.mem_iff_get, proc]
  have hcap (s : List ℕ) : (∀ k ∈ s, s.count k ≤ i.1) ↔ ∀ k, s.count k ≤ i.1 := by
    refine ⟨fun h k => ?_, fun h k _ => h k⟩
    by_cases hk : k ∈ s
    · exact h k hk
    · rw [List.count_eq_zero_of_not_mem hk]
      exact Nat.zero_le _
  unfold Valid WellFormed
  rw [hcap, hz, hp, List.map_ofFn]
  simp only [List.length_ofFn, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    List.count_ofFn, Function.comp_apply, release, proc, forall_and]
  tauto

/-- A bound on the individual sums in an occupied batch bounds its completion time. -/
private theorem batch_bound {i : Instance} {B : Fin (numJobs i) → ℕ} (j : Fin (numJobs i))
    {d : ℕ} (h : ∀ l, B l = B j → B l + proc i l ≤ d) :
    B j + batchLength (proc i) B (B j) ≤ d := by
  have hj := h j rfl
  have hm : batchLength (proc i) B (B j) ≤ d - B j := by
    apply Finset.sup_le
    intro l hl
    have he := (Finset.mem_filter.mp hl).2
    have := h l he
    omega
  omega

private theorem sound {i : Instance} {r : List Row} (hv : Valid i r) :
    WellFormed i ∧ BoundedParallelBatchingReleaseMakespanFeasible i := by
  have hr : ∃ f : Fin (numJobs i) → Row, r = List.ofFn f := by
    exact ⟨_, (List.ofFn_get r).symm.trans (List.ofFn_congr hv.2.2.2.1.symm r.get)⟩
  obtain ⟨f, rfl⟩ := hr
  obtain ⟨hw, hjob, hsep, hcap⟩ := (valid_rows i f).mp hv
  refine ⟨hw, fun j => (f j).1, id, ?_, hcap, fun j => (hjob j).1, ?_⟩
  · intro j l h
    apply batch_bound (i := i) (B := fun a => (f a).1) j
    intro a ha
    rw [(hjob a).2.1]
    exact hsep a l (ha.trans_lt h)
  · intro j
    apply batch_bound (i := i) (B := fun a => (f a).1) j
    intro l _
    rw [(hjob l).2.1]
    exact (hjob l).2.2

private theorem complete {i : Instance} (hw : WellFormed i)
    (hs : BoundedParallelBatchingReleaseMakespanFeasible i) :
    ∃ f : Fin (numJobs i) → Row, Valid i (List.ofFn f) := by
  obtain ⟨B, S, hseq, hcap, hrel, htime⟩ := hs
  have hp (j) : proc i j ≤ batchLength (proc i) B (B j) :=
    Finset.le_sup (f := proc i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have hstrict (j l) (h : B j < B l) : S (B j) < S (B l) := by
    have hpos : 0 < proc i j := hw.2.2.1 _ (List.get_mem _ j)
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (hpos.trans_le (hp j))) (hseq j l h)
  refine ⟨fun j => (S (B j), S (B j) + proc i j), (valid_rows i _).mpr
    ⟨hw, fun j => ⟨hrel j, rfl, (Nat.add_le_add_left (hp j) _).trans (htime j)⟩, ?_, ?_⟩⟩
  · intro j l h
    have hlt : B j < B l := by
      rcases lt_trichotomy (B j) (B l) with hl | he | hg
      · exact hl
      · exact False.elim ((congrArg S he).not_lt h)
      · exact False.elim ((hstrict l j hg).not_gt h)
    exact (Nat.add_le_add_left (hp j) _).trans (hseq j l hlt)
  · intro k
    by_cases hk : ∃ j, S (B j) = k
    · obtain ⟨j, rfl⟩ := hk
      refine le_trans (Finset.card_le_card ?_) (hcap (B j))
      intro l hl
      have he : S (B l) = S (B j) := (Finset.mem_filter.mp hl).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm
        (le_of_not_gt fun h => he.not_gt (hstrict j l h))
        (le_of_not_gt fun h => he.not_lt (hstrict l j h))⟩
    · simp only [not_exists] at hk
      simp [hk]

private def check (z : Instance × List Row) : Bool := decide (Valid z.1 z.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [Valid, numJobs, List.count_eq_length_filter, beq_eq_decide, Bool.decide_and,
    List.decide_forall_mem, decide_implies, dite_eq_ite]
  fun_prop

open PolyRaw in
private theorem short {i : Instance} {f : Fin (numJobs i) → Row} (hv : Valid i (List.ofFn f)) :
    (bitEncode (List.ofFn f)).length ≤ (bitEncode i).length * (6 * (bitEncode i).length + 3) := by
  have hi := length_encode_snd_le i
  have hn : numJobs i ≤ (bitEncode i).length :=
    (length_le_encode_list i.2.1).trans ((length_encode_fst_le i.2).trans hi)
  have hd := (length_encode_snd_le i.2).trans hi
  refine (length_encode_list_le _ (3 * (bitEncode i).length + 1) ?_).trans ?_
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨_, he, hl⟩ := ((valid_rows i f).mp hv).2.1 j
    have ht := length_encode_nat_mono (show (f j).1 ≤ i.2.2 by omega)
    have hs := length_encode_nat_mono hl
    rw [length_encode_prod]
    omega
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul hn (by omega)

/-- **BOUNDED PARALLEL-BATCHING MAKESPAN WITH RELEASE DATES (`1|p-batch;r_i;b<n|C_max`) belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem boundedParallelBatchingReleaseMakespan_mem_NP :
    boundedParallelBatchingReleaseMakespanDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i : Instance =>
    WellFormed i ∧ BoundedParallelBatchingReleaseMakespanFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat)) hc hd
    ?_ polyCheck (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)) ?_
  · intro x
    cases hx : bitDecode (α := Instance) x <;> simp [boundedParallelBatchingReleaseMakespanDec, hx]
  · rintro i ⟨hw, hs⟩
    obtain ⟨f, hv⟩ := complete hw hs
    exact ⟨List.ofFn f, decide_eq_true hv, by simpa using short hv⟩

end MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespan
