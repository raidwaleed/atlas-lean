/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.OfFn

/-!
# Membership in NP for parallel unit jobs with eligible machines and precedence

The certificate lists a machine and a start time for each job in input order. A positive,
strictly increasing tag distinguishes different positions even when the two assignments are
identical. The verifier compares each pair of entries and rejects equal machine-time pairs
with different tags. Precedence arcs index the list directly, not by tag. The starts increase
strictly along arcs, so no separate acyclicity algorithm is needed.

For a well-formed feasible instance with `n` jobs, `complete` constructs a passing table
with tags `1, …, n`. Its encoding uses at most `N²` bits, where `N` is the length of the
canonical encoding of the instance. The typed verifier theorem handles decoding and
canonicalization.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespan

open MultiPurposeJobShopThreeJobs (Operation opLength)
open UnitFlowShopPrecedenceMakespan (Prec)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Instance := MultipurposeParallelPrecedenceMakespanInstance
private abbrev Job := List (ℕ × List ℕ)
private abbrev Entry := ℕ × ℕ × ℕ
private abbrev pad : Entry := (0, 0, 0)

/-- A row pairs a single unit operation with an eligible machine. -/
private def row (m : ℕ) (job : Job) (e : Entry) : Bool :=
  decide (job.length = 1) && job.all fun o =>
    decide (o.1 = 1) && (o.2.any fun a => decide (a = e.2.1)) &&
      o.2.all fun a => decide (0 < a) && !decide (m < a)

/-- The zero tag at the right boundary ends the comparison of adjacent entries. -/
private def nextTag (p q : Entry) : Bool := decide (q.1 = 0) || decide (p.1 < q.1)

private def compatible (p q : Entry) : Bool :=
  decide (p.1 = q.1) || !decide (p.2.1 = q.2.1) || !decide (p.2.2 = q.2.2)

private def arc (c : List Entry) (a : ℕ × ℕ) : Bool :=
  decide (a.1 < c.length) && decide (a.2 < c.length) &&
    decide ((c.getD a.1 pad).2.2 < (c.getD a.2 pad).2.2)

/-- The length check prevents `zip` from silently dropping jobs or assignments. -/
private def check (i : Instance) (c : List Entry) : Bool :=
  decide (0 < i.1.1) &&
    ((decide (i.1.2.1.length = c.length) &&
      (i.1.2.1.zip c).all fun p => row i.1.1 p.1 p.2) &&
    ((c.all fun p => decide (0 < p.1) && decide (p.2.2 < i.1.2.2)) &&
    ((((pad :: c).zip (c ++ [pad])).all fun p => nextTag p.1 p.2) &&
    ((c.all fun p => c.all (compatible p)) && i.2.all (arc c)))))

private theorem tags (c : List Entry) (p : Entry) (h : ∀ q ∈ c, 0 < q.1) :
    (((p :: c).zip (c ++ [pad])).all fun z => nextTag z.1 z.2) = true ↔
      (p :: c).Pairwise (fun a b => a.1 < b.1) := by
  induction c generalizing p with
  | nil => simp [nextTag, pad]
  | cons q c ih =>
    have hq := (h q (by simp)).ne'
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      ih q (fun a ha => h a (List.mem_cons_of_mem _ ha)), List.pairwise_cons (a := p)]
    simp only [nextTag, hq, decide_false, Bool.false_or, decide_eq_true_eq]
    constructor
    · rintro ⟨hpq, hpw⟩
      refine ⟨?_, hpw⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hpq
      · exact hpq.trans ((List.pairwise_cons.mp hpw).1 _ ha)
    · exact fun ⟨hp, hpw⟩ => ⟨hp q (by simp), hpw⟩

/-- A passing table gives start times which rank the precedence graph. -/
private theorem sound {i : Instance} {c : List Entry} (h : check i c = true) :
    WellFormed i ∧ MultipurposeParallelPrecedenceMakespanFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hm, ⟨hl, hr⟩, he, ht, hd, ha⟩ := h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
  have hpw := (List.pairwise_cons.mp ((tags c pad fun q hq => (he q hq).1).mp ht)).2
  let f (j : Fin i.1.2.1.length) := c.getD j.val pad
  have hf (j : Fin i.1.2.1.length) : f j = c[j.val]'(hl ▸ j.isLt) :=
    List.getD_eq_getElem _ _ _
  have hmem (j : Fin i.1.2.1.length) : f j ∈ c := hf j ▸ List.getElem_mem _
  have rows (j : Fin i.1.2.1.length) : row i.1.1 (i.1.2.1.get j) (f j) = true := by
    have hj : j.val < (i.1.2.1.zip c).length := by simp [← hl]
    have r := List.all_eq_true.mp hr _ (List.getElem_mem hj)
    rw [List.getElem_zip] at r
    rw [hf]
    exact r
  simp only [row, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at rows
  have len (job) (hj : job ∈ i.1.2.1) : job.length = 1 := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    exact (rows j).1
  have ops (t : Operation i.1) := (rows t.1).2 _ (List.get_mem _ t.2)
  have unit (t : Operation i.1) : opLength i.1 t = 1 := (ops t).1.1
  simp only [List.all_eq_true, arc, Bool.and_eq_true, decide_eq_true_eq] at ha
  have inc {j k : Fin i.1.2.1.length} (e : Prec i.2 j k) : (f j).2.2 < (f k).2.2 :=
    (ha (j.val, k.val) e).2
  have path {j k : Fin i.1.2.1.length} (e : Relation.TransGen (Prec i.2) j k) :
      (f j).2.2 < (f k).2.2 := by
    induction e with
    | single e => exact inc e
    | tail _ e ih => exact ih.trans (inc e)
  constructor
  · refine ⟨hm, ⟨rfl, ?_, ?_, ?_⟩, ?_, ?_, fun j hj => lt_irrefl _ (path hj)⟩
    · intro job hj hnil
      simpa [hnil] using len job hj
    · intro job hj o ho
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
      obtain ⟨a, ha, -⟩ := ((rows j).2 o ho).1.2
      exact List.ne_nil_of_mem ha
    · intro job hj o ho
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
      exact ((rows j).2 o ho).2
    · intro job hj
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
      exact ⟨(rows j).1, fun o ho => ((rows j).2 o ho).1.1⟩
    · rw [hl]
      exact fun a hmem => (ha a hmem).1
  · refine ⟨fun t => (f t.1).2.1, fun t => (f t.1).2.2, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro t
      obtain ⟨a, ha, rfl⟩ := (ops t).1.2
      exact ha
    · intro t u hne hmch _ _
      have hj : t.1 ≠ u.1 := by
        rintro eq
        obtain ⟨j, k⟩ := t
        obtain ⟨j', k'⟩ := u
        change j = j' at eq
        subst j'
        have := (rows j).1
        exact hne (congrArg (fun x => Sigma.mk j x) (Fin.ext (by omega)))
      have lt {j k : Fin i.1.2.1.length} (hjk : j < k) : (f j).1 < (f k).1 := by
        rw [hf, hf]
        exact (List.pairwise_iff_getElem.mp hpw) _ _ _ _ hjk
      have htag : (f t.1).1 ≠ (f u.1).1 := by
        rcases lt_or_gt_of_ne hj with h | h
        · exact (lt h).ne
        · exact (lt h).ne'
      have hh := List.all_eq_true.mp (List.all_eq_true.mp hd _ (hmem t.1)) _ (hmem u.1)
      simp only [compatible, htag, hmch, decide_true, decide_false, Bool.not_true,
        Bool.false_or, Bool.not_eq_true', decide_eq_false_iff_not] at hh
      rw [unit, unit]
      exact lt_or_gt_of_ne hh
    · intro j k k' hk
      have := (rows j).1
      omega
    · intro t u e
      rw [unit]
      exact inc e
    · intro t
      rw [unit]
      exact (he _ (hmem t.1)).2

/-- A well-formed feasible instance with canonical encoding length `N` has a passing table
of encoded length at most `N²`. -/
private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : MultipurposeParallelPrecedenceMakespanFeasible i) :
    ∃ c, check i c = true ∧ (bitEncode c).length ≤ (bitEncode i).length ^ 2 := by
  obtain ⟨a, σ, ⟨ha, hd, -⟩, hp, hK⟩ := hf
  have jobs (j : Fin i.1.2.1.length) := hw.2.2.1 _ (List.get_mem _ j)
  let op (j : Fin i.1.2.1.length) : Operation i.1 := ⟨j, ⟨0, by rw [(jobs j).1]; decide⟩⟩
  have unit (j) : opLength i.1 (op j) = 1 := (jobs j).2 _ (List.get_mem _ (op j).2)
  let entry (j : Fin i.1.2.1.length) : Entry := (j.val + 1, a (op j), σ (op j))
  let c := List.ofFn entry
  have len : c.length = i.1.2.1.length := List.length_ofFn
  have deadline (j) : (entry j).2.2 < i.1.2.2 := by
    have h := hK (op j)
    rw [unit] at h
    exact h
  have pos (q) (hq : q ∈ c) : 0 < q.1 ∧ q.2.2 < i.1.2.2 := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨Nat.succ_pos _, deadline j⟩
  have jobCount := length_le_length_bitEncode i.1.2.1
  -- Bound the three fields by the job count, machine count and deadline, respectively.
  have entryLen (q) (hq : q ∈ c) : (bitEncode q).length ≤ (bitEncode i.1).length := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    have bound := hw.2.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ (op j).2) _ (ha (op j))
    have tagSize := (size_le_self (j.val + 1)).trans j.isLt
    have machineSize := Nat.size_le_size bound.2
    have startSize : (σ (op j)).size ≤ i.1.2.2.size := Nat.size_le_size (deadline j).le
    simp only [entry, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have tableLen : (bitEncode c).length ≤ (bitEncode i).length ^ 2 := by
    rw [sq]
    refine (length_bitEncode_list_le entryLen).trans (Nat.mul_le_mul ?_ ?_)
    · simp only [len, length_bitEncode_prod]
      omega
    · rw [length_bitEncode_prod i]
      exact Nat.le_add_right _ _
  refine ⟨c, ?_, tableLen⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hw.1, ⟨len.symm, List.all_eq_true.mpr ?_⟩, ?_,
    (tags c pad fun q hq => (pos q hq).1).mpr ?_, ?_, ?_⟩
  · intro p hmem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    rw [List.getElem_zip]
    simp only [c, List.getElem_ofFn, row, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    have hj' : j < i.1.2.1.length := by simpa [← len] using hj
    let k : Fin i.1.2.1.length := ⟨j, hj'⟩
    refine ⟨(jobs k).1, fun o ho => ⟨⟨(jobs k).2 o ho, ?_⟩,
      hw.2.1.2.2.2 _ (List.get_mem _ k) o ho⟩⟩
    obtain ⟨u, rfl⟩ := List.mem_iff_get.mp ho
    have hjlen : i.1.2.1[j].length = 1 := (jobs k).1
    have eu : u = (op k).2 := Fin.ext (by omega)
    rw [eu]
    exact ⟨_, ha (op k), rfl⟩
  · simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using pos
  · rw [List.pairwise_cons]
    refine ⟨fun q hq => (pos q hq).1, ?_⟩
    simp only [c, List.pairwise_iff_getElem, List.getElem_ofFn, entry]
    exact fun _ _ _ _ h => Nat.succ_lt_succ h
  · simp only [List.all_eq_true]
    intro p hp' q hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp'
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
    simp only [compatible, entry, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, Nat.add_right_cancel_iff]
    by_cases h : j = k
    · exact Or.inl (Or.inl (congrArg Fin.val h))
    by_cases he : a (op j) = a (op k)
    · have sep := hd (op j) (op k) (fun eq => h (congrArg Sigma.fst eq)) he
        (by rw [unit]; decide) (by rw [unit]; decide)
      rw [unit, unit] at sep
      exact Or.inr (by omega)
    · exact Or.inl (Or.inr he)
  · simp only [List.all_eq_true, arc, Bool.and_eq_true, decide_eq_true_eq]
    intro b hb
    obtain ⟨hj, hk⟩ := hw.2.2.2.1 b hb
    have hj' : b.1 < c.length := by rwa [len]
    have hk' : b.2 < c.length := by rwa [len]
    refine ⟨⟨hj', hk'⟩, ?_⟩
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hk']
    simp only [c, List.getElem_ofFn]
    have h := hp (op ⟨_, hj⟩) (op ⟨_, hk⟩) hb
    rw [unit] at h
    exact h

attribute [local fun_prop] PolyRaw.zip

/-- **`PMPM|prec; pᵢ = 1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeParallelPrecedenceMakespan_mem_NP :
    multipurposeParallelPrecedenceMakespanDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cJob := polyCanonical_list (polyCanonical_prod cn (polyCanonical_list cn))
  have cShop := polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cJob) cn)
  have dn := polyDecodable_nat
  have dJob := polyDecodable_list (polyDecodable_prod dn (polyDecodable_list dn))
  have dShop := polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dJob) dn)
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ MultipurposeParallelPrecedenceMakespanFeasible i)
    (V := fun z => check z.1 z.2)
    (polyCanonical_prod cShop (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_prod dShop (polyDecodable_list (polyDecodable_prod dn dn)))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
    ?_ ?_ (fun _ _ => sound) (Polynomial.X ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := Instance) x <;> simp [multipurposeParallelPrecedenceMakespanDec, hx]
  · unfold check row nextTag compatible arc
    fun_prop
  · rintro i ⟨hw, hf⟩
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespan
