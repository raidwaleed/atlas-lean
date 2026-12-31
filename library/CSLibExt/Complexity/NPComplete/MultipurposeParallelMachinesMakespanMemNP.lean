/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Pairwise

/-!
# Multipurpose parallel machines with a makespan bound: membership in NP

One entry per job gives a positive tag, a machine and both endpoints of the processing
interval. Strictly increasing tags distinguish even identical jobs. A shifted comparison
checks this order, so a double loop over entries can skip self-comparisons by tag.
The verifier compares binary machine numbers and times without enumerating either range.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespan

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible)
open MultipurposeParallelTwoMachinesMakespan (MultipurposeParallelTwoMachinesMakespanFeasible)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Entry := ℕ × ℕ × ℕ × ℕ
private abbrev Job := List (ℕ × List ℕ)
private def marker : Entry := (0, 0, 0, 0)

private def step (p q : Entry) : Bool := decide (q.1 = 0) || decide (p.1 < q.1)

private def ordered (p : Entry) (c : List Entry) : Bool :=
  c.all (fun e => decide (0 < e.1)) &&
    ((p :: c).zip (c ++ [marker])).all fun t => step t.1 t.2

private theorem ordered_iff (p : Entry) (c : List Entry) :
    ordered p c = true ↔ (p :: c).Pairwise (fun a b => a.1 < b.1) := by
  induction c generalizing p with
  | nil => simp [ordered, step, marker]
  | cons e c ih =>
    have h : ordered p (e :: c) = true ↔ p.1 < e.1 ∧ ordered e c = true := by
      simp only [ordered, List.all_cons, List.cons_append, List.zip_cons_cons, step,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      grind
    rw [h, ih, List.pairwise_cons (a := p)]
    constructor
    · rintro ⟨hp, ht⟩
      refine ⟨?_, ht⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact hp.trans ((List.pairwise_cons.mp ht).1 q hq)
    · exact fun h => ⟨h.1 e List.mem_cons_self, h.2⟩

private def compatible (e f : Entry) : Bool :=
  decide (e.1 = f.1) || !decide (e.2.1 = f.2.1) ||
    decide (e.2.2.1 = e.2.2.2) || decide (f.2.2.1 = f.2.2.2) ||
    !decide (f.2.2.1 < e.2.2.2) || !decide (e.2.2.1 < f.2.2.2)

private theorem compatible_iff (e f : Entry) : compatible e f = true ↔
    (e.1 ≠ f.1 → e.2.1 = f.2.1 → e.2.2.1 ≠ e.2.2.2 → f.2.2.1 ≠ f.2.2.2 →
      e.2.2.2 ≤ f.2.2.1 ∨ f.2.2.2 ≤ e.2.2.1) := by
  simp [compatible]
  grind

private def jobOK (m k : ℕ) (job : Job) (e : Entry) : Bool :=
  decide (job.length = 1) && job.all fun o =>
    (o.2.all fun a => decide (0 < a) && !decide (m < a)) &&
    (o.2.any fun a => decide (a = e.2.1)) &&
    decide (e.2.2.1 + o.1 = e.2.2.2) && !decide (k < e.2.2.2)

private theorem jobOK_iff (m k : ℕ) (job : Job) (e : Entry) :
    jobOK m k job e = true ↔ job.length = 1 ∧ ∀ o ∈ job,
      (∀ a ∈ o.2, 1 ≤ a ∧ a ≤ m) ∧ e.2.1 ∈ o.2 ∧
      e.2.2.1 + o.1 = e.2.2.2 ∧ e.2.2.2 ≤ k := by
  simp [jobOK, List.all_eq_true, List.any_eq_true, and_assoc, Nat.succ_le_iff]

private def check (i : MPMJobShopInstance) (c : List Entry) : Bool :=
  decide (0 < i.1) && (decide (i.2.1.length = c.length) &&
    (i.2.1.zip c).all fun p => jobOK i.1 i.2.2 p.1 p.2) &&
    ordered marker c && c.all fun e => c.all (compatible e)

private theorem sound {i : MPMJobShopInstance} {c : List Entry} (h : check i c = true) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesMakespanFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ordered_iff,
    compatible_iff] at h
  obtain ⟨⟨⟨hm, hl, hj⟩, ho⟩, hc⟩ := h
  let get (j : Fin i.2.1.length) := c.get (j.cast hl)
  have rows (j : Fin i.2.1.length) := by
    have hj' := List.forall_mem_iff_getElem.mp hj j.val (by simp [← hl])
    rw [List.getElem_zip] at hj'
    exact (jobOK_iff i.1 i.2.2 (i.2.1.get j) (get j)).mp hj'
  have one : ∀ job ∈ i.2.1, job.length = 1 :=
    List.forall_mem_iff_get.mpr fun j => (rows j).1
  have row (t : Operation i) := (rows t.1).2 _ (List.get_mem _ t.2)
  refine ⟨⟨⟨rfl, fun l hl' => List.ne_nil_of_length_pos (by rw [one l hl']; decide),
    ?_, ?_⟩, hm, one⟩, fun t => (get t.1).2.1, fun t => (get t.1).2.2.1,
    ⟨fun t => (row t).2.1, ?_, ?_⟩, ?_⟩
  · rw [List.forall_mem_iff_get]
    exact fun j o hmem => List.ne_nil_of_mem ((rows j).2 o hmem).2.1
  · rw [List.forall_mem_iff_get]
    exact fun j o hmem => ((rows j).2 o hmem).1
  · intro t u hne he ht hu
    have hd : t.1 ≠ u.1 := by
      obtain ⟨j, a⟩ := t
      obtain ⟨l, b⟩ := u
      change j ≠ l
      rintro rfl
      have hlen := (rows j).1
      exact hne (by rw [show a = b from Fin.ext (by omega)])
    have htag : (get t.1).1 ≠ (get u.1).1 := by
      have hs := (List.pairwise_cons.mp ho).2
      rcases lt_or_gt_of_ne hd with hlt | hgt
      · exact Nat.ne_of_lt (hs.rel_get_of_lt (a := t.1.cast hl) (b := u.1.cast hl) hlt)
      · exact Nat.ne_of_gt (hs.rel_get_of_lt (a := u.1.cast hl) (b := t.1.cast hl) hgt)
    have et : (get t.1).2.2.1 + opLength i t = (get t.1).2.2.2 := (row t).2.2.1
    have eu : (get u.1).2.2.1 + opLength i u = (get u.1).2.2.2 := (row u).2.2.1
    rw [et, eu]
    exact hc (get t.1) (List.get_mem _ _) (get u.1) (List.get_mem _ _) htag he
      (by omega) (by omega)
  · intro j a b hab
    have := (rows j).1
    omega
  · intro t
    exact (row t).2.2.1.le.trans (row t).2.2.2

private def onlyOp {i : MPMJobShopInstance} (h : WellFormed i) (j : Fin i.2.1.length) :
    Operation i := ⟨j, 0, by rw [h.2.2 _ (List.get_mem _ _)]; decide⟩

private def recordOf {i : MPMJobShopInstance} (h : WellFormed i) (a s : Operation i → ℕ)
    (j : Fin i.2.1.length) : Entry :=
  let t := onlyOp h j
  (j.val + 1, a t, s t, s t + opLength i t)

private theorem complete {i : MPMJobShopInstance} (h : WellFormed i) {a s : Operation i → ℕ}
    (hs : MultiPurposeJobShopThreeJobs.IsMPMJobShopSchedule i a s)
    (hk : ∀ t, s t + opLength i t ≤ i.2.2) : check i (List.ofFn (recordOf h a s)) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ordered_iff,
    compatible_iff, List.length_ofFn]
  refine ⟨⟨⟨h.2.1, trivial, ?_⟩, ?_⟩, ?_⟩
  · rw [List.forall_mem_iff_getElem]
    intro n hn
    rw [List.getElem_zip, List.getElem_ofFn, jobOK_iff]
    have hj : n < i.2.1.length := by simpa using hn
    let j : Fin i.2.1.length := ⟨n, hj⟩
    have hone := h.2.2 _ (List.get_mem i.2.1 j)
    refine ⟨hone, fun o ho => ?_⟩
    have he : o = (i.2.1.get j).get (onlyOp h j).2 := by
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp (show o ∈ i.2.1.get j from ho)
      congr 1
      exact Fin.ext (by omega)
    refine ⟨h.1.2.2.2 _ (List.get_mem _ j) _ ho, ?_⟩
    rw [he]
    exact ⟨hs.1 (onlyOp h j), rfl, hk (onlyOp h j)⟩
  · rw [List.pairwise_cons]
    constructor
    · intro e he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
      exact Nat.succ_pos _
    · apply List.pairwise_iff_getElem.mpr
      intro n m hn hm hnm
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact Nat.succ_lt_succ hnm
  · intro e he f hf
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hf
    simp only [recordOf]
    intro hne heq hj hl
    apply hs.2.1 _ _ _ heq (by omega) (by omega)
    exact fun he => hne (congrArg (fun t : Operation i => t.1.val + 1) he)

attribute [local fun_prop] PolyRaw.zip in
private theorem polyCheck :
    PolyRaw (fun z : MPMJobShopInstance × List Entry => check z.1 z.2) := by
  unfold check jobOK ordered step compatible
  fun_prop

open Cslib.Complexity.PolyTimeKit in
private theorem short {i : MPMJobShopInstance} (h : WellFormed i) {a s : Operation i → ℕ}
    (ha : ∀ t, a t ∈ eligible i t) (hk : ∀ t, s t + opLength i t ≤ i.2.2) :
    (bitEncode (List.ofFn (recordOf h a s))).length ≤
      (bitEncode i).length * (6 * (bitEncode i).length + 1) := by
  have hlen := PolyRaw.length_le_encode_list i.2.1
  refine (length_bitEncode_list_le (m := 3 * (bitEncode i).length) ?_).trans ?_
  · intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    let t := onlyOp h j
    have htag := size_le_self (j.val + 1)
    have hm := Nat.size_le_size
      (h.1.2.2.2 _ (List.get_mem _ t.1) _ (List.get_mem _ t.2) _ (ha t)).2
    have hs := Nat.size_le_size ((Nat.le_add_right _ _).trans (hk t))
    have hf := Nat.size_le_size (hk t)
    change (bitEncode (j.val + 1, a t, s t, s t + opLength i t)).length ≤ _
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  · rw [List.length_ofFn, ← Nat.mul_assoc 2 3]
    apply Nat.mul_le_mul_right
    simp only [length_bitEncode_prod]
    omega

/-- **`PMPM||C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeParallelMachinesMakespan_mem_NP :
    multipurposeParallelMachinesMakespanDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ MultipurposeParallelTwoMachinesMakespanFeasible i)
    (polyCanonical_prod c (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod c (polyCanonical_list c)))) c))
    (polyDecodable_prod d (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod d (polyDecodable_list d)))) d))
    (polyCanonical_list (polyCanonical_prod c (polyCanonical_prod c (polyCanonical_prod c c))))
    (polyDecodable_list (polyDecodable_prod d (polyDecodable_prod d (polyDecodable_prod d d))))
    ?_ polyCheck (fun _ _ => sound) (Polynomial.X * (Polynomial.C 6 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := MPMJobShopInstance) x <;>
      simp [multipurposeParallelMachinesMakespanDec, hx]
  · rintro i ⟨h, a, s, hs, hk⟩
    refine ⟨List.ofFn (recordOf h a s), complete h hs hk, ?_⟩
    simpa using short h hs.1 hk

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespan
