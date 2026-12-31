/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# No-wait unit open shop with precedence belongs to NP

A certificate is a list whose `j`-th entry gives the start of job `j`'s time window and the list
of its operation start times by machine. Missing entries count as zero and surplus entries are
ignored. The check runs over all pairs of operations. It tests that the machine count is positive,
that every listed job has unit operations, one per machine, and that arcs name listed jobs. It also
tests the windows, the deadline, the capacity of machines and jobs, and the precedence arcs. When
the check passes, start times strictly increase along arcs, so the precedence relation is acyclic.

The loops over machines run over the first listed job, never up to the binary machine count: an
empty job list needs no entries, however many machines the instance specifies.

For a well-formed feasible instance whose canonical encoding has length `N`, the certificate
built in the membership proof has encoded length at most `N * (4 * N ^ 2 + 6 * N + 3)`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceMakespan

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := UnitFlowShopPrecedenceMakespanInstance

/-- For each job, a window start and a list of operation start times by machine. -/
private abbrev Certificate := List (ℕ × List ℕ)

private def window (c : Certificate) (j : ℕ) : ℕ := (c.getD j (0, [])).1

private def start (c : Certificate) (k j : ℕ) : ℕ := (c.getD j (0, [])).2.getD k 0

private def check (i : Instance) (c : Certificate) : Bool :=
  let jobs := List.range i.2.1.length
  let machines := List.range (i.2.1.headD []).length
  decide (0 < i.1) &&
    (i.2.1.all fun job => decide (job.length = i.1) && job.all fun p => decide (p = 1)) &&
    (i.2.2.1.all fun a => decide (a.1 < i.2.1.length) && decide (a.2 < i.2.1.length)) &&
    jobs.all fun j => machines.all fun k =>
      decide (window c j ≤ start c k j) && decide (start c k j < window c j + i.1) &&
      decide (start c k j < i.2.2.2) &&
      jobs.all fun b => machines.all fun l =>
        (!decide (start c k j = start c l b) || decide (decide (j = b) = decide (k = l))) &&
        (!decide ((j, b) ∈ i.2.2.1) || decide (start c k j < start c l b))

attribute [local fun_prop] PolyRaw.le

private theorem check_poly : PolyRaw fun z : Instance × Certificate => check z.1 z.2 := by
  simp only [check, window, start]
  fun_prop

/-- For any instance and certificate, the check passes exactly when the machine count is positive,
all listed jobs are unit jobs with one operation per machine, all arcs name listed jobs and the
tabulated times satisfy the window, deadline, capacity and precedence conditions. -/
private theorem check_iff {i : Instance} {c : Certificate} : check i c = true ↔
    0 < i.1 ∧ UnitJobs i.1 i.2.1 ∧ (∀ a ∈ i.2.2.1, a.1 < i.2.1.length ∧ a.2 < i.2.1.length) ∧
    ∀ (j : Fin i.2.1.length) (k : Fin i.1),
      (window c j ≤ start c k j ∧ start c k j < window c j + i.1 ∧ start c k j < i.2.2.2) ∧
      ∀ (b : Fin i.2.1.length) (l : Fin i.1),
        (start c k j = start c l b → (j = b ↔ k = l)) ∧
        (Prec i.2.2.1 j b → start c k j < start c l b) := by
  obtain ⟨m, _ | ⟨job, jobs⟩, arcs, K⟩ := i
  · simp [check, UnitJobs]
  by_cases hm : job.length = m
  · simp [check, UnitJobs, Prec, hm, Fin.forall_iff, Fin.ext_iff, ← imp_iff_not_or, and_assoc]
  · simp [check, UnitJobs, hm]

private theorem check_sound {i : Instance} {c : Certificate} (h : check i c = true) :
    WellFormed i ∧ UnitOpenShopNoWaitPrecedenceMakespanFeasible i := by
  obtain ⟨hm, hunit, harcs, rows⟩ := check_iff.mp h
  have increasing {j b : Fin i.2.1.length} (p : Relation.TransGen (Prec i.2.2.1) j b) :
      start c 0 j < start c 0 b := by
    induction p with
    | single ha => exact ((rows _ ⟨0, hm⟩).2 _ ⟨0, hm⟩).2 ha
    | tail _ ha ih => exact ih.trans (((rows _ ⟨0, hm⟩).2 _ ⟨0, hm⟩).2 ha)
  exact ⟨⟨hm, hunit, harcs, fun j p => lt_irrefl _ (increasing p)⟩, fun k j => start c k j,
    ⟨fun k j b he => (((rows j k).2 b k).1 he).mpr rfl,
      fun j k l he => (((rows j k).2 j l).1 he).mp rfl, fun j b ha k l => ((rows j k).2 b l).2 ha⟩,
    fun j => ⟨window c j, fun k => ⟨(rows j k).1.1, (rows j k).1.2.1⟩⟩,
    fun k j => (rows j k).1.2.2⟩

private theorem check_complete {i : Instance} (hw : WellFormed i)
    (hf : UnitOpenShopNoWaitPrecedenceMakespanFeasible i) :
    let n := (bitEncode i).length
    ∃ c, check i c = true ∧ (bitEncode c).length ≤ n * (4 * n ^ 2 + 6 * n + 3) := by
  intro n
  obtain ⟨hm, hunit, harcs, -⟩ := hw
  obtain ⟨σ, ⟨hmach, hjob, hp⟩, hwin, hK⟩ := hf
  choose s hs using hwin
  let c : Certificate := List.ofFn fun j => (s j, List.ofFn fun k => σ k j)
  have hstart (k : Fin i.1) (j : Fin i.2.1.length) : start c k j = σ k j := by
    simp [start, c, List.getD]
  have hwindow (j : Fin i.2.1.length) : window c j = s j := by simp [window, c, List.getD]
  refine ⟨c, check_iff.mpr ⟨hm, hunit, harcs, fun j k => ?_⟩, ?_⟩
  · simp only [hstart, hwindow]
    refine ⟨⟨(hs j k).1, (hs j k).2, hK k j⟩, fun b l => ⟨fun he => ⟨?_, ?_⟩, (hp j b · k l)⟩⟩
    · rintro rfl
      exact hjob j he
    · rintro rfl
      exact hmach k he
  · have hi := PolyRaw.length_encode_snd_le i
    have hjobs := (PolyRaw.length_encode_fst_le i.2).trans hi
    have hKn := (PolyRaw.length_encode_snd_le i.2.2).trans
      ((PolyRaw.length_encode_snd_le i.2).trans hi)
    refine (PolyRaw.length_encode_list_le c (2 * n ^ 2 + 3 * n + 1) ?_).trans
      (Nat.mul_le_mul ?_ (by omega))
    · intro e he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
      -- A listed job has one entry per machine, so the machine count is at most `n` here.
      have hmn : i.1 ≤ n := (hunit _ (List.get_mem _ j)).1 ▸ (PolyRaw.length_le_encode_list _).trans
        ((PolyRaw.length_encode_mem_le (List.get_mem _ j)).trans hjobs)
      have hsj : s j ≤ i.2.2.2 := (hs j ⟨0, hm⟩).1.trans (Nat.le_of_succ_le (hK _ j))
      have hrow := (PolyRaw.length_encode_list_le (List.ofFn fun k => σ k j) n fun t ht => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
        exact (PolyRaw.length_encode_nat_mono (Nat.le_of_succ_le (hK k j))).trans hKn).trans
          (Nat.mul_le_mul_right _ (by simpa using hmn))
      have hsn : _ ≤ n := (PolyRaw.length_encode_nat_mono hsj).trans hKn
      rw [PolyRaw.length_encode_prod]
      nlinarith
    · simpa [c] using (PolyRaw.length_le_encode_list _).trans hjobs

/-- **NO-WAIT OPEN SHOP O|p_ij=1;prec;no-wait|Cmax belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem unitOpenShopNoWaitPrecedenceMakespan_mem_NP :
    unitOpenShopNoWaitPrecedenceMakespanDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  have hl := polyCanonical_list hn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw
    (P := fun i : Instance => WellFormed i ∧ UnitOpenShopNoWaitPrecedenceMakespanFeasible i)
    (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list hl)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn hn)) hn)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dl)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn)))
    (polyCanonical_list (polyCanonical_prod hn hl)) (polyDecodable_list (polyDecodable_prod dn dl))
    (fun x => ?_) check_poly (fun _ _ => check_sound)
    (.X * (4 * .X ^ 2 + 6 * .X + 3)) fun i h => ?_
  · cases hx : bitDecode (α := Instance) x <;> simp [unitOpenShopNoWaitPrecedenceMakespanDec, hx]
  · simpa using check_complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceMakespan
