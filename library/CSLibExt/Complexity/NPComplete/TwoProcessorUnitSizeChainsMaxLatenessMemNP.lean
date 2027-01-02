/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Two-processor unit tasks with sizes, chains and maximum lateness belong to NP

A certificate is a list of start times, read as one time per task; missing entries read as zero and
further entries are ignored. For every task, the check on the decoded instance and certificate adds
the sizes of the tasks with the same start time, and compares `start + due⁻ + K⁻` with `due⁺ + K⁺`
in natural numbers. It rules out cycles of arcs by requiring that the start times increase along
every arc.

In a schedule with maximum lateness at most `K`, the start time of each task is less than its
`due⁺ + K⁺`. Hence a yes-instance whose canonical encoding has length `n` has an accepted
certificate with an encoding of length at most `n (2 n + 1)`, namely the start times of such a
schedule. The shared theorem on verifiers for decoded values then gives membership in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs (ChainsWellFormed)

private abbrev Input := TwoProcessorUnitSizeChainsMaxLatenessInstance

/-! ### The check on decoded data -/

-- The arcs `es` are distinct and join numbers below `n`, no two of them share a source or a target,
-- and the start times in `w` increase along each of them.
private def arcs (n : ℕ) (es : List (ℕ × ℕ)) (w : List ℕ) : Bool :=
  decide (es.dedup = es) && es.all fun a =>
    decide (a.1 < n) && decide (a.2 < n) && decide (w.getD a.1 0 < w.getD a.2 0) &&
      es.all fun b => !(decide (a.1 = b.1) || decide (a.2 = b.2)) || decide (a = b)

-- The sizes of the tasks in `ts` that start at time `u` add up to at most `2`.
private def slot (ts : List (ℕ × ℕ × ℕ)) (w : List ℕ) (u : ℕ) : Bool :=
  decide (((List.range ts.length).map fun j =>
    if w.getD j 0 = u then (ts.getD j (0, 0, 0)).1 else 0).sum ≤ 2)

-- Task `j` in `ts`, started at its time in `w`, has lateness at most `K.1 - K.2`.
private def onTime (ts : List (ℕ × ℕ × ℕ)) (K : ℕ × ℕ) (w : List ℕ) (j : ℕ) : Bool :=
  decide (w.getD j 0 + (ts.getD j (0, 0, 0)).2.2 + K.2 < (ts.getD j (0, 0, 0)).2.1 + K.1)

-- The check of a list `w` of start times for the tasks `ts`, the arcs `es` and the bound `K`.
private def check : Input × List ℕ → Bool
  | ((ts, es, K), w) =>
    !ts.isEmpty && (ts.all fun t => decide (t.1 = 1) || decide (t.1 = 2)) &&
      arcs ts.length es w &&
      (List.range ts.length).all fun j => slot ts w (w.getD j 0) && onTime ts K w j

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check arcs slot onTime
  fun_prop

/-! ### Correctness of the check -/

private theorem arcs_iff (n : ℕ) (es : List (ℕ × ℕ)) (w : List ℕ) : arcs n es w = true ↔
    ChainsWellFormed n es ∧
      ∀ a b : Fin n, (a.val, b.val) ∈ es → w.getD a 0 + 1 ≤ w.getD b 0 := by
  simp only [arcs, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, List.dedup_eq_self]
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨⟨hd, fun a ha => (h a ha).1.1, by grind, by grind, fun j hj => ?_⟩,
      fun a b hab => (h _ hab).1.2⟩
    -- The start times increase along every arc, so no path of arcs is closed.
    have := hj.lift (p := (· < ·)) (w.getD · 0) fun a b hab => (h _ hab).1.2
    rw [Relation.transGen_eq_self] at this
    exact lt_irrefl _ this
  · rintro ⟨⟨hd, hb, hs, ht, -⟩, h⟩
    refine ⟨hd, fun a ha => ⟨⟨hb a ha, h ⟨a.1, (hb a ha).1⟩ ⟨a.2, (hb a ha).2⟩ ha⟩, by grind⟩⟩

private theorem slot_iff (ts : List (ℕ × ℕ × ℕ)) (w : List ℕ) (u : ℕ) : slot ts w u = true ↔
    ∑ j ∈ Finset.univ.filter (fun j : Fin ts.length => w.getD j 0 = u), (ts.get j).1 ≤ 2 := by
  have h := Finset.sum_range (n := ts.length) fun j =>
    if w.getD j 0 = u then (ts.getD j (0, 0, 0)).1 else 0
  simp only [Fin.is_lt, List.getD_eq_getElem ts] at h
  rw [slot, decide_eq_true_eq, Finset.sum_filter]
  exact iff_of_eq (congrArg (· ≤ 2) h)

private theorem check_iff (i : Input) (w : List ℕ) : check (i, w) = true ↔ WellFormed i ∧
    (∀ u, ∑ j ∈ Finset.univ.filter (fun j : Fin i.1.length => w.getD j 0 = u),
      (i.1.get j).1 ≤ 2) ∧
    (∀ a b : Fin i.1.length, (a.val, b.val) ∈ i.2.1 → w.getD a 0 + 1 ≤ w.getD b 0) ∧
    ∀ j : Fin i.1.length, ((w.getD j 0 + 1 : ℕ) : ℤ) - intOf (i.1.get j).2 ≤ intOf i.2.2 := by
  have slots : (∀ j : Fin i.1.length, slot i.1 w (w.getD j 0) = true) ↔
      ∀ u, slot i.1 w u = true := by
    refine ⟨fun h u => ?_, fun h j => h _⟩
    by_cases hu : ∃ j : Fin i.1.length, w.getD j 0 = u
    · exact hu.elim fun j hj => hj ▸ h j
    · rw [slot_iff, Finset.filter_false_of_mem fun j _ hj => hu ⟨j, hj⟩]
      simp
  have late (j : Fin i.1.length) : onTime i.1 i.2.2 w j = true ↔
      ((w.getD j 0 + 1 : ℕ) : ℤ) - intOf (i.1.get j).2 ≤ intOf i.2.2 := by
    simp only [onTime, decide_eq_true_eq, Fin.is_lt, List.getD_eq_getElem i.1, intOf,
      List.get_eq_getElem]
    omega
  have all (p : ℕ → Bool) : (∀ j ∈ List.range i.1.length, p j = true) ↔
      ∀ j : Fin i.1.length, p j = true := by simp [Fin.forall_iff]
  simp only [check, Bool.and_eq_true, List.all_eq_true, all, forall_and, slots, late, arcs_iff,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, WellFormed]
  simp only [slot_iff]
  exact ⟨fun ⟨⟨⟨hn, hz⟩, hc, ha⟩, hs, hl⟩ => ⟨⟨hn, hz, hc⟩, hs, ha, hl⟩,
    fun ⟨⟨hn, hz, hc⟩, hs, ha, hl⟩ => ⟨⟨⟨hn, hz⟩, hc, ha⟩, hs, hl⟩⟩

/-! ### Certificates of feasible instances -/

private theorem complete (i : Input)
    (h : WellFormed i ∧ TwoProcessorUnitSizeChainsMaxLatenessFeasible i) :
    ∃ w, check (i, w) = true ∧ (bitEncode w).length ≤
      (Polynomial.X * (2 * Polynomial.X + 1)).eval (bitEncode i).length := by
  obtain ⟨hw, S, hs, hp, hl⟩ := h
  have hget (j : Fin i.1.length) : (List.ofFn S).getD j 0 = S j := by simp
  refine ⟨List.ofFn S, (check_iff i _).mpr (by simpa only [hget] using ⟨hw, hs, hp, hl⟩), ?_⟩
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun b hb => ?_).trans ?_
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    have hj : S j ≤ (i.1.get j).2.1 + i.2.2.1 := by
      have := hl j
      simp only [intOf] at this
      omega
    have h₁ := PolyRaw.length_encode_nat_mono hj
    have h₂ := PolyRaw.length_encode_add_le (i.1.get j).2.1 i.2.2.1
    have h₃ := PolyRaw.length_encode_mem_le (i.1.get_mem j)
    simp only [PolyRaw.length_encode_prod] at h₃ ⊢
    omega
  · have := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    simpa using this

/-- **MULTIPROCESSOR-TASK SCHEDULING `P2|chains;p_i=1;size_i|L_max` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitSizeChainsMaxLateness_mem_NP :
    twoProcessorUnitSizeChainsMaxLatenessDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ TwoProcessorUnitSizeChainsMaxLatenessFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cp))
      (polyCanonical_prod (polyCanonical_list cp) cp))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dp))
      (polyDecodable_prod (polyDecodable_list dp) dp))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyRaw_check
    (fun i w h => ?_) _ complete
  · unfold twoProcessorUnitSizeChainsMaxLatenessDec
    cases bitDecode (α := Input) x <;> simp
  · obtain ⟨hw, h⟩ := (check_iff i w).mp h
    exact ⟨hw, _, h⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness
