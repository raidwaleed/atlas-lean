/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespanDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.FinRange

/-!
# Parallel batching with unit jobs and precedence constraints

`unitPrecedenceParallelBatchingMakespan_mem_NP` proves membership in NP using a table
of job numbers, start times and slots within batches.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespan

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open PrecedenceConstrainedScheduling (Task running taskLength Prec
  PrecedenceConstrainedSchedulingInstance PrecedenceConstrainedSchedulingFeasible)

section Helpers

-- The job number is the row index. Distinct (slot, start time) pairs prevent collisions.
private abbrev Row := ℕ × ℕ

private def valid (i : PrecedenceConstrainedSchedulingInstance) (w : List Row) : Prop :=
  w.length = i.1.length ∧
  (∀ l ∈ i.1, l = 1) ∧
  0 < i.2.1 ∧ i.2.1 < i.1.length ∧ 0 < i.2.2.2 ∧
  w.Nodup ∧ (∀ r ∈ w, r.1 < i.2.1 ∧ r.2 < i.2.2.2) ∧
  ∀ p ∈ i.2.2.1, p.1 < i.1.length ∧ p.2 < i.1.length ∧
    (∀ q ∈ i.2.2.1, p.2 = q.1 → (p.1, q.2) ∈ i.2.2.1) ∧
    (w.getD p.1 (0, 0)).2 < (w.getD p.2 (0, 0)).2

open Classical in
private theorem checkValid :
    PolyRaw (fun z : PrecedenceConstrainedSchedulingInstance × List Row =>
      decide (valid z.1 z.2)) := by
  simp only [valid, ← List.dedup_eq_self, List.decide_forall_mem, Bool.decide_and,
    decide_implies, dite_eq_ite]
  fun_prop

private theorem unitLength {i : PrecedenceConstrainedSchedulingInstance}
    (h : ∀ l ∈ i.1, l = 1) (t : Task i) :
    taskLength i t = 1 := h _ (List.get_mem _ _)

private theorem active {i : PrecedenceConstrainedSchedulingInstance}
    (h : ∀ l ∈ i.1, l = 1) (σ : Task i → ℕ)
    (t : Task i) (u : ℕ) : t ∈ running i σ u ↔ σ t = u := by
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, unitLength h]
  omega

private theorem sound {i : PrecedenceConstrainedSchedulingInstance}
    {w : List Row} (h : valid i w) :
    WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i := by
  obtain ⟨hn, hl, hb, hbn, hd, hnd, rows, edges⟩ := h
  let row := fun t : Task i => w.getD t.val (0, 0)
  have get (t : Task i) : row t = w[t.val]'(hn.symm ▸ t.isLt) := List.getD_eq_getElem _ _ _
  have mem (t : Task i) : row t ∈ w := by
    rw [get]
    exact List.getElem_mem _
  let σ := fun t => (row t).2
  have order (t s : Task i) (hp : Prec i t s) : σ t < σ s := (edges _ hp).2.2.2
  refine ⟨⟨⟨hl, hb, fun p hp => ?_, ?_, hd⟩, hbn⟩, σ, ?_, ?_, ?_⟩
  · exact ⟨(edges p hp).1, (edges p hp).2.1⟩
  · refine { irrefl := fun t ht => lt_irrefl _ (order t t ht), trans := ?_ }
    intro a b c hab hbc
    exact (edges _ hab).2.2.1 _ hbc rfl
  · intro u
    let slot : ↥(running i σ u) → Fin i.2.1 :=
      fun t => ⟨(row t.val).1, (rows _ (mem t.val)).1⟩
    have hinj : Function.Injective slot := by
      intro t s he
      have ht := (active hl σ _ u).mp t.property
      have hs := (active hl σ _ u).mp s.property
      have eq : row t.val = row s.val := Prod.ext (congrArg Fin.val he) (ht.trans hs.symm)
      rw [get, get] at eq
      exact Subtype.ext (Fin.ext (hnd.getElem_inj_iff.mp eq))
    simpa using Fintype.card_le_of_injective slot hinj
  · intro t
    rw [unitLength hl]
    exact (rows _ (mem t)).2
  · intro t s hp
    rw [unitLength hl]
    exact order t s hp

-- Number the jobs running at each time by distinct slots in the batch.
private theorem slots {i : PrecedenceConstrainedSchedulingInstance}
    (hl : ∀ l ∈ i.1, l = 1) (σ : Task i → ℕ)
    (hc : ∀ u, (running i σ u).card ≤ i.2.1) :
    ∃ f : Task i → Fin i.2.1, ∀ t s, σ t = σ s → f t = f s → t = s := by
  classical
  have emb (u : ℕ) : Nonempty (↥(running i σ u) ↪ Fin i.2.1) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using hc u
  let e := fun u => Classical.choice (emb u)
  let f := fun t => e (σ t) ⟨t, (active hl σ t _).mpr rfl⟩
  have same (t : Task i) (u : ℕ) (h : σ t = u) :
      f t = e u ⟨t, (active hl σ t u).mpr h⟩ := by
    subst u
    rfl
  refine ⟨f, fun t s h he => ?_⟩
  rw [same t _ h, same s _ rfl] at he
  exact congrArg Subtype.val ((e _).injective he)

private theorem complete {i : PrecedenceConstrainedSchedulingInstance} (hw : WellFormed i)
    (hf : PrecedenceConstrainedSchedulingFeasible i) : ∃ w, valid i w := by
  obtain ⟨⟨hl, hb, hp, ho, hd⟩, hbn⟩ := hw
  obtain ⟨σ, hc, ht, hs⟩ := hf
  obtain ⟨f, hinj⟩ := slots hl σ hc
  let row := fun t : Task i => ((f t).val, σ t)
  refine ⟨List.ofFn row, List.length_ofFn, hl, hb, hbn, hd, ?_, ?_, ?_⟩
  · apply List.nodup_ofFn.mpr
    intro t s he
    exact hinj t s (congrArg Prod.snd he) (Fin.ext (congrArg Prod.fst he))
  · intro r hr
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hr
    have h := ht t
    rw [unitLength hl] at h
    exact ⟨(f t).isLt, h⟩
  · intro p hmem
    obtain ⟨ha, hb'⟩ := hp p hmem
    let a : Task i := ⟨p.1, ha⟩
    let b : Task i := ⟨p.2, hb'⟩
    refine ⟨ha, hb', ?_, ?_⟩
    · intro q hq he
      let c : Task i := ⟨q.2, (hp q hq).2⟩
      have hbc : Prec i b c := by
        change (p.2, q.2) ∈ i.2.2.1
        rw [he]
        exact hq
      exact ho.trans a b c hmem hbc
    · have h := hs a b hmem
      rw [unitLength hl] at h
      rw [List.getD_eq_getElem _ _ (by simpa using ha),
        List.getD_eq_getElem _ _ (by simpa using hb'), List.getElem_ofFn, List.getElem_ofFn]
      exact h

private theorem short {i : PrecedenceConstrainedSchedulingInstance} {w : List Row}
    (h : valid i w) : (bitEncode w).length ≤
      (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨hn, -, -, -, -, -, rows, -⟩ := h
  have len := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  refine (PolyRaw.length_encode_list_le w (bitEncode i).length ?_).trans
    (Nat.mul_le_mul_right _ (hn.trans_le len))
  intro r hr
  obtain ⟨hs, ht⟩ := rows r hr
  have := PolyRaw.length_encode_nat_mono hs.le
  have := PolyRaw.length_encode_nat_mono ht.le
  simp only [PolyRaw.length_encode_prod]
  omega

end Helpers

/-- **PARALLEL BATCHING `1|prec;p_i=1;p-batch;b<n|C_max` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem unitPrecedenceParallelBatchingMakespan_mem_NP :
    unitPrecedenceParallelBatchingMakespanDec ∈ Cslib.Complexity.NP
    := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i)
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod cn (polyCanonical_prod cp cn)))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod dn (polyDecodable_prod dp dn)))
    cp dp ?_ checkValid ?_ (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := PrecedenceConstrainedSchedulingInstance) x <;>
      simp [unitPrecedenceParallelBatchingMakespanDec, hx]
  · intro i w h
    exact sound (of_decide_eq_true h)
  · rintro i ⟨hw, hf⟩
    obtain ⟨w, h⟩ := complete hw hf
    exact ⟨w, decide_eq_true h, by simpa using short h⟩

end MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespan
