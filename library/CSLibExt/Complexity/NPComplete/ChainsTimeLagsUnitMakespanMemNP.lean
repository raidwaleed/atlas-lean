/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.FinRange

/-!
# Single-machine makespan with chains, time lags and unit jobs belongs to NP

The certificate lists start times in job order. The verifier checks that every processing time
is one, that there is one start per job, and that the starts are distinct and below the deadline.
It checks that no source or target occurs twice in its respective role and that each arc
`(j, k, l)` joins two jobs with `start j + l < start k`. Since lags are nonnegative, starts
strictly increase along arcs, ruling out cycles.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespan

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Edge := ℕ × ℕ × ℕ

private def offset (s : List ℕ) (e : Edge) : ℕ := s.getD e.1 0 + e.2.2

private abbrev respects (s : List ℕ) (e : Edge) : Prop :=
  e.1 < s.length ∧ e.2.1 < s.length ∧ offset s e < s.getD e.2.1 0

private abbrev Valid (i : ChainsTimeLagsUnitMakespanInstance) (s : List ℕ) : Prop :=
  i.1 = List.replicate s.length 1 ∧ (∀ t ∈ s, t < i.2.2) ∧ s.Nodup ∧
    (i.2.1.map Prod.fst).Nodup ∧ (i.2.1.map fun e => e.2.1).Nodup ∧
    ∀ e ∈ i.2.1, respects s e

private theorem valid_iff (i : ChainsTimeLagsUnitMakespanInstance) :
    (∃ s, Valid i s) ↔ WellFormed i ∧ ChainsTimeLagsUnitMakespanFeasible i := by
  constructor
  · rintro ⟨s, hp, ht, hs, ha, hb, he⟩
    obtain ⟨hlen, hone⟩ := List.eq_replicate_iff.mp hp
    have unit (j : Job i) : processingTime i j = 1 := hone _ (i.1.get_mem j)
    let σ (j : Job i) := s.getD j.val 0
    have hj (j : Job i) : j.val < s.length := hlen ▸ j.isLt
    have lag (j k : Job i) (l : ℕ) (h : (j.val, k.val, l) ∈ i.2.1) : σ j + l < σ k :=
      (he _ h).2.2
    have inc : Arc i ≤ fun j k => σ j < σ k := by
      rintro j k ⟨l, h⟩
      exact lt_of_le_of_lt (Nat.le_add_right _ _) (lag j k l h)
    have acyclic (j : Job i) (h : Relation.TransGen (Arc i) j j) : False := by
      have h' : Relation.TransGen (· < ·) (σ j) (σ j) :=
        Relation.TransGen.lift (p := (· < ·)) σ inc j j h
      rw [Relation.transGen_eq_self] at h'
      exact lt_irrefl _ h'
    refine ⟨⟨hone, ?_, ha, hb, acyclic⟩, σ, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro e h
      rw [hlen]
      exact ⟨(he e h).1, (he e h).2.1⟩
    · intro j k h
      unfold σ at h
      rw [List.getD_eq_getElem _ _ (hj j), List.getD_eq_getElem _ _ (hj k)] at h
      exact Fin.ext (hs.getElem_inj_iff.mp h)
    · intro j k h
      rw [unit]
      exact h
    · intro j k l h
      rw [unit, Nat.add_right_comm]
      exact lag j k l h
    · intro j
      rw [unit]
      unfold σ
      rw [List.getD_eq_getElem _ _ (hj j)]
      exact ht _ (List.getElem_mem _)
  · rintro ⟨⟨hp, hb, ha, hc, -⟩, σ, hσ, hl, ht⟩
    have unit (j : Job i) : processingTime i j = 1 := hp _ (i.1.get_mem j)
    refine ⟨List.ofFn σ, by rw [List.length_ofFn, List.eq_replicate_length]; exact hp,
      ?_, List.nodup_ofFn.mpr hσ.1, ha, hc, ?_⟩
    · intro t h
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      have := ht j
      rw [unit] at this
      exact this
    · rintro ⟨j, k, l⟩ h
      obtain ⟨hj, hk⟩ := hb _ h
      have hlag := hl ⟨j, hj⟩ ⟨k, hk⟩ l h
      rw [unit, Nat.add_right_comm] at hlag
      simp only [respects, offset, List.length_ofFn]
      refine ⟨hj, hk, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simpa using hj),
        List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn, List.getElem_ofFn]
      exact hlag

private def check (z : ChainsTimeLagsUnitMakespanInstance × List ℕ) : Bool :=
  decide (Valid z.1 z.2)

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [Valid, respects, offset, List.eq_replicate_iff, ← List.dedup_eq_self,
    Bool.decide_and, List.decide_forall_mem]
  fun_prop

/-- **SINGLE-MACHINE MAKESPAN with chains, time lags and unit processing times belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem chainsTimeLagsUnitMakespan_mem_NP :
    chainsTimeLagsUnitMakespanDec ∈ Cslib.Complexity.NP := by
  have starts := polyCanonical_list polyCanonical_nat
  have starts' := polyDecodable_list polyDecodable_nat
  have edge : PolyCanonical Edge :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have edge' : PolyDecodable Edge :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ ChainsTimeLagsUnitMakespanFeasible i)
    (polyCanonical_prod starts (polyCanonical_prod (polyCanonical_list edge) polyCanonical_nat))
    (polyDecodable_prod starts' (polyDecodable_prod (polyDecodable_list edge') polyDecodable_nat))
    starts starts' ?_ polyCheck ?_ (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases h : bitDecode (α := ChainsTimeLagsUnitMakespanInstance) x <;>
      simp [chainsTimeLagsUnitMakespanDec, h]
  · intro i s h
    exact (valid_iff i).mp ⟨s, of_decide_eq_true h⟩
  · intro i hi
    obtain ⟨s, hs⟩ := (valid_iff i).mpr hi
    refine ⟨s, decide_eq_true hs, ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one]
    refine (PolyRaw.length_encode_list_le s (bitEncode i).length ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · intro t ht
      exact (PolyRaw.length_encode_nat_mono (hs.2.1 t ht).le).trans
        ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i))
    · rw [← (List.eq_replicate_iff.mp hs.1).1]
      exact (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)

end MetaMathlibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespan
