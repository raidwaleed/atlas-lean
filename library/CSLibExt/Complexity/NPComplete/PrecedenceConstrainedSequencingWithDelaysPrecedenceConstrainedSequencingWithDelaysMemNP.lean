/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelaysDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.OfFn

/-!
# PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS belongs to NP

This module proves `precedenceConstrainedSequencingWithDelays_mem_NP`.
The certificate lists binary start times. The verifier checks distinctness, the time bound,
and every precedence edge. Strictly increasing start times also certify acyclicity.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The certificate `ss` lists one start time per task. For the instance `(delays, edges, D, K)`, the
-- start times are distinct and less than `K`, `D` and `K` are positive, every delay is at most `D`,
-- and every edge names two tasks, the second starting later than the first plus its delay.
private def Checks (i : PrecedenceConstrainedSequencingWithDelaysInstance) (ss : List ℕ) : Prop :=
  ss.length = i.1.length ∧ ss.Nodup ∧ (∀ s ∈ ss, s < i.2.2.2) ∧
    0 < i.2.2.1 ∧ (∀ d ∈ i.1, d ≤ i.2.2.1) ∧ 0 < i.2.2.2 ∧
    ∀ e ∈ i.2.1, (e.1 < i.1.length ∧ e.2 < i.1.length) ∧
      ss.getD e.1 0 + i.1.getD e.1 0 < ss.getD e.2 0

-- The start times `σ` pass exactly when the instance is well-formed and `σ` is injective, obeys the
-- delay on every edge and finishes by `K`. Acyclicity holds as `σ` strictly increases along edges.
private theorem checks_ofFn {i : PrecedenceConstrainedSequencingWithDelaysInstance}
    {σ : Task i → ℕ} : Checks i (List.ofFn σ) ↔ WellFormed i ∧ Function.Injective σ ∧
      (∀ t t', Edge i t t' → σ t + delay i t < σ t') ∧ ∀ t, σ t + 1 ≤ i.2.2.2 := by
  have hedge (a b : Task i) : (List.ofFn σ).getD a 0 + i.1.getD a 0 < (List.ofFn σ).getD b 0 ↔
      σ a + delay i a < σ b := by simp [delay]
  simp only [Checks, List.length_ofFn, List.nodup_ofFn, List.forall_mem_ofFn_iff, true_and]
  constructor
  · rintro ⟨hσ, hb, hD, hd, hK, he⟩
    have hlt (a b : Task i) (h : Edge i a b) := (hedge a b).mp (he _ h).2
    refine ⟨⟨fun e h => (he e h).1, fun t h => ?_, hD, hd, hK⟩, hσ, hlt, hb⟩
    have hacyc {a b : Task i} (h : Relation.TransGen (Edge i) a b) : σ a < σ b := by
      induction h with
      | single h => exact (Nat.le_add_right _ _).trans_lt (hlt _ _ h)
      | tail _ h ih => exact ih.trans ((Nat.le_add_right _ _).trans_lt (hlt _ _ h))
    exact (hacyc h).false
  · rintro ⟨⟨he, -, hD, hd, hK⟩, hσ, hlt, hb⟩
    exact ⟨hσ, hb, hD, hd, hK, fun e h => ⟨he e h,
      (hedge ⟨e.1, (he e h).1⟩ ⟨e.2, (he e h).2⟩).mpr (hlt _ _ h)⟩⟩

attribute [local fun_prop] PolyRaw.le

/-- **PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceConstrainedSequencingWithDelays_mem_NP :
    precedenceConstrainedSequencingWithDelaysDec ∈ Cslib.Complexity.NP
    := by
  classical
  have hV : PolyRaw fun z : PrecedenceConstrainedSequencingWithDelaysInstance × List ℕ =>
      decide (Checks z.1 z.2) := by
    simp only [Checks, ← List.dedup_eq_self, List.decide_forall_mem, Bool.decide_and]
    fun_prop
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ PrecedenceConstrainedSequencingWithDelaysFeasible i)
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn cn)) (polyCanonical_prod cn cn)))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn dn)) (polyDecodable_prod dn dn)))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) hV (fun i ss h => ?_)
    (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · unfold precedenceConstrainedSequencingWithDelaysDec
    cases bitDecode (α := PrecedenceConstrainedSequencingWithDelaysInstance) x <;> simp
  · have h := of_decide_eq_true h
    obtain ⟨σ, rfl⟩ : ∃ σ : Task i → ℕ, List.ofFn σ = ss :=
      ⟨fun t => ss.get (t.cast h.1.symm), List.ext_get (by simp [h.1]) (by simp)⟩
    obtain ⟨hw, hσ, hlt, hb⟩ := checks_ofFn.mp h
    exact ⟨hw, σ, ⟨hσ, fun _ _ => id⟩, hlt, hb⟩
  · rintro i ⟨hw, σ, hσ, hlt, hb⟩
    refine ⟨List.ofFn σ, decide_eq_true (checks_ofFn.mpr ⟨hw, hσ.1, hlt, hb⟩), ?_⟩
    have hK : (bitEncode i.2.2.2).length ≤ (bitEncode i).length :=
      (PolyRaw.length_encode_snd_le i.2.2).trans
        ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i))
    refine (PolyRaw.length_encode_list_le _ (bitEncode i).length
      (List.forall_mem_ofFn_iff.mpr fun t =>
        (PolyRaw.length_encode_nat_mono (Nat.le_of_succ_le (hb t))).trans hK)).trans ?_
    simpa using (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays
