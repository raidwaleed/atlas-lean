/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPegDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn

/-!
# Black-peg Mastermind satisfiability belongs to NP

When there is a guess, the certificate gives the hidden code. The verifier checks the lengths
and colors of the code and guesses and counts matching positions for each response.

Without guesses, even the length of the hidden code may be exponential in the input length.
In that case the verifier only needs to test whether a code exists.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPeg

open MetaMathlibExt.BitstringEncoding
open MastermindSatisfiability (blackPegs)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def check (i : MastermindSatisfiabilityBlackPegInstance) (s : List ℕ) : Bool :=
  decide ((i.2.2 = [] ∧ (i.2.1 = 0 ∨ 0 < i.1)) ∨
    (s.length = i.2.1 ∧ (∀ a ∈ s, a < i.1) ∧ ∀ q ∈ i.2.2,
      q.1.length = i.2.1 ∧ (∀ a ∈ q.1, a < i.1) ∧
      s.zipIdx.countP (fun p => decide (q.1.getD p.2 0 = p.1)) = q.2))

variable {n k : ℕ}

private def code (v : Fin n → Fin k) : List ℕ := List.ofFn fun j => (v j).val

private theorem count_code (v : Fin n → Fin k) (g : List ℕ) :
    (code v).zipIdx.countP (fun p => decide (g.getD p.2 0 = p.1)) = blackPegs g v := by
  have hz : (code v).zipIdx = List.ofFn (fun j => ((v j).val, j.val)) := by
    refine List.ext_getElem (by simp [code]) fun j _ _ => ?_
    simp [code, List.getElem_zipIdx]
  simp [hz, List.countP_ofFn, blackPegs]

private theorem sound (i : MastermindSatisfiabilityBlackPegInstance) (s : List ℕ)
    (h : check i s = true) : WellFormed i ∧ MastermindSatisfiabilityBlackPegFeasible i := by
  obtain ⟨k, n, qs⟩ := i
  simp only [check, decide_eq_true_eq] at h
  rcases h with ⟨he, hn⟩ | ⟨hs, hb, hr⟩
  · subst qs
    refine ⟨by simp [WellFormed], ?_, by simp⟩
    exact fun j => ⟨0, hn.resolve_left (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))⟩
  · subst n
    let v : Fin s.length → Fin k := fun j => ⟨s.get j, hb _ (s.get_mem j)⟩
    have hv : code v = s := List.ofFn_get s
    refine ⟨fun q hq => ⟨(hr q hq).1, (hr q hq).2.1⟩, v, fun q hq => ?_⟩
    rw [← count_code, hv]
    exact (hr q hq).2.2

private theorem complete (i : MastermindSatisfiabilityBlackPegInstance) (hf : WellFormed i)
    (hv : MastermindSatisfiabilityBlackPegFeasible i) :
    ∃ s, check i s = true ∧ (bitEncode s).length ≤ (bitEncode i).length ^ 2 := by
  obtain ⟨v, hv⟩ := hv
  by_cases he : i.2.2 = []
  · refine ⟨[], ?_, Nat.zero_le _⟩
    rw [check, decide_eq_true_eq]
    exact Or.inl ⟨he, or_iff_not_imp_left.mpr fun hn =>
      Nat.zero_lt_of_lt (v ⟨0, Nat.pos_of_ne_zero hn⟩).isLt⟩
  refine ⟨code v, ?_, ?_⟩
  · rw [check, decide_eq_true_eq]
    refine Or.inr ⟨by simp [code], List.forall_mem_ofFn_iff.mpr fun j => (v j).isLt, ?_⟩
    exact fun q hq => ⟨(hf q hq).1, (hf q hq).2, (count_code v q.1).trans (hv q hq)⟩
  · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ he
    refine (PolyRaw.length_encode_list_le (code v) (bitEncode i.1).length ?_).trans ?_
    · exact List.forall_mem_ofFn_iff.mpr fun j => PolyRaw.length_encode_nat_mono (v j).isLt.le
    rw [code, List.length_ofFn, sq]
    refine Nat.mul_le_mul ?_ ?_
    · calc
        i.2.1 = q.1.length := (hf q hq).1.symm
        _ ≤ (bitEncode q.1).length := PolyRaw.length_le_encode_list _
        _ ≤ (bitEncode q).length := PolyRaw.length_encode_fst_le _
        _ ≤ (bitEncode i.2.2).length := PolyRaw.length_encode_mem_le hq
        _ ≤ (bitEncode i.2).length := PolyRaw.length_encode_snd_le _
        _ ≤ (bitEncode i).length := PolyRaw.length_encode_snd_le _
    · rw [PolyRaw.length_encode_prod i]
      exact Nat.le_add_right _ _

/-- **MASTERMIND SATISFIABILITY with black-peg results belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem mastermindSatisfiabilityBlackPeg_mem_NP :
    mastermindSatisfiabilityBlackPegDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MastermindSatisfiabilityBlackPegFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cl cn))))
    (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dl dn))))
    cl dl ?_ (V := fun z => check z.1 z.2) ?_ sound (Polynomial.X ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := MastermindSatisfiabilityBlackPegInstance) x <;>
      simp [mastermindSatisfiabilityBlackPegDec, hx]
  · simp only [check, Bool.decide_or, Bool.decide_and, List.decide_forall_mem,
      List.countP_eq_length_filter]
    fun_prop
  · rintro i ⟨hf, hv⟩
    simpa using complete i hf hv

end MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPeg
