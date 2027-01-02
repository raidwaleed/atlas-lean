/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SolitaireUnoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# SOLITAIRE UNO belongs to NP

The certificate is the playing order itself, a list of cards. For an instance `(c, b, C)`, the
verifier checks that every card of `C` has its color in `1, …, c` and its number in `1, …, b`, that
the order is a rearrangement of `C`, and that each card of the order after the first shares its
color or its number with the one before it.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SolitaireUno

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The order `s` is a rearrangement of the cards `C` when both lists have the same length and no
-- card occurs more often in `s` than in `C`.
private def check (i : SolitaireUnoInstance) (s : List (ℕ × ℕ)) : Bool :=
  i.2.2.all (fun t => decide (1 ≤ t.1 ∧ t.1 ≤ i.1 ∧ 1 ≤ t.2 ∧ t.2 ≤ i.2.1)) &&
    decide (s.length = i.2.2.length) &&
    s.all (fun t => decide (s.count t ≤ i.2.2.count t)) &&
    (s.zip (s.drop 1)).all fun q => decide (q.2.1 = q.1.1) || decide (q.2.2 = q.1.2)

private theorem check_iff {i : SolitaireUnoInstance} {s : List (ℕ × ℕ)} :
    check i s = true ↔ WellFormed i ∧ s.Perm i.2.2 ∧
      s.IsChain fun t t' => t'.1 = t.1 ∨ t'.2 = t.2 := by
  have hchain : s.IsChain (fun t t' => t'.1 = t.1 ∨ t'.2 = t.2) ↔
      ∀ q ∈ s.zip s.tail, q.2.1 = q.1.1 ∨ q.2.2 = q.1.2 := by
    induction s using List.twoStepInduction <;> simp_all
  have hperm : s.Perm i.2.2 ↔ s.length = i.2.2.length ∧ ∀ t ∈ s, s.count t ≤ i.2.2.count t :=
    ⟨fun h => ⟨h.length_eq, fun t _ => (h.count_eq t).le⟩,
      fun h => (List.subperm_ext_iff.mpr h.2).perm_of_length_le h.1.ge⟩
  simp [check, wellFormed_iff, hperm, hchain, and_assoc]

attribute [local fun_prop] PolyRaw.le PolyRaw.zip

private theorem polyCheck :
    PolyRaw fun z : SolitaireUnoInstance × List (ℕ × ℕ) => check z.1 z.2 := by
  simp only [check, List.count_eq_length_filter, beq_eq_decide]
  fun_prop

/-- **SOLITAIRE UNO belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem solitaireUno_mem_NP :
    solitaireUnoDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SolitaireUnoFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat hd)) hc hd
    solitaireUnoDec_eq_true_iff polyCheck ?_ Polynomial.X ?_
  · intro i s h
    obtain ⟨hw, hs⟩ := check_iff.mp h
    exact ⟨hw, (solitaireUnoFeasible_iff i).mpr ⟨s, hs⟩⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨s, hs, hch⟩ := (solitaireUnoFeasible_iff i).mp hf
    refine ⟨s, check_iff.mpr ⟨hw, hs, hch⟩, ?_⟩
    rw [Polynomial.eval_X]
    -- A rearrangement of the cards has an encoding of the same length.
    exact (((hs.map bitEncode).map delimit).flatten.length_eq.trans_le
      (PolyRaw.length_encode_snd_le i.2)).trans (PolyRaw.length_encode_snd_le i)

end MetaMathlibExt.Complexity.NPComplete.SolitaireUno
