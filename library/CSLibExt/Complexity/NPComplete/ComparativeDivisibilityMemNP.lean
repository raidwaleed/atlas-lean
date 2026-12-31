/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ComparativeDivisibilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# COMPARATIVE DIVISIBILITY belongs to NP

The verifier checks that all entries of both sequences and the proposed divisor `c` are positive.
It counts multiples of `c` in each sequence, including repetitions, and accepts exactly when these
positivity checks pass and the first count exceeds the second. Every well-formed feasible instance
has such a divisor. It divides a positive entry of the first sequence, so its binary encoding is
no longer than the canonical encoding of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ComparativeDivisibility

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Check (i : ComparativeDivisibilityInstance) (c : ℕ) : Prop :=
  (∀ a ∈ i.1, 0 < a) ∧ (∀ b ∈ i.2, 0 < b) ∧ 0 < c ∧
    i.2.countP (fun b => c ∣ b) < i.1.countP (fun a => c ∣ a)

attribute [local fun_prop] BinaryNatGcd.mod2

private theorem polyCheck : PolyRaw fun z : ComparativeDivisibilityInstance × ℕ =>
    decide (Check z.1 z.2) := by
  simp only [Check, Bool.decide_and, List.decide_forall_mem, List.countP_eq_length_filter,
    Nat.dvd_iff_mod_eq_zero]
  fun_prop

/-- **COMPARATIVE DIVISIBILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem comparativeDivisibility_mem_NP :
    comparativeDivisibilityDec ∈ Cslib.Complexity.NP := by
  classical
  have hcan := polyCanonical_list polyCanonical_nat
  have hdec := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (polyCanonical_prod hcan hcan) (polyDecodable_prod hdec hdec)
    polyCanonical_nat polyDecodable_nat
    (P := fun i => WellFormed i ∧ ComparativeDivisibilityFeasible i)
    (fun x => ?_) polyCheck (fun i c h => ?_) Polynomial.X ?_
  · cases hx : bitDecode (α := ComparativeDivisibilityInstance) x <;>
      simp [comparativeDivisibilityDec, hx]
  · obtain ⟨ha, hb, hc, hlt⟩ := of_decide_eq_true h
    exact ⟨⟨ha, hb⟩, c, hc, hlt⟩
  · rintro i ⟨hw, c, hc, hlt⟩
    refine ⟨c, decide_eq_true ⟨hw.1, hw.2, hc, hlt⟩, ?_⟩
    obtain ⟨a, ha, hd⟩ := List.countP_pos_iff.mp (Nat.zero_lt_of_lt hlt)
    have hca := Nat.size_le_size (Nat.le_of_dvd (hw.1 a ha) (of_decide_eq_true hd))
    have hlen := length_bitEncode_le_of_mem ha
    rw [BinaryNatEncoding.length_bitEncode] at hlen
    rw [Polynomial.eval_X, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega

end MetaMathlibExt.Complexity.NPComplete.ComparativeDivisibility
