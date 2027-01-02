/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.TraceTime
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Membership of sorting by prefix reversals in NP

A certificate is a list of reversal lengths, and `verify` checks it against
the decoded instance. By `verify_short`, a well-formed feasible permutation of
length `n` has an accepted certificate of at most `2n` lengths, each in
`1..n`. The encoding of that certificate has at most `2N(2N + 1)` bits, where
`N` is the encoded length of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- Sorting a permutation by at most the encoded number of prefix reversals
belongs to NP. -/
theorem membership : pancakeFlippingDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PancakeFlippingFeasible i)
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (fun x => ?_) verify_time (fun _ _ => verify_sound) (2 * .X * (2 * .X + 1)) ?_
  · unfold pancakeFlippingDec
    cases bitDecode (α := PancakeFlippingInstance) x <;> simp
  · rintro i ⟨hp, hf⟩
    obtain ⟨rs, hs, hv⟩ := verify_short hp hf
    have hn : i.1.length ≤ (bitEncode i).length := by
      have := PolyRaw.length_le_encode_list i.1
      rw [PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    refine ⟨rs, hv, (PolyRaw.length_encode_list_le rs i.1.length fun r h => ?_).trans ?_⟩
    · rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (((verify_iff _ _).mp hv).2.1 r h).2
    · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
        Polynomial.eval_one, Polynomial.eval_X]
      exact Nat.mul_le_mul (by omega) (by omega)

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
