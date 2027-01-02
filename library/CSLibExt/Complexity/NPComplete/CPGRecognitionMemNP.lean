/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CPGRecognitionVerifier
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Recognition of contact graphs of grid paths belongs to NP

Only vertices of positive degree need certificates. The side bound for these paths
depends on the number of edges, not on the binary vertex count. Decode both inputs
before applying the trace check, so that the length argument also covers inputs
whose natural number payloads are not canonical.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CPGRecognition

open MetaMathlibExt BitstringEncoding Certificate
open Cslib.Complexity.PolynomialEncoding FrameLoop PolyRaw

private lemma point_size {N : ℕ} {t : Trace} (ht : Valid N t) (x : Point) (hx : x ∈ points t) :
    (bitEncode x).length ≤ 3 * N + 1 := by
  obtain ⟨h₁, h₂⟩ := ht.2.1 x hx
  have h₃ := Nat.size_le.mpr (h₁.trans Nat.lt_two_pow_self)
  have h₄ := Nat.size_le.mpr (h₂.trans Nat.lt_two_pow_self)
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

private lemma trace_size {N : ℕ} {t : Trace} (ht : Valid N t) (hlen : t.2.1.length ≤ N * N) :
    let p := 3 * N + 1
    (bitEncode t).length ≤ 2 * p + 1 + (2 * (N * N * (2 * p + 1)) + 1 + p) := by
  have ha := point_size ht t.1 (by simp [points])
  have hb := point_size ht t.2.2 (by simp [points])
  have hm := (length_encode_list_le t.2.1 (3 * N + 1)
    (fun x hx => point_size ht x (by simp [points, hx]))).trans (Nat.mul_le_mul_right _ hlen)
  rw [length_encode_prod t, length_encode_prod t.2]
  omega

open Polynomial in
private noncomputable def budget : Polynomial ℕ :=
  let k := 2 * X
  let n := 12 * k + 4 + (5 * (12 * k + 4) + 4) * (12 * k)
  let p := 3 * n + 1
  let t := 2 * p + 1 + (2 * (n * n * (2 * p + 1)) + 1 + p)
  2 * n + 1 + k * (2 * t + 1)

/-- **RECOGNITION OF CPG GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cpgRecognition_mem_NP :
    cpgRecognitionDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CPGRecognitionFeasible i)
    ?ci ?di ?cc ?dc (fun x => ?_) polyCheck
    (fun i c h => sound ((check_eq_true i c).mp h)) budget ?_
  case ci | cc =>
    repeat' first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  case di | dc =>
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases hx : bitDecode (α := CPGRecognitionInstance) x <;> simp [cpgRecognitionDec, hx]
  rintro i ⟨hw, hf⟩
  obtain ⟨ts, ha, hl, ht⟩ := complete hw hf
  let N := gridSide (2 * i.2.length)
  refine ⟨(N, ts), (check_eq_true _ _).mpr ha, ?_⟩
  have hi := (length_le_encode_list i.2).trans (length_encode_snd_le i)
  refine le_trans ?_ (TM2Composition.eval_mono budget hi)
  have hb := length_encode_list_le ts _ (fun t hm => trace_size (ht t hm).1 (ht t hm).2)
  rw [hl] at hb
  have hN : N.size ≤ N := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [length_encode_prod, BinaryNatEncoding.length_bitEncode, budget,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hN)) hb

end MetaMathlibExt.Complexity.NPComplete.CPGRecognition
