/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedPostCorrespondenceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# Bounded Post correspondence belongs to NP

We prove NP membership using the selected sequence of dominoes as the certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedPostCorrespondence

open MetaMathlibExt BitstringEncoding
open Cslib.Decidability.Post (Domino IsSolution top bottom)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_le_of_mem
  length_bitEncode_prod)

private abbrev Tiles := List (Domino ℕ)

private def check (i : BoundedPostCorrespondenceInstance) (s : Tiles) : Prop :=
  WellFormed i ∧ IsSolution i.2.1 s ∧ s.length ≤ i.2.2

local instance instDecidableCheck (i : BoundedPostCorrespondenceInstance) (s : Tiles) :
    Decidable (check i s) := by
  unfold check WellFormed IsSolution
  infer_instance

attribute [local fun_prop] PolyRaw.le

private theorem checkPoly : PolyRaw (fun z : BoundedPostCorrespondenceInstance × Tiles =>
    decide (check z.1 z.2)) := by
  unfold instDecidableCheck check WellFormed IsSolution top bottom
  simp only [Bool.decide_and, List.decide_forall_mem, ne_eq, decide_not]
  fun_prop

/-- **BOUNDED POST CORRESPONDENCE PROBLEM belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem boundedPostCorrespondence_mem_NP :
    boundedPostCorrespondenceDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  have ct : PolyCanonical Tiles := polyCanonical_list (polyCanonical_prod hc hc)
  have dt : PolyDecodable Tiles := polyDecodable_list (polyDecodable_prod hd hd)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ BoundedPostCorrespondenceFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod ct polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dt polyDecodable_nat))
    ct dt (fun x => ?_) checkPoly (fun i s h => ?_) (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · cases hx : bitDecode (α := BoundedPostCorrespondenceInstance) x <;>
      simp [boundedPostCorrespondenceDec, hx]
  · have hs := of_decide_eq_true h
    exact ⟨hs.1, s, hs.2⟩
  · rintro i ⟨hwf, s, hs, hk⟩
    refine ⟨s, decide_eq_true ⟨hwf, hs, hk⟩, ?_⟩
    have hsize : (bitEncode i.2.1).length ≤ (bitEncode i).length := by
      rw [length_bitEncode_prod i, length_bitEncode_prod i.2]
      omega
    have hlen := hk.trans (hwf.2.2.trans ((PolyRaw.length_le_encode_list i.2.1).trans hsize))
    have htile (d : Domino ℕ) (hd : d ∈ s) : (bitEncode d).length ≤ (bitEncode i).length := by
      have := length_bitEncode_le_of_mem (hs.2.1 d hd)
      omega
    simpa using (length_bitEncode_list_le htile).trans (Nat.mul_le_mul_right _ hlen)

end MetaMathlibExt.Complexity.NPComplete.BoundedPostCorrespondence
