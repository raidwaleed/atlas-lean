/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PathwidthBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.PathwidthBagCertificates
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.Linarith

/-!
# PATHWIDTH on bipartite graphs is in NP

The binary vertex count may be exponential in the input length. We certify the simple edge
list and a two-colouring with `GraphColoring.Verification`, and give a list of time-stamped
bags covering the edges, checked by `PathwidthBagCertificates.bagsOK`. The verifier also checks
that the width bound is positive. It never enumerates vertices or loops up to the value of a
stamp or the width bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthBipartite

open MetaMathlibExt BitstringEncoding ComplexityTheory
open PathwidthChordalGraphs (PathwidthChordalGraphsInstance PathwidthChordalGraphsFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open PathwidthBagCertificates

private abbrev Row := ℕ × List ℕ
private abbrev Certificate := List (ℕ × ℕ) × List Row

/-- Check a two-colouring of the edge list, positivity of the bound and the sparse bags. -/
private def check (i : PathwidthChordalGraphsInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 2 i.2.1 c.1 && decide (0 < i.2.2) && bagsOK i.2.1 i.2.2 c.2

private theorem check_sound {i : PathwidthChordalGraphsInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ PathwidthChordalGraphsFeasible i := by
  obtain ⟨n, es, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hw, hc⟩ := GraphColoring.Verification.sound h.1.1
  exact ⟨⟨hw, hc, h.1.2⟩, feasible_of_bagsOK h.2⟩

private theorem check_complete {i : PathwidthChordalGraphsInstance}
    (hw : WellFormed i) (hf : PathwidthChordalGraphsFeasible i) :
    ∃ c : Certificate, check i c = true ∧
      (bitEncode c).length ≤ 64 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨R, hR, hlen, hrow⟩ := exists_bagsOK_of_feasible (n := n) (K := K) (es := es)
    (fun e he => ⟨(hw.1.2 e he).1, (hw.1.2 e he).2.1, (hw.1.2 e he).2.2.1⟩) hf
  obtain ⟨cs, hcs, hc, hb⟩ := GraphColoring.Verification.complete
    (n := n) (K := 2) (es := es) hw.1 hw.2.1
  refine ⟨(cs, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hcs, hw.2.2⟩, hR⟩
  let m := (bitEncode (n, es, K)).length
  have he : es.length ≤ m := (PolyRaw.length_le_encode_list es).trans
    ((PolyRaw.length_encode_fst_le (es, K)).trans (PolyRaw.length_encode_snd_le (n, es, K)))
  have hn : (bitEncode n).length ≤ m := PolyRaw.length_encode_fst_le (n, es, K)
  have hbits := PolyRaw.length_encode_list_le R (2 * m + 1 + 2 * m * (2 * m + 1)) fun b h => by
    obtain ⟨ht, hl, hv⟩ := hrow b h
    have hs : b.1.size ≤ m := Nat.size_le.mpr ((ht.trans_le he).trans Nat.lt_two_pow_self)
    have hu := PolyRaw.length_encode_list_le b.2 m fun v hv' =>
      (PolyRaw.length_encode_nat_mono (hv v hv').le).trans hn
    rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    exact Nat.add_le_add (by omega) (hu.trans (Nat.mul_le_mul_right _ (by omega)))
  have hcolors := GraphColoring.Verification.witness_length_le cs _ hb
  rw [hc] at hcolors
  have h₁ := hbits.trans (Nat.mul_le_mul_right _ (hlen.trans he))
  have h₂ := hcolors.trans (Nat.mul_le_mul he (show 6 * (2 * es.length) + 3 ≤
      6 * (2 * m) + 3 by omega))
  rw [PolyRaw.length_encode_prod]
  linarith only [h₁, h₂, Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3)]

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck :
    PolyRaw fun z : PathwidthChordalGraphsInstance × Certificate => check z.1 z.2 := by
  unfold check bagsOK
  refine PolyRaw.and_comp (PolyRaw.and_comp ?_ (by fun_prop)) (by fun_prop)
  -- Run the colouring check on the canonical encodings of the graph and colour pairs.
  obtain ⟨_, hg, hge⟩ : PolyRaw fun z : PathwidthChordalGraphsInstance × Certificate =>
      (z.1.1, z.1.2.1, (2 : ℕ)) := by fun_prop
  obtain ⟨_, hc, hce⟩ : PolyRaw fun z : PathwidthChordalGraphsInstance × Certificate =>
      z.2.1 := by fun_prop
  have hgc := (StreamScan.polyPair hg hc).comp GraphColoring.Verification.isPolyTime_gcCheck
  refine ⟨_, hgc.comp isPolyTime_singleton, fun z => ?_⟩
  simp only [Function.comp_apply, hge, hce, GraphColoring.Verification.gcCheck,
    bitDecode_bitEncode, PolyRaw.encode_bool]

/-- **PATHWIDTH OF BIPARTITE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem pathwidthBipartite_mem_NP :
    pathwidthBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod c c)
  have dp := polyDecodable_list (polyDecodable_prod d d)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PathwidthChordalGraphsFeasible i)
    (polyCanonical_prod c (polyCanonical_prod cp c))
    (polyDecodable_prod d (polyDecodable_prod dp d))
    (polyCanonical_prod cp (polyCanonical_list (polyCanonical_prod c (polyCanonical_list c))))
    (polyDecodable_prod dp (polyDecodable_list (polyDecodable_prod d (polyDecodable_list d))))
    ?_ polyCheck (fun _ _ => check_sound) (Polynomial.C 64 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := PathwidthChordalGraphsInstance) x <;>
      simp [pathwidthBipartiteDec, hx]
  · rintro i ⟨hw, hf⟩
    simpa using check_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.PathwidthBipartite
