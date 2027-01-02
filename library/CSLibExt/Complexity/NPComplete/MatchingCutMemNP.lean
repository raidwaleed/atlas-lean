/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MatchingCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MATCHING CUT belongs to NP

A certificate `(b, R)` for an instance `(n, E)` is a number `b` and a list `R` of numbers; it
describes the coloring that colors red (`true`) the vertices whose numbers are listed in `R`, and
blue (`false`) every other vertex. The condition `Valid (n, E) (b, R)` asks

* that `(n, E)` is well-formed;
* that some number listed in `R` is below `n`: some vertex is red;
* that `b < n` and that `b` is not listed in `R`: the vertex `b` is blue;
* that any two arcs of `E` (its edges, each read in both directions) with the same start, each
  joining two numbers of different colors, have the same end: for a well-formed instance, this is
  the last condition of `IsDecomposition` for the coloring.

The vertex count is written in binary, so a list with a color for every vertex need not be
polynomially short in the encoding. The certificate lists red vertices instead.

* `sound`: if `Valid (n, E) (b, R)`, then the instance is well-formed and has a decomposition, by
  the coloring that colors red exactly the vertices listed in `R`.
* `complete`: a well-formed instance with a decomposition has a certificate that meets `Valid`, a
  blue vertex together with a list of one red vertex and the red ends of the edges, of at most
  `2 L²` bits, where `L` is the length of the canonical encoding of the instance.
* `polyRaw_valid`: the test of `Valid` on decoded values is a raw polynomial-time map.
* `matchingCut_mem_NP`: MATCHING CUT belongs to NP.

The soundness, completeness and certificate bound were modeled on those of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MatchingCut

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### The check on decoded instances -/

/-- The edges listed in `E`, followed by their reversed copies. -/
private def arcs (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := E ++ E.map fun e => (e.2, e.1)

/-- The condition on a decoded instance `(n, E)` and a decoded certificate `(b, R)`: the instance is
well-formed, some number listed in `R` is below `n`, `b` is below `n` and not listed in `R`, and any
two arcs of `E` with the same start, both of which join a number listed in `R` to a number not
listed in `R`, have the same end. -/
private def Valid (i : MatchingCutInstance) (c : ℕ × List ℕ) : Prop :=
  WellFormed i ∧ (∃ r ∈ c.2, r < i.1) ∧ c.1 < i.1 ∧ c.1 ∉ c.2 ∧
    ∀ e ∈ arcs i.2, ∀ f ∈ arcs i.2, e.1 = f.1 →
      c.2.contains e.2 ≠ c.2.contains e.1 → c.2.contains f.2 ≠ c.2.contains f.1 → e.2 = f.2

/-- Two vertices are adjacent in the graph of an instance `(n, E)` exactly when they are distinct
and their numbers form an arc of `E`. -/
private theorem adj_iff {i : MatchingCutInstance} {v w : Fin i.1} :
    (Graph i).Adj v w ↔ v ≠ w ∧ ((v : ℕ), (w : ℕ)) ∈ arcs i.2 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, arcs]

/-- **Soundness.** If `Valid i (b, R)`, then the instance `i` is well-formed and has a
decomposition. The proof uses the coloring that colors red exactly the vertices listed in `R`. -/
private theorem sound {i : MatchingCutInstance} {c : ℕ × List ℕ} (h : Valid i c) :
    WellFormed i ∧ MatchingCutFeasible i := by
  obtain ⟨hw, ⟨r, hrR, hrn⟩, hb, hbR, hcut⟩ := h
  exact ⟨hw, fun v => c.2.contains v, ⟨⟨r, hrn⟩, by simpa using hrR⟩,
    ⟨⟨c.1, hb⟩, by simpa using hbR⟩, fun v w₁ w₂ h₁ h₂ hc₁ hc₂ =>
      Fin.ext (hcut _ (adj_iff.1 h₁).2 _ (adj_iff.1 h₂).2 rfl hc₁ hc₂)⟩

/-- **Completeness.** A well-formed instance with a decomposition has a certificate that meets
`Valid` and has at most `2 L²` bits, where `L` is the length of the encoding of the instance. -/
private theorem complete {i : MatchingCutInstance} (hw : WellFormed i)
    (hf : MatchingCutFeasible i) :
    ∃ c, Valid i c ∧ (bitEncode c).length ≤ 2 * (bitEncode i).length ^ 2 := by
  classical
  obtain ⟨col, ⟨r, hr⟩, ⟨b, hb⟩, hcol⟩ := hf
  let red (v : ℕ) : Bool := decide (∃ h : v < i.1, col ⟨v, h⟩ = true)
  have hred (v : Fin i.1) : red v = col v := by simp [red]
  let R := (r.val :: (arcs i.2).map Prod.fst).filter red
  -- On the ends of the arcs, being listed in `R` is the color.
  have hR {u v : ℕ} (h : (u, v) ∈ arcs i.2) : R.contains u = red u ∧ R.contains v = red v := by
    have hs {u v : ℕ} (h : (u, v) ∈ arcs i.2) : R.contains u = red u := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter]
      exact and_iff_right (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.fst) h))
    exact ⟨hs h, hs (v := u) (by simpa [arcs, or_comm] using h)⟩
  have hlt {u v : ℕ} (h : (u, v) ∈ arcs i.2) : u < i.1 ∧ v < i.1 := by
    rcases (by simpa [arcs] using h : (u, v) ∈ i.2 ∨ (v, u) ∈ i.2) with h | h
    · exact ⟨(hw.2 _ h).1, (hw.2 _ h).2.1⟩
    · exact ⟨(hw.2 _ h).2.1, (hw.2 _ h).1⟩
  refine ⟨(b, R), ⟨hw, ⟨r, ?_, r.isLt⟩, b.isLt, ?_, ?_⟩, ?_⟩
  · exact List.mem_filter.2 ⟨List.mem_cons_self, (hred r).trans hr⟩
  · exact fun h => absurd ((hred b).symm.trans (List.mem_filter.1 h).2) (by simp [hb])
  · rintro ⟨u, v⟩ he ⟨u', w⟩ hf (rfl : u = u') hv hw'
    obtain ⟨hu, hvn⟩ := hlt he
    have hwn := (hlt hf).2
    dsimp only at hv hw'
    rw [(hR he).1, (hR he).2, hred ⟨u, hu⟩, hred ⟨v, hvn⟩] at hv
    rw [(hR hf).1, (hR hf).2, hred ⟨u, hu⟩, hred ⟨w, hwn⟩] at hw'
    exact congrArg Fin.val (hcol ⟨u, hu⟩ ⟨v, hvn⟩ ⟨w, hwn⟩
      (adj_iff.2 ⟨fun h => hv (by rw [h]), he⟩) (adj_iff.2 ⟨fun h => hw' (by rw [h]), hf⟩) hv hw')
  · have hl : R.length ≤ 2 * i.2.length + 1 := by
      refine (List.length_filter_le _ _).trans_eq ?_
      simp [arcs, two_mul]
    have hs : ∀ v ∈ R, (bitEncode v).length ≤ i.1.size := fun v hv => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le_size (of_decide_eq_true (List.mem_filter.1 hv).2).1.le
    have hE := length_le_length_bitEncode i.2
    have hb' := Nat.size_le_size b.isLt.le
    have := (length_bitEncode_list_le hs).trans (Nat.mul_le_mul_right _ hl)
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    nlinarith

/-! ### MATCHING CUT belongs to NP -/

open Classical in
/-- The test of `Valid` on decoded instances and certificates is a raw polynomial-time map. -/
private theorem polyRaw_valid : PolyRaw fun z : MatchingCutInstance × (ℕ × List ℕ) =>
    decide (Valid z.1 z.2) := by
  simp only [Valid, WellFormed, arcs, ne_eq, ← List.dedup_eq_self, List.contains_eq_mem,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, decide_not]
  -- Expand the implications only after converting the bounded quantifiers.
  simp only [Decidable.imp_iff_not_or, Bool.decide_or, decide_not]
  fun_prop

/-- **MATCHING CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem matchingCut_mem_NP :
    matchingCutDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MatchingCutFeasible i)
    (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn)))
    (polyCanonical_prod cn (polyCanonical_list cn))
    (polyDecodable_prod dn (polyDecodable_list dn)) (fun x => ?_) polyRaw_valid
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.C 2 * Polynomial.X ^ 2)
    (fun i hi => ?_)
  · unfold matchingCutDec
    cases bitDecode (α := MatchingCutInstance) x <;> simp
  · obtain ⟨c, hc, hlen⟩ := complete hi.1 hi.2
    exact ⟨c, decide_eq_true hc, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.MatchingCut
