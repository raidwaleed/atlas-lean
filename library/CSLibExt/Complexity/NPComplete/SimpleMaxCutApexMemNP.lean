/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutApexDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaxCutSplitGraphsMemNP
import CSLibExt.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThreeHardness
import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.VerifierTime
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.Preimage
import MathlibExt.Combinatorics.Graph.FiveColorDrawing

/-!
# SIMPLE MAX CUT on apex graphs belongs to NP

The problem is the conjunction of two problems in NP:

* MAXIMUM CUT with a positive bound, which is MAXIMUM k-CUT with two parts.
* The recognition of apex graphs. A certificate consists of a vertex `v` and a certificate for the
  planarity of the graph without `v`. For the planarity test the vertex keeps its place, and only
  its edges are deleted, so that the other vertices keep their numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutApex

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolyTimeKit (length_bitEncode_sublist)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open KeyTheorems.PHCollapse (polyEncode)
open MaxCut (MaxCutInstance)
open MaxCutSplitGraphs (twoParts polyTwoParts twoParts_iff)
open MaxKCut (maxKCutDec maxKCut_mem_NP)
open PlanarKernelDegreeBounded (planarDec planar_mem_np)

/-! ### Apex graphs -/

/-- The graph `g`, given by its number of vertices and a list of edges, without the edges at the
vertex `v`. -/
private def without (g : ℕ × List (ℕ × ℕ)) (v : ℕ) : ℕ × List (ℕ × ℕ) :=
  (g.1, g.2.filter fun e => !decide (e.1 = v) && !decide (e.2 = v))

/-- Deleting the edges at a vertex leaves a planar graph if and only if deleting the vertex does. -/
private theorem isPlanar_without_iff {g : ℕ × List (ℕ × ℕ)} (v : Fin g.1) :
    (edgeGraph g.1 (without g v).2).IsPlanar ↔
      ((edgeGraph g.1 g.2).induce {w | w ≠ v}).IsPlanar := by
  have adj {a b : Fin g.1} : (edgeGraph g.1 (without g v).2).Adj a b ↔
      (edgeGraph g.1 g.2).Adj a b ∧ a ≠ v ∧ b ≠ v := by
    simp only [edgeGraph, SimpleGraph.fromRel_adj, without, List.mem_filter, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, Fin.val_inj]
    tauto
  refine ⟨fun h => FiveColor.planar_of_injective_hom h
    ⟨Subtype.val, fun {a b} hab => adj.mpr ⟨hab, a.2, b.2⟩⟩ Subtype.val_injective, fun h => ?_⟩
  by_cases hv : ∃ w, w ≠ v
  · obtain ⟨w, hw⟩ := hv
    refine MinMaxMulticenterUnitPlanarDegreeThree.isPlanar_of_hom
      ⟨fun a => if ha : a ≠ v then ⟨a, ha⟩ else ⟨w, hw⟩, fun {a b} hab => ?_⟩ ?_ h
    · obtain ⟨hab, ha, hb⟩ := adj.mp hab
      simpa [ha, hb] using hab
    · rintro a ⟨a', ha⟩ b ⟨b', hb⟩ hab
      simpa [(adj.mp ha).2.1, (adj.mp hb).2.1] using hab
  · push Not at hv
    exact .inr ⟨fun _ => 0, fun a b _ => (hv a).trans (hv b).symm,
      fun a b hab => (hab.ne ((hv a).trans (hv b).symm)).elim,
      fun a b _ _ hab => (hab.ne ((hv a).trans (hv b).symm)).elim⟩

/-- The planarity test accepts the graph `g` without the edges at some vertex. -/
private def Apex (g : ℕ × List (ℕ × ℕ)) : Prop :=
  ∃ v < g.1, planarDec (bitEncode (without g v)) = true

private theorem apex_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hes : es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) :
    Apex (n, es) ↔ IsApex (edgeGraph n es) := by
  have h (v : Fin n) : planarDec (bitEncode (without (n, es) v)) = true ↔
      ((edgeGraph n es).induce {w | w ≠ v}).IsPlanar := by
    rw [← isPlanar_without_iff (g := (n, es)) v]
    simp only [planarDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine and_iff_right ⟨hes.1.filter _, fun e he => ?_⟩
    obtain ⟨hu, hv, hne, -⟩ := hes.2 e (List.mem_filter.mp he).1
    exact ⟨hu, hv, hne⟩
  simp only [Apex, IsApex, ← h, Fin.exists_iff, exists_prop]

open Classical in
/-- The recognition of apex graphs, given by the number of vertices and a list of edges. -/
private noncomputable def apexDec : DecisionProblem := fun x =>
  (bitDecode x).any fun g => decide (Apex g)

/-- The recognition of apex graphs belongs to NP. The verifier for planarity is only reliable for
certificates up to a polynomial length, so the test also checks the length. -/
private theorem apexDec_mem_NP : apexDec ∈ NP := by
  obtain ⟨p, V, hV, hp⟩ := planar_mem_np
  have he := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hG : PolyRaw fun z : (ℕ × List (ℕ × ℕ)) × ℕ × List Bool => without z.1 z.2.1 := by
    unfold without
    fun_prop
  have hw : PolyRaw fun z : (ℕ × List (ℕ × ℕ)) × ℕ × List Bool => z.2.2 := .comp .snd .snd
  have hv : PolyRaw fun z : (ℕ × List (ℕ × ℕ)) × ℕ × List Bool => decide (z.2.1 < z.1.1) := by
    fun_prop
  have hR := (hv.and_comp (.le hw.length_comp (hG.comp (.replicateLength p)).length_comp)).and_comp
    (((hG.comp ⟨bitEncode, polyEncode, fun _ => rfl⟩).pair hw).comp (.of_bitsPair hV))
  refine mem_NP_of_polyRaw (polyCanonical_prod polyCanonical_nat he)
    (polyDecodable_prod polyDecodable_nat hd)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list polyCanonical_bool))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_bool)) (P := Apex)
    (fun x => by simp [apexDec, Option.any_eq_true]) hR (fun g c h => ?_) (2 * .X + 1 + 3 * p)
    fun g h => ?_
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_replicate] at h
    exact ⟨c.1, h.1.1, (hp _).mpr ⟨c.2, h.1.2, h.2⟩⟩
  · obtain ⟨v, hv, h⟩ := h
    obtain ⟨w, hw, h⟩ := (hp _).mp h
    refine ⟨(v, w), by simp [hv, hw, h], ?_⟩
    have h₁ := (PolyRaw.length_encode_nat_mono hv.le).trans (PolyRaw.length_encode_fst_le g)
    have h₂ : (bitEncode (without g v)).length ≤ (bitEncode g).length := by
      rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod g]
      exact Nat.add_le_add_left (length_bitEncode_sublist List.filter_sublist) _
    have h₃ := hw.trans (TM2Composition.eval_mono p h₂)
    rw [PolyRaw.length_encode_prod, length_bitEncode_bits]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    omega

/-! ### Membership in NP -/

/-- The graph of an instance with a positive bound, as a bit string. Every other bit string goes to
the empty one, which encodes no graph. -/
private def graphBits (x : List Bool) : List Bool :=
  (bitDecode x).elim [] fun i : MaxCutInstance =>
    if 0 < i.2.2 then bitEncode (i.1, i.2.1) else []

private theorem polyGraphBits : IsPolyTime graphBits := by
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat)
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)
  have hg : PolyRaw fun i : MaxCutInstance => (i.1, i.2.1) := by fun_prop
  exact PolyRaw.decodeElim hc hd (.ite_comp (by fun_prop)
    (hg.comp ⟨bitEncode, polyEncode, fun _ => rfl⟩) (.const [])) []

/-- **SIMPLE MAX CUT on apex graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem simpleMaxCutApex_mem_NP :
    simpleMaxCutApexDec ∈ Cslib.Complexity.NP := by
  have h : simpleMaxCutApexDec =
      fun x => (maxKCutDec ∘ twoParts) x && (apexDec ∘ graphBits) x := by
    funext x
    have h₀ : apexDec [] = false := rfl
    cases hx : bitDecode (α := MaxCutInstance) x with
    | none => simp [simpleMaxCutApexDec, graphBits, hx, h₀]
    | some i =>
      obtain ⟨n, es, K⟩ := i
      rw [Bool.eq_iff_iff, Bool.and_eq_true, Function.comp_apply, twoParts_iff hx]
      by_cases hK : 0 < K
      · simp only [simpleMaxCutApexDec, hx, decide_eq_true_eq, Function.comp_apply, graphBits,
          Option.elim_some, hK, ↓reduceIte, apexDec, bitDecode_bitEncode, Option.any_some]
        exact ⟨fun ⟨⟨hw, ha, _⟩, hf⟩ => ⟨⟨hw, hf⟩, (apex_iff hw).mpr ha⟩,
          fun ⟨⟨hw, hf⟩, ha⟩ => ⟨⟨hw, (apex_iff hw).mp ha, hK⟩, hf⟩⟩
      · simp [simpleMaxCutApexDec, WellFormed, graphBits, hx, hK, h₀]
  rw [h]
  exact Cslib.Complexity.and_mem_NP (comp_mem_NP maxKCut_mem_NP polyTwoParts)
    (comp_mem_NP apexDec_mem_NP polyGraphBits)

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutApex
