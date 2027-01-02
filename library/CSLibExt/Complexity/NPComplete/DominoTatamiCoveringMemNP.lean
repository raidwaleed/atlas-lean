/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominoTatamiCoveringDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# DOMINO TATAMI COVERING belongs to NP

The certificate lists the dominoes, and the input cells in order, each with a depth. The dominoes'
cells must be distinct, occur in the input and number as many as the input cells; this also rules
out repeated input cells. For each input cell that is the lower left corner of a full block, some
domino must lie inside the block. Connectivity is witnessed by descent to a common root; distances
from the root give the depths. A yes-instance whose canonical encoding has `N` bits has an accepted
certificate of at most `10 N ^ 2 + 8 N + 1` bits.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominoTatamiCovering

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Cell := ℕ × ℕ
private abbrev Certificate := List (Cell × Bool) × List (Cell × ℕ)

/-! ### The checks on a decoded certificate -/

private def Ranked (r : List (Cell × ℕ)) : Prop :=
  ∃ s ∈ r, ∀ a ∈ r, a.1 = s.1 ∨ ∃ b ∈ r, latticeGraph.Adj a.1 b.1 ∧ b.2 < a.2

private def Valid (i : List Cell) (c : Certificate) : Prop :=
  (c.1.flatMap dominoCells).Nodup ∧ (c.1.flatMap dominoCells).length = i.length ∧
  (∀ p ∈ c.1.flatMap dominoCells, p ∈ i) ∧
  (∀ p ∈ i, (∀ q ∈ blockCells p, q ∈ i) →
    ∃ d ∈ c.1, ∀ q ∈ dominoCells d, q ∈ blockCells p) ∧
  c.2.map Prod.fst = i ∧ Ranked c.2

private theorem adj_iff (a b : Cell) : latticeGraph.Adj a b ↔
    (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∧ a.2 = b.2 ∨ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2) ∧ a.1 = b.1 := by
  simp only [latticeGraph, SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj,
    Nat.covBy_iff_add_one_eq]

open Classical in
private theorem polyRaw_valid :
    PolyRaw fun z : List Cell × Certificate => decide (Valid z.1 z.2) := by
  have hd : PolyRaw dominoCells := by
    unfold dominoCells
    fun_prop
  simp only [Valid, Ranked, adj_iff, blockCells, ← List.dedup_eq_self, List.decide_forall_mem,
    List.decide_exists_mem, Bool.decide_and, Bool.decide_or, decide_implies, dite_eq_ite,
    Bool.ite_true_right]
  fun_prop

/-! ### Soundness and completeness -/

private theorem Ranked.connected {r : List (Cell × ℕ)} (h : Ranked r)
    (hn : (r.map Prod.fst).Nodup) : (latticeGraph.comap (r.map Prod.fst).get).Connected := by
  obtain ⟨s, hs, step⟩ := h
  obtain ⟨s', hs'⟩ := List.mem_iff_get.mp (List.mem_map_of_mem (f := Prod.fst) hs)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨s', fun v => ?_⟩
  obtain ⟨a, ha, he⟩ := List.mem_map.mp ((r.map Prod.fst).get_mem v)
  induction hd : a.2 using Nat.strong_induction_on generalizing a v with
  | _ n ih =>
    rcases step a ha with h | ⟨b, hb, hadj, hlt⟩
    · rw [hn.get_inj_iff.mp (hs'.trans (h.symm.trans he))]
    · obtain ⟨w, hw⟩ := List.mem_iff_get.mp (List.mem_map_of_mem (f := Prod.fst) hb)
      refine (ih b.2 (hd ▸ hlt) w b hb hw.symm rfl).trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.comap_adj, hw, ← he]
      exact hadj.symm

private theorem Valid.sound {i : List Cell} {c : Certificate} (h : Valid i c) :
    WellFormed i ∧ DominoTatamiCoveringFeasible i := by
  obtain ⟨hn, hl, hs, ht, rfl, hr⟩ := h
  have hp := (hn.subperm hs).perm_of_length_le hl.ge
  have hn' := hp.nodup_iff.mp hn
  exact ⟨⟨hn', hr.connected hn'⟩, c.1, hp, fun p hb => ht p (hb p (by simp [blockCells])) hb⟩

private theorem exists_valid {i : List Cell} (hw : WellFormed i)
    (hf : DominoTatamiCoveringFeasible i) : ∃ c, Valid i c ∧
      (bitEncode c).length ≤ 10 * (bitEncode i).length ^ 2 + 8 * (bitEncode i).length + 1 := by
  obtain ⟨hn, hc⟩ := hw
  obtain ⟨ds, hd, ht⟩ := hf
  obtain ⟨s⟩ := hc.nonempty
  let f := fun w => (i.get w, (latticeGraph.comap i.get).dist s w)
  refine ⟨(ds, List.ofFn f), ⟨hd.nodup_iff.mpr hn, hd.length_eq, hd.subset, fun p _ => ht p,
    by rw [List.map_ofFn]; exact List.ofFn_get i, f s, List.mem_ofFn.mpr ⟨s, rfl⟩, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨w, rfl⟩ := List.mem_ofFn.mp ha
    by_cases hw : w = s
    · exact Or.inl (congrArg i.get hw)
    obtain ⟨z, hz, hd⟩ := SimpleGraph.exists_parent hc hw
    exact Or.inr ⟨f z, List.mem_ofFn.mpr ⟨z, rfl⟩, hz, Nat.lt_of_succ_le hd.le⟩
  · have hi := length_le_length_bitEncode i
    have hds : 2 * ds.length = i.length := by
      have h (d : Cell × Bool) : (dominoCells d).length = 2 := by
        unfold dominoCells
        split <;> rfl
      simpa [List.length_flatMap, h, mul_comm] using hd.length_eq
    have h₁ : (bitEncode ds).length ≤ ds.length * (2 * (2 * (bitEncode i).length + 2) + 1) :=
      length_bitEncode_list_le fun d hd' => by
        have h : d.1 ∈ i := hd.subset (List.mem_flatMap.mpr ⟨d, hd', by
          unfold dominoCells
          split <;> simp⟩)
        have := length_bitEncode_le_of_mem h
        rw [length_bitEncode_prod, length_bitEncode_bool]
        omega
    have h₂ : (bitEncode (List.ofFn f)).length ≤
        (List.ofFn f).length * (2 * (3 * (bitEncode i).length + 1) + 1) :=
      length_bitEncode_list_le fun a ha => by
        obtain ⟨w, rfl⟩ := List.mem_ofFn.mp ha
        have := length_bitEncode_le_of_mem (i.get_mem w)
        have hw : (f w).2 < i.length := by
          obtain ⟨p, hp, he⟩ := hc.exists_path_of_dist s w
          simpa only [he, Fintype.card_fin] using hp.length_lt
        have := size_le_self (f w).2
        rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
        change 2 * (bitEncode (i.get w)).length + 1 + _ ≤ _
        omega
    rw [List.length_ofFn] at h₂
    rw [length_bitEncode_prod]
    nlinarith

/-- **DOMINO TATAMI COVERING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem dominoTatamiCovering_mem_NP :
    dominoTatamiCoveringDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dc := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ DominoTatamiCoveringFeasible i)
    (polyCanonical_list hc) (polyDecodable_list dc)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc polyCanonical_bool))
      (polyCanonical_list (polyCanonical_prod hc polyCanonical_nat)))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dc polyDecodable_bool))
      (polyDecodable_list (polyDecodable_prod dc polyDecodable_nat)))
    (fun x => ?_) polyRaw_valid (fun _ _ h => (of_decide_eq_true h).sound)
    (10 * Polynomial.X ^ 2 + 8 * Polynomial.X + 1) fun i h => ?_
  · cases h : bitDecode (α := DominoTatamiCoveringInstance) x <;>
      simp [dominoTatamiCoveringDec, h]
  · simpa using exists_valid h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.DominoTatamiCovering
