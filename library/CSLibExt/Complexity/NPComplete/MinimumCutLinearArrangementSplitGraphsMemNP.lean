/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphsDefs
public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementMemNP
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Tactic.Linarith

/-!
# MINIMUM CUT LINEAR ARRANGEMENT on split graphs belongs to NP

A yes-instance is a yes-instance of MINIMUM CUT LINEAR ARRANGEMENT whose graph is a split graph.
The first condition belongs to NP by `minimumCutLinearArrangement_mem_NP`, and `and_mem_NP`
combines it with the second.

A certificate for a split graph lists vertices that are pairwise adjacent and meet every edge, so
that the vertices outside the list are independent. The binary vertex count need not be polynomial
in the input length, so the certificate lists only the clique vertices that are ends of an edge.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementSplitGraphs

open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
  (MinimumCutLinearArrangementInstance MinimumCutLinearArrangementFeasible)

@[expose] public section

/-- Well-formedness of an instance: the parent's (the edge list describes a simple graph on
`0, ..., n - 1`, and `0 < K`), and the graph is a split graph. -/
def WellFormed (i : MinimumCutLinearArrangementInstance) : Prop :=
  MinimumCutLinearArrangement.WellFormed i ∧
    DominatingSetSplitGraphs.IsSplitGraph (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1)

open Classical in
/-- MINIMUM CUT LINEAR ARRANGEMENT for split graphs as a decision problem over bitstrings. -/
noncomputable def minimumCutLinearArrangementSplitGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MinimumCutLinearArrangementInstance) x with
  | some i => decide (WellFormed i ∧ MinimumCutLinearArrangementFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open DecodedInputTests DominatingSetSplitGraphs

private abbrev Inst := MinimumCutLinearArrangementInstance

/-- The vertices in `C` are pairwise adjacent, and every edge has an end in `C`. Entries of the edge
list that are not edges of the graph are ignored. -/
private def CliqueCover (i : Inst) (C : List ℕ) : Prop :=
  (∀ u ∈ C, ∀ v ∈ C, u = v ∨ joins i.2.1 u v) ∧
    ∀ e ∈ i.2.1, e.1 < i.1 → e.2 < i.1 → e.1 = e.2 ∨ e.1 ∈ C ∨ e.2 ∈ C

private theorem sound {i : Inst} {C : List ℕ} (h : CliqueCover i C) :
    IsSplitGraph (edgeGraph i.1 i.2.1) := by
  refine ⟨Finset.univ.filter fun v => v.val ∈ C, ?_, ?_⟩
  · intro u hu v hv hne
    exact (joins_iff u v).mp ((h.1 _ (Finset.mem_filter.mp hu).2 _
      (Finset.mem_filter.mp hv).2).resolve_left fun he => hne (Fin.ext he))
  · intro u hu v hv _ ha
    simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] at hu hv
    obtain ⟨hne, he | he⟩ := (joins_iff u v).mpr ha
    · exact ((h.2 _ he u.isLt v.isLt).resolve_left hne).elim hu hv
    · exact ((h.2 _ he v.isLt u.isLt).resolve_left (Ne.symm hne)).elim hv hu

private theorem complete {i : Inst} (h : IsSplitGraph (edgeGraph i.1 i.2.1)) :
    ∃ C, CliqueCover i C ∧ C.length ≤ 2 * i.2.1.length ∧ ∀ v ∈ C, v < i.1 := by
  classical
  obtain ⟨S, hS, hI⟩ := h
  let A := (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd).filter fun v =>
    decide (∃ h : v < i.1, (⟨v, h⟩ : Fin i.1) ∈ S)
  have mem {v : ℕ} : v ∈ A ↔ v ∈ i.2.1.map Prod.fst ++ i.2.1.map Prod.snd ∧
      ∃ h : v < i.1, (⟨v, h⟩ : Fin i.1) ∈ S := by
    simp only [A, List.mem_filter, decide_eq_true_eq]
  refine ⟨A, ⟨?_, ?_⟩, ?_, fun v hv => (mem.mp hv).2.1⟩
  · intro u hu v hv
    obtain ⟨-, hu, hu'⟩ := mem.mp hu
    obtain ⟨-, hv, hv'⟩ := mem.mp hv
    refine or_iff_not_imp_left.mpr fun hne => (joins_iff ⟨u, hu⟩ ⟨v, hv⟩).mpr ?_
    exact hS hu' hv' fun he => hne (congrArg Fin.val he)
  · intro e he hu hv
    refine or_iff_not_imp_left.mpr fun hne => ?_
    by_contra hn
    rw [not_or] at hn
    refine hI (x := ⟨e.1, hu⟩) ?_ (y := ⟨e.2, hv⟩) ?_ (fun h => hne (congrArg Fin.val h))
      ((joins_iff ⟨e.1, hu⟩ ⟨e.2, hv⟩).mp ⟨hne, .inl he⟩)
    · exact Finset.mem_compl.mpr fun h => hn.1
        (mem.mpr ⟨List.mem_append_left _ (List.mem_map_of_mem he), hu, h⟩)
    · exact Finset.mem_compl.mpr fun h => hn.2
        (mem.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem he), hv, h⟩)
  · exact (List.length_filter_le _ _).trans (by simp [two_mul])

private theorem checksCover : Checks fun z : Inst × List ℕ => CliqueCover z.1 z.2 := by
  unfold CliqueCover
  apply Checks.and
  · refine Checks.all Reads.self.snd (Checks.all Reads.self.fst.snd (Checks.or ?_ ?_))
    · exact Checks.eq Reads.self.fst.snd Reads.self.snd
    · exact Checks.joins Reads.self.fst.fst.fst.snd.fst Reads.self.fst.snd Reads.self.snd
  · refine Checks.all Reads.self.fst.snd.fst (Checks.imp ?_ (Checks.imp ?_ (Checks.or ?_
      (Checks.or ?_ ?_))))
    · exact Checks.lt Reads.self.snd.fst Reads.self.fst.fst.fst
    · exact Checks.lt Reads.self.snd.snd Reads.self.fst.fst.fst
    · exact Checks.eq Reads.self.snd.fst Reads.self.snd.snd
    · exact Checks.mem Reads.self.snd.fst Reads.self.fst.snd
    · exact Checks.mem Reads.self.snd.snd Reads.self.fst.snd

private theorem short {x : List Bool} {i : Inst} (hx : bitDecode x = some i) {C : List ℕ}
    (hl : C.length ≤ 2 * i.2.1.length) (hC : ∀ v ∈ C, v < i.1) :
    (bitEncode C).length ≤ 6 * (x.length + 1) ^ 2 := by
  have hn : i.1.size ≤ x.length + 1 := by
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Option.some.inj (decode_pair_fields hx).1, BinaryNatEncoding.length_encodeNat] at h
    have := length_frames x
    omega
  have hE := decoded_middle_list_length_le hx
  refine (list_nat_encode_length_le C (x.length + 1) fun v hv =>
    (Nat.size_le_size (hC v hv).le).trans hn).trans ?_
  refine (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left 2 hE))).trans ?_
  nlinarith

/-- **MINIMUM CUT LINEAR ARRANGEMENT (CUTWIDTH) for split graphs belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumCutLinearArrangementSplitGraphs_mem_NP :
    minimumCutLinearArrangementSplitGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  let split : DecisionProblem := fun x => match bitDecode (α := Inst) x with
    | some i => decide (IsSplitGraph (edgeGraph i.1 i.2.1))
    | none => false
  have hsplit : split ∈ Cslib.Complexity.NP := by
    have nat := polyDecodable_nat
    refine mem_NP_of_checks (good := fun i : Inst => IsSplitGraph (edgeGraph i.1 i.2.1))
      (polyDecodable_prod nat (polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat nat))
        nat)) (polyDecodable_list nat) (Polynomial.C 6 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
      checksCover (fun _ _ => sound) fun x i hx hi => ?_
    · cases hx : bitDecode (α := Inst) x <;> simp [split, hx]
    · obtain ⟨C, hC, hl, hv⟩ := complete hi
      exact ⟨C, hC, by simpa using short hx hl hv⟩
  convert Cslib.Complexity.and_mem_NP
    MinimumCutLinearArrangement.minimumCutLinearArrangement_mem_NP hsplit using 1
  funext x
  simp only [minimumCutLinearArrangementSplitGraphsDec,
    MinimumCutLinearArrangement.minimumCutLinearArrangementDec, split]
  cases bitDecode (α := Inst) x with
  | none => rfl
  | some i =>
    simp only [← Bool.decide_and]
    exact decide_eq_decide.mpr and_right_comm

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementSplitGraphs
