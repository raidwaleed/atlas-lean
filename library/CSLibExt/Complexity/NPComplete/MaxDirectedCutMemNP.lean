/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaxDirectedCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MAX DIRECTED CUT belongs to NP

The verifier checks that the decoded instance is well formed and that the certificate lists
exactly `K` distinct input arcs with no tail equal to any listed head. Taking the tails as one
side of the cut makes every listed arc leave that side. Conversely, for a well-formed instance
with at least `K` arcs leaving some side, selecting the first `K` such arcs gives a sublist
whose canonical encoding is no longer than the canonical encoding of the instance.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxDirectedCut

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### Counting selected arcs -/

private def crossing (S : Finset ℕ) (a : ℕ × ℕ) : Bool := decide (a.1 ∈ S ∧ a.2 ∉ S)

/-- Count a cut by filtering the input list. The endpoint bounds give surjectivity from
pairs of vertices, and distinctness ensures that counting list entries counts arcs. -/
private theorem cutSize_eq {i : MaxDirectedCutInstance} (hw : WellFormed i)
    (V : Finset (Fin i.1)) (S : Finset ℕ) (hs : ∀ v : Fin i.1, v ∈ V ↔ v.val ∈ S) :
    cutSize i V = (i.2.1.filter (crossing S)).length := by
  classical
  rw [cutSize, ← List.toFinset_card_of_nodup (hw.1.1.filter (crossing S))]
  refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨_, he, hu, hv⟩ := Finset.mem_filter.mp hp
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨he, decide_eq_true ⟨(hs _).mp hu, mt (hs _).mpr hv⟩⟩)
  · intro p _ q _ h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  · rintro ⟨a, b⟩ hab
    obtain ⟨he, hc⟩ := List.mem_filter.mp (List.mem_toFinset.mp hab)
    have ha := hw.1.2 (a, b) he
    have hc' : a ∈ S ∧ b ∉ S := of_decide_eq_true hc
    refine ⟨(⟨a, ha.1⟩, ⟨b, ha.2.1⟩), Finset.mem_filter.mpr ?_, rfl⟩
    exact ⟨Finset.mem_univ _, he, (hs _).mpr hc'.1, mt (hs _).mp hc'.2⟩

private def separated (F : List (ℕ × ℕ)) : Prop := ∀ a ∈ F, ∀ b ∈ F, a.1 ≠ b.2

private theorem feasible_of_selection {i : MaxDirectedCutInstance} (hw : WellFormed i)
    {F : List (ℕ × ℕ)} (hnd : F.Nodup) (hsub : F ⊆ i.2.1) (hlen : F.length = i.2.2)
    (hsep : separated F) : MaxDirectedCutFeasible i := by
  let S := (F.map Prod.fst).toFinset
  refine ⟨Finset.univ.filter (fun v : Fin i.1 => v.val ∈ S), ?_⟩
  rw [cutSize_eq hw _ S (by simp), ← hlen]
  apply List.Subperm.length_le (hnd.subperm ?_)
  intro a ha
  refine List.mem_filter.mpr ⟨hsub ha, decide_eq_true ⟨?_, ?_⟩⟩
  · exact List.mem_toFinset.mpr (List.mem_map_of_mem ha)
  · intro h
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact hsep b hb a ha heq

private theorem selection_of_feasible {i : MaxDirectedCutInstance} (hw : WellFormed i)
    (hf : MaxDirectedCutFeasible i) :
    ∃ F : List (ℕ × ℕ), F.Sublist i.2.1 ∧ F.length = i.2.2 ∧ separated F := by
  obtain ⟨V, hV⟩ := hf
  let S := V.image Fin.val
  have hs : ∀ v : Fin i.1, v ∈ V ↔ v.val ∈ S := by simp [S, Fin.val_inj]
  rw [cutSize_eq hw V S hs] at hV
  let L := i.2.1.filter (crossing S)
  refine ⟨L.take i.2.2, (List.take_sublist _ L).trans List.filter_sublist,
    List.length_take_of_le hV, ?_⟩
  have h (a : ℕ × ℕ) (ha : a ∈ L.take i.2.2) : a.1 ∈ S ∧ a.2 ∉ S :=
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take ha)).2
  intro a ha b hb heq
  exact (h b hb).2 (heq ▸ (h a ha).1)

/-! ### Verification on decoded arc lists -/

private def check (i : MaxDirectedCutInstance) (F : List (ℕ × ℕ)) : Bool :=
  @decide (WellFormed i ∧ F.Nodup ∧ F ⊆ i.2.1 ∧ F.length = i.2.2 ∧ separated F)
    (by unfold WellFormed separated; infer_instance)

private theorem polyCheck : PolyRaw (fun z : MaxDirectedCutInstance × List (ℕ × ℕ) =>
    check z.1 z.2) := by
  simp only [check, WellFormed, separated, List.subset_def, ← List.dedup_eq_self, ne_eq,
    Bool.decide_and, List.decide_forall_mem, decide_not]
  fun_prop

/-- **MAX DIRECTED CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem maxDirectedCut_mem_NP :
    maxDirectedCutDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MaxDirectedCutFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat))
    hc hd ?_ polyCheck ?_ Polynomial.X ?_
  · intro x
    cases h : bitDecode (α := MaxDirectedCutInstance) x <;> simp [maxDirectedCutDec, h]
  · intro i F h
    simp only [check, decide_eq_true_eq] at h
    obtain ⟨hw, hnd, hsub, hlen, hsep⟩ := h
    exact ⟨hw, feasible_of_selection hw hnd hsub hlen hsep⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨F, hsub, hlen, hsep⟩ := selection_of_feasible hw hf
    refine ⟨F, ?_, (length_bitEncode_sublist hsub).trans ?_⟩
    · simp only [check, decide_eq_true_eq]
      exact ⟨hw, hw.1.1.sublist hsub, hsub.subset, hlen, hsep⟩
    rw [Polynomial.eval_X, length_bitEncode_prod i, length_bitEncode_prod i.2]
    omega

end MetaMathlibExt.Complexity.NPComplete.MaxDirectedCut
