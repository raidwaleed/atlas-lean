/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetClawFreeDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Fin

/-!
# DOMINATING SET for claw-free graphs belongs to NP

As in `DominatingSetBipartiteMemNP`, certify the complement of a dominating set. Every listed
vertex needs an edge to an unlisted vertex, so the list is short even when the binary vertex
count hides many isolated vertices. We check distinctness and compute the length directly from
the list; the certificate needs no other fields.

As in `IndependentSetK14FreeMemNP`, use `GraphColoring.exists_isPolyTime_isIndContained` to
check the forbidden induced star. It suffices to search edge endpoints since every vertex of
the star has a neighbour.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetClawFree

open BitstringEncoding ComplexityTheory
open DominatingSet (DominatingSetInstance DominatingSetFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The complement certificate -/

private def Omissions (i : DominatingSetInstance) (d : List ℕ) : Prop :=
  d.Nodup ∧ i.1 ≤ i.2.2 + d.length ∧
    ∀ v ∈ d, ∃ e ∈ i.2.1, (e.1 ∉ d ∧ e.2 = v) ∨ (e.2 ∉ d ∧ e.1 = v)

private theorem feasible_iff {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i) :
    DominatingSetFeasible i ↔ ∃ d, Omissions i d := by
  constructor
  · rintro ⟨s, hs, hdom⟩
    refine ⟨sᶜ.toList.map Fin.val, (Finset.nodup_toList _).map Fin.val_injective, ?_, ?_⟩
    · rw [List.length_map, Finset.length_toList, Finset.card_compl, Fintype.card_fin]
      omega
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      obtain ⟨u, hu, -, he⟩ := (hdom a).resolve_left (Finset.mem_compl.mp (Finset.mem_toList.mp ha))
      have hu' : u.val ∉ sᶜ.toList.map Fin.val := by simp [Fin.val_injective.eq_iff, hu]
      exact he.elim (fun h => ⟨_, h, .inl ⟨hu', rfl⟩⟩) fun h => ⟨_, h, .inr ⟨hu', rfl⟩⟩
  · rintro ⟨d, hnd, hsize, hdom⟩
    have hd : ∀ v ∈ d.toFinset, v < i.1 := by
      intro v hv
      obtain ⟨e, he, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hdom v (List.mem_toFinset.mp hv)
      exacts [(hw.2 _ he).2.1, (hw.2 _ he).1]
    refine ⟨(d.toFinset.attachFin hd)ᶜ, ?_, fun v => ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin, Finset.card_attachFin,
        List.toFinset_card_of_nodup hnd]
      omega
    · simp only [Finset.mem_compl, Finset.mem_attachFin, List.mem_toFinset]
      by_cases hv : v.val ∈ d
      · obtain ⟨⟨a, b⟩, he, ⟨hu, rfl⟩ | ⟨hu, rfl⟩⟩ := hdom _ hv
        · exact .inr ⟨⟨a, (hw.2 _ he).1⟩, hu, fun h => hu (h ▸ hv), .inl he⟩
        · exact .inr ⟨⟨b, (hw.2 _ he).2.1⟩, hu, fun h => hu (h ▸ hv), .inr he⟩
      · exact .inl hv

private theorem short {i : DominatingSetInstance} {d : List ℕ}
    (hw : DominatingSet.WellFormed i) (hd : Omissions i d) :
    (bitEncode d).length ≤ (bitEncode i).length ^ 2 := by
  have sub : d ⊆ i.2.1.map Prod.fst ++ i.2.1.map Prod.snd := by
    intro v hv
    obtain ⟨e, he, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hd.2.2 v hv
    exacts [List.mem_append_right _ (List.mem_map_of_mem he),
      List.mem_append_left _ (List.mem_map_of_mem he)]
  have len : d.length ≤ 2 * i.2.1.length := by
    simpa [two_mul] using hd.1.length_le_of_subset sub
  have hE := PolyRaw.length_le_encode_list i.2.1
  refine (list_nat_encode_length_le d i.1.size fun v hv => Nat.size_le_size ?_).trans ?_
  · obtain ⟨e, he, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hd.2.2 v hv
    exacts [(hw.2 _ he).2.1.le, (hw.2 _ he).1.le]
  · simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode, sq]
    exact Nat.mul_le_mul (by omega) (by omega)

/-! ### The check on decoded values -/

-- Every condition except claw-freeness, which has its own test on the encoded instance.
private def Accept (i : DominatingSetInstance) (d : List ℕ) : Prop :=
  DominatingSet.WellFormed i ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧ Omissions i d

private instance (i : DominatingSetInstance) (d : List ℕ) : Decidable (Accept i d) := by
  unfold Accept DominatingSet.WellFormed Omissions
  infer_instance

attribute [local fun_prop] PolyRaw.le in
private theorem polyAccept :
    PolyRaw fun q : DominatingSetInstance × List ℕ => decide (Accept q.1 q.2) := by
  simp only [Accept, DominatingSet.WellFormed, Omissions, ← List.dedup_eq_self, ne_eq,
    Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-- **DOMINATING SET for claw-free graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem dominatingSetClawFree_mem_NP :
    dominatingSetClawFreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨claw, ht, spec⟩ := GraphColoring.exists_isPolyTime_isIndContained
    (SimpleGraph.starGraph (0 : Fin 4)) (by simp only [SimpleGraph.starGraph_adj]; decide)
  have hclaw : PolyRaw fun i : DominatingSetInstance => claw (bitEncode i) :=
    ⟨fun x => [claw x], polyBit ht, fun _ => rfl⟩
  have free {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i) :
      claw (bitEncode i) = false ↔ (DominatingSet.Graph i).IsClawFree := by
    rw [SimpleGraph.isClawFree_iff_not_isIndContained, Bool.eq_false_iff]
    exact not_congr (spec _ i (bitDecode_bitEncode i) hw)
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := DominatingSetInstance)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ DominatingSetFeasible i)
    (V := fun q => !claw (bitEncode q.1) && decide (Accept q.1 q.2)) (fun x => ?_)
    ((PolyRaw.fst.comp hclaw).not_comp.and_comp polyAccept) (fun i d h => ?_) (Polynomial.X ^ 2)
    fun i h => ?_
  · cases h : bitDecode (α := DominatingSetInstance) x <;> simp [dominatingSetClawFreeDec, h]
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨hc, hw, hk, hkn, hd⟩ := h
    exact ⟨⟨hw, (free hw).mp hc, hk, hkn⟩, (feasible_iff hw).mpr ⟨d, hd⟩⟩
  · obtain ⟨⟨hw, hc, hk, hkn⟩, hf⟩ := h
    obtain ⟨d, hd⟩ := (feasible_iff hw).mp hf
    exact ⟨d, by simp [(free hw).mpr hc, Accept, hw, hk, hkn, hd], by simpa using short hw hd⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetClawFree
