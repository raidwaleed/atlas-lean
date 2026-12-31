/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Perm.Subperm

/-!
# PARTITION INTO HAMILTONIAN SUBGRAPHS belongs to NP

The verifier checks that the directed graph is well formed and that the proposed list contains
`n` input arcs with distinct sources, distinct targets and no opposite pair. These arcs give a
permutation of the `n` vertices with no cycles of length one or two. Conversely, for a well-formed
feasible instance we can select the permutation arcs in input order. The canonical encoding of
this witness is no longer than the canonical encoding of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphs

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private def Cover (i : PartitionIntoHamiltonianSubgraphsInstance) (fs : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ fs, p ∈ i.2) ∧ fs.length = i.1 ∧ (fs.map Prod.fst).Nodup ∧
    (fs.map Prod.snd).Nodup ∧ ∀ p ∈ fs, (p.2, p.1) ∉ fs

private theorem Cover.feasible {i : PartitionIntoHamiltonianSubgraphsInstance} {fs : List (ℕ × ℕ)}
    (h : Cover i fs) (hw : WellFormed i) : PartitionIntoHamiltonianSubgraphsFeasible i := by
  obtain ⟨hsub, hl, hs, ht, hop⟩ := h
  have perm : (fs.map Prod.fst).Perm (List.range i.1) := by
    refine (hs.subperm ?_).perm_of_length_le (by simp [hl])
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hw.2 _ (hsub p hp)).1
  have out (v : Fin i.1) : ∃ w : Fin i.1, (v.val, w.val) ∈ fs := by
    obtain ⟨⟨u, w⟩, hp, hu⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_range.mpr v.isLt))
    change u = v.val at hu
    subst u
    exact ⟨⟨w, (hw.2 _ (hsub _ hp)).2.1⟩, hp⟩
  choose f hf using out
  have hi : Function.Injective f := by
    intro u v huv
    have eq := List.inj_on_of_nodup_map ht (hf u) (hf v) (congrArg Fin.val huv)
    exact Fin.ext (congrArg Prod.fst eq)
  refine ⟨Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩, fun v => ?_⟩
  have hm := hsub _ (hf v)
  refine ⟨hm, fun hv => (hw.2 _ hm).2.2 (congrArg Fin.val hv.symm), ?_⟩
  change f (f v) ≠ v
  intro hv
  exact hop _ (hf v) (by simpa only [hv] using hf (f v))

private theorem exists_cover {i : PartitionIntoHamiltonianSubgraphsInstance}
    (hf : PartitionIntoHamiltonianSubgraphsFeasible i) : ∃ fs, fs.Sublist i.2 ∧ Cover i fs := by
  obtain ⟨σ, hσ⟩ := hf
  let arc (v : Fin i.1) := (v.val, (σ v).val)
  have hinj : Function.Injective arc := fun _ _ h => Fin.ext (congrArg Prod.fst h)
  have sub : (List.finRange i.1).map arc ⊆ i.2 := by
    intro p hp
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
    exact (hσ v).1
  obtain ⟨fs, hp, hs⟩ := ((List.nodup_finRange _).map hinj).subperm sub
  refine ⟨fs, hs, fun _ hm => hs.subset hm, by simpa using hp.length_eq, ?_, ?_, ?_⟩
  · rw [(hp.map Prod.fst).nodup_iff, List.map_map]
    exact (List.nodup_finRange _).map Fin.val_injective
  · rw [(hp.map Prod.snd).nodup_iff, List.map_map]
    exact (List.nodup_finRange _).map (Fin.val_injective.comp σ.injective)
  · intro p hm hrev
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hm)
    obtain ⟨u, -, hu⟩ := List.mem_map.mp (hp.mem_iff.mp hrev)
    have h : u = σ v := Fin.ext (congrArg Prod.fst hu)
    subst u
    exact (hσ v).2.2 (Fin.ext (congrArg Prod.snd hu))

private def check (z : PartitionIntoHamiltonianSubgraphsInstance × List (ℕ × ℕ)) : Bool :=
  @decide (WellFormed z.1 ∧ Cover z.1 z.2) (by unfold WellFormed Cover; infer_instance)

private theorem check_iff {i : PartitionIntoHamiltonianSubgraphsInstance} {fs : List (ℕ × ℕ)} :
    check (i, fs) = true ↔ WellFormed i ∧ Cover i fs := by
  simp only [check, decide_eq_true_eq]

private theorem polyCheck : PolyRaw check := by
  unfold check WellFormed Cover
  simp only [Bool.decide_and, List.decide_forall_mem, ← List.dedup_eq_self, ne_eq, decide_not]
  fun_prop

/-- **PARTITION INTO HAMILTONIAN SUBGRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem partitionIntoHamiltonianSubgraphs_mem_NP :
    partitionIntoHamiltonianSubgraphsDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ PartitionIntoHamiltonianSubgraphsFeasible i)
    (polyCanonical_prod polyCanonical_nat hc) (polyDecodable_prod polyDecodable_nat hd)
    hc hd ?_ polyCheck ?_ Polynomial.X ?_
  · intro x
    cases hx : bitDecode (α := PartitionIntoHamiltonianSubgraphsInstance) x <;>
      simp [partitionIntoHamiltonianSubgraphsDec, hx]
  · intro i fs h
    obtain ⟨hw, hcov⟩ := check_iff.mp h
    exact ⟨hw, hcov.feasible hw⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨fs, hs, hcov⟩ := exists_cover hf
    refine ⟨fs, check_iff.mpr ⟨hw, hcov⟩, ?_⟩
    rw [Polynomial.eval_X, length_bitEncode_prod]
    exact (length_bitEncode_sublist hs).trans (Nat.le_add_left _ _)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphs
