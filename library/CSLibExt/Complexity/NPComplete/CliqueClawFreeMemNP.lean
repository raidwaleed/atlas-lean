/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueClawFreeDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Fin

/-!
# CLIQUE for claw-free graphs belongs to NP

The certificate lists `K` distinct vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueClawFree

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The test on an instance `(n, E, K)` and a list `vs` of vertices, apart from claw-freeness.
private def check (i : CliqueClawFreeInstance) (vs : List ℕ) : Bool :=
  decide i.2.1.Nodup && i.2.1.all (fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
    !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ i.2.1)) &&
  decide (0 < i.2.2) && decide vs.Nodup && decide (vs.length = i.2.2) &&
  vs.all (fun u => decide (u < i.1)) &&
  vs.all fun u => vs.all fun v =>
    decide (u = v) || (decide ((u, v) ∈ i.2.1) || decide ((v, u) ∈ i.2.1))

private theorem check_iff {i : CliqueClawFreeInstance} {vs : List ℕ} :
    check i vs = true ↔ GraphColoring.WellFormed i ∧ 0 < i.2.2 ∧ vs.Nodup ∧
      vs.length = i.2.2 ∧ (∀ u ∈ vs, u < i.1) ∧
      ∀ u ∈ vs, ∀ v ∈ vs, u ≠ v → (u, v) ∈ i.2.1 ∨ (v, u) ∈ i.2.1 := by
  simp only [check, GraphColoring.WellFormed, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, and_assoc,
    or_iff_not_imp_left, ne_eq]

private theorem polyRaw_check :
    PolyRaw fun z : CliqueClawFreeInstance × List ℕ => check z.1 z.2 := by
  simp only [check, ← List.dedup_eq_self]
  fun_prop

-- A nonsingleton clique can use only edge endpoints. The size of each label, not
-- the numeric value of the vertex count, bounds its contribution to the certificate.
private theorem short {i : CliqueClawFreeInstance} {S : Finset (Fin i.1)}
    (hc : (Graph i).IsClique (S : Set (Fin i.1))) :
    (bitEncode (S.toList.map Fin.val)).length ≤
      (2 * (bitEncode i).length + 1) * (2 * (bitEncode i).length + 1) := by
  have hlen : (S.toList.map Fin.val).length ≤ 2 * (bitEncode i).length + 1 := by
    by_cases hs : 1 < S.card
    · have hsub : S.toList.map Fin.val ⊆ i.2.1.map Prod.fst ++ i.2.1.map Prod.snd := by
        intro u hu
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
        obtain ⟨b, hb, hne⟩ := Finset.exists_mem_ne hs a
        rcases (hc (Finset.mem_toList.mp ha) hb hne.symm).2 with h | h
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩)
      have h := (S.nodup_toList.map Fin.val_injective).length_le_of_subset hsub
      have hm := (PolyRaw.length_le_encode_list i.2.1).trans
        ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
      simp only [List.length_append, List.length_map] at h ⊢
      omega
    · rw [List.length_map, Finset.length_toList]
      omega
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun u hu => ?_).trans
    (Nat.mul_le_mul_right _ hlen)
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
  exact (PolyRaw.length_encode_nat_mono a.isLt.le).trans (PolyRaw.length_encode_fst_le i)

/-- **CLIQUE for claw-free graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cliqueClawFree_mem_NP :
    cliqueClawFreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨t, ht, htiff⟩ := GraphColoring.exists_isPolyTime_isIndContained
    (SimpleGraph.starGraph (0 : Fin 4))
    (SimpleGraph.connected_starGraph _).preconnected.exists_adj_of_nontrivial
  have hfree {i : CliqueClawFreeInstance} (h : GraphColoring.WellFormed i) :
      (!t (bitEncode i)) = true ↔ (Graph i).IsClawFree := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, htiff _ i (bitDecode_bitEncode i) h,
      SimpleGraph.isClawFree_iff_not_isIndContained]
    rfl
  have htr : PolyRaw fun i : CliqueClawFreeInstance => t (bitEncode i) :=
    ⟨fun x => [t x], polyBit ht, fun _ => rfl⟩
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CliqueClawFreeFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat) (fun x => ?_)
    (V := fun z => check z.1 z.2 && !t (bitEncode z.1))
    (polyRaw_check.and_comp (PolyRaw.fst.comp htr).not_comp) (fun i vs h => ?_)
    ((2 * Polynomial.X + 1) * (2 * Polynomial.X + 1)) ?_
  · cases hx : bitDecode (α := CliqueClawFreeInstance) x <;> simp [cliqueClawFreeDec, hx]
  · obtain ⟨hw, ht'⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hg, hk, hnd, hl, hb, hp⟩ := check_iff.mp hw
    let S := vs.toFinset.attachFin (n := i.1) (by simpa using hb)
    have hcard : S.card = i.2.2 := by
      rw [Finset.card_attachFin, List.toFinset_card_of_nodup hnd, hl]
    have hn := Finset.card_le_univ S
    rw [Fintype.card_fin, hcard] at hn
    refine ⟨⟨hg, (hfree hg).mp ht', hk, hn⟩, S, hcard.ge, ?_⟩
    intro a ha b hb hab
    exact ⟨hab, hp a.val (List.mem_toFinset.mp ((Finset.mem_attachFin _).mp ha)) b.val
      (List.mem_toFinset.mp ((Finset.mem_attachFin _).mp hb)) (mt Fin.ext hab)⟩
  · rintro i ⟨⟨hg, hf, hk, -⟩, T, hT, hc⟩
    obtain ⟨S, hs, hcard⟩ := Finset.exists_subset_card_eq hT
    have hcl : (Graph i).IsClique (S : Set (Fin i.1)) := hc.subset hs
    refine ⟨S.toList.map Fin.val, Bool.and_eq_true_iff.mpr ⟨check_iff.mpr
      ⟨hg, hk, S.nodup_toList.map Fin.val_injective, by simp [hcard], by simp, ?_⟩,
      (hfree hg).mpr hf⟩, by simpa using short hcl⟩
    intro u hu v hv hne
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    exact (hcl (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)
      (fun h => hne (congrArg Fin.val h))).2

end MetaMathlibExt.Complexity.NPComplete.CliqueClawFree
