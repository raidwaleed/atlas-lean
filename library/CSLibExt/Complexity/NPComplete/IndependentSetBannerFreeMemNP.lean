/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetBannerFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTime.List
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# INDEPENDENT SET on banner-free graphs belongs to NP

The verifier checks that the edge list is simple on `Fin n`, that `0 < K ≤ n` and that there is
no induced banner. It asks for a list meeting every edge with at most `n - K` distinct entries.
On a yes-instance, keeping just the edge endpoints outside an independent set of size at least
`K` gives such a list of polynomial encoded length. Every banner vertex has a neighbour, so the
banner test also uses just the endpoints, without enumerating all `n` vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetBannerFree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop Cslib.Complexity.PolyTimeKit
open TriangleFreeIndependentSet (Graph TriangleFreeIndependentSetFeasible)
open TriangleFreeIndependentSet renaming TriangleFreeIndependentSetInstance → Input

private def endpoints (i : Input) := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd

private theorem polyEndpoints : PolyRaw endpoints := by
  have he : PolyRaw fun i : Input => i.2.1 := PolyRaw.snd.comp PolyRaw.fst
  exact PolyRaw.append (he.listMap (f := fun _ => Prod.fst) (PolyRaw.snd.comp PolyRaw.fst))
    (he.listMap (f := fun _ => Prod.snd) (PolyRaw.snd.comp PolyRaw.snd))

-- Every vertex of the banner has a neighbour.
private theorem graphP_adj_exists : ∀ a, ∃ b, graphP.Adj a b := by
  unfold graphP Cslib.Complexity.Karp.edgeGraph
  decide

open Classical in
private theorem polyBanner : PolyRaw fun i : Input => decide (graphP.IsIndContained (Graph i)) := by
  -- On a candidate tuple, check the range, injectivity and adjacency on every ordered pair.
  let fits (p : Fin 5 × Fin 5) (z : Input × List ℕ) :=
    let u := z.2.getD p.1 0
    let v := z.2.getD p.2 0
    decide (u < z.1.1 ∧ (u = v ↔ p.1 = p.2) ∧
      (u ≠ v ∧ ((u, v) ∈ z.1.2.1 ∨ (v, u) ∈ z.1.2.1) ↔ graphP.Adj p.1 p.2))
  have hp := PolyRaw.map_const Finset.univ.toList (f := fits) fun p _ => by
    simp only [fits, ne_eq, Bool.decide_and, Bool.decide_or, decide_not, ← decide_eq_decide]
    fun_prop
  have ht : PolyRaw fun i => (List.replicate 5 (endpoints i)).sections :=
    exists_raw (PolyTime.listTuples polyEndpoints.isPolyTime 5)
  refine (PolyRaw.any_comp (p := fun i t =>
    (Finset.univ.toList.map fun p => fits p (i, t)).all id) ht
    (PolyRaw.all_comp (p := fun _ => id) hp PolyRaw.snd)).congr fun i => ?_
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.all_map, List.all_eq_true, Finset.mem_toList,
    Finset.mem_univ, true_implies, Prod.forall, Function.comp_apply, id_eq, fits, decide_eq_true_eq]
  constructor
  · rintro ⟨t, -, h⟩
    let f (a : Fin 5) : Fin i.1 := ⟨t.getD a 0, (h a a).1⟩
    refine ⟨⟨⟨f, fun a b he => (h a b).2.1.mp (congrArg Fin.val he)⟩, ?_⟩⟩
    intro a b
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, ← Fin.val_inj]
    exact (h a b).2.2
  · rintro ⟨f⟩
    refine ⟨List.ofFn fun a => (f a).val, PolyTime.mem_sections_replicate.mpr
      ⟨List.length_ofFn, List.forall_mem_ofFn_iff.mpr fun a => ?_⟩, fun a b => ?_⟩
    · obtain ⟨b, hb⟩ := graphP_adj_exists a
      rcases (f.map_rel_iff.mpr hb).2 with h | h
      · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) h)
      · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) h)
    · have read (j : Fin 5) : (List.ofFn fun k => (f k).val).getD j 0 = (f j).val := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt), List.getElem_ofFn]
      rw [read a, read b]
      refine ⟨(f a).isLt, Fin.val_inj.trans f.injective.eq_iff, ?_⟩
      rw [ne_eq, Fin.val_inj]
      exact f.map_rel_iff

open Classical in
private noncomputable def verify (z : Input × List ℕ) := decide (WellFormed z.1 ∧
  z.1.2.2 + z.2.toFinset.card ≤ z.1.1 ∧ ∀ e ∈ z.1.2.1, e.1 ∈ z.2 ∨ e.2 ∈ z.2)

private theorem polyVerify : PolyRaw verify := by
  classical
  have hb := (PolyRaw.fst (β := List ℕ)).comp polyBanner
  unfold verify
  simp only [WellFormed, ← List.dedup_eq_self, List.card_toFinset, ne_eq, ← Nat.not_lt,
    Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem]
  fun_prop

/-- **INDEPENDENT SET on `P`-free (banner-free) graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem independentSetBannerFree_mem_NP :
    independentSetBannerFreeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨q, hq⟩ := polyLengthBound polyEndpoints.isPolyTime
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TriangleFreeIndependentSetFeasible i)
    Decodable.canon (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)) Decodable.canon (polyDecodable_list polyDecodable_nat)
    ?_ polyVerify ?_ q ?_
  · intro x
    cases hd : bitDecode (α := Input) x <;> simp [independentSetBannerFreeDec, hd]
  · intro i c h
    obtain ⟨hw, hk, hc⟩ := of_decide_eq_true h
    let t := Finset.univ.filter fun v : Fin i.1 => v.val ∈ c
    have ht : t.card ≤ c.toFinset.card := Finset.card_le_card_of_injOn Fin.val
      (fun _ hv => List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2) Fin.val_injective.injOn
    refine ⟨hw, tᶜ, ?_, ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin]
      exact Nat.le_sub_of_add_le ((Nat.add_le_add_left ht _).trans hk)
    have outside {v : Fin i.1} (hv : v ∈ tᶜ) : v.val ∉ c := fun h =>
      Finset.mem_compl.mp hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rintro u hu v hv _ ⟨-, h | h⟩
    · exact (hc _ h).elim (outside hu) (outside hv)
    · exact (hc _ h).elim (outside hv) (outside hu)
  · rintro i ⟨hw, s, hs, hind⟩
    let c := (endpoints i).filter fun v => decide (v ∈ sᶜ.image Fin.val)
    refine ⟨c, decide_eq_true ?_, (length_bitEncode_sublist List.filter_sublist).trans (hq i)⟩
    refine ⟨hw, ?_, fun e he => ?_⟩
    · have h : c.toFinset ⊆ sᶜ.image Fin.val := fun _ hv =>
        of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
      have ht := Finset.card_le_card h
      rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_compl,
        Fintype.card_fin] at ht
      exact (Nat.add_le_add hs ht).trans_eq (Nat.add_sub_of_le
        (by simpa only [Fintype.card_fin] using Finset.card_le_univ s))
    · obtain ⟨hu, hv, hne, -⟩ := hw.1.2 e he
      have h : (⟨e.1, hu⟩ : Fin i.1) ∈ sᶜ ∨ (⟨e.2, hv⟩ : Fin i.1) ∈ sᶜ := by
        simp only [Finset.mem_compl, or_iff_not_imp_left, not_not]
        exact fun a b => hind a b (mt (congrArg Fin.val) hne) ⟨mt (congrArg Fin.val) hne, .inl he⟩
      exact h.imp (fun a => List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map_of_mem he),
        decide_eq_true (Finset.mem_image_of_mem Fin.val a)⟩) fun b => List.mem_filter.mpr
          ⟨List.mem_append_right _ (List.mem_map_of_mem he),
            decide_eq_true (Finset.mem_image_of_mem Fin.val b)⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetBannerFree
