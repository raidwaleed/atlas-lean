/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesClawFreeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Flatten

/-!
# PARTITION INTO CLIQUES on claw-free graphs belongs to NP

This file proves `partitionIntoCliquesClawFree_mem_NP`: PARTITION INTO CLIQUES restricted to
claw-free graphs is in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesClawFree

open MetaMathlibExt BitstringEncoding
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Edges := List (ℕ × ℕ)

-- Orient every edge both ways, so that a claw has three arcs with the same source.
private def arcs (E : Edges) := E ++ E.map Prod.swap

private theorem mem_arcs {E : Edges} {u v : ℕ} : (u, v) ∈ arcs E ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp only [arcs, List.mem_append, List.mem_map_swap]

private abbrev NoClaw (A : Edges) : Prop :=
  ∀ e ∈ A, ∀ f ∈ A, ∀ g ∈ A, ¬ (e.1 = f.1 ∧ e.1 = g.1 ∧
    e.2 ≠ f.2 ∧ e.2 ≠ g.2 ∧ f.2 ≠ g.2 ∧ (e.2, f.2) ∉ A ∧ (e.2, g.2) ∉ A ∧ (f.2, g.2) ∉ A)

variable {i : PartitionIntoCliquesInstance}

private theorem ends (hw : PartitionIntoCliques.WellFormed i) {u v : ℕ}
    (h : (u, v) ∈ arcs i.2.1) : u < i.1 ∧ v < i.1 ∧ u ≠ v := by
  rcases mem_arcs.mp h with h | h
  · exact ⟨(hw.1.2 _ h).1, (hw.1.2 _ h).2.1, (hw.1.2 _ h).2.2.1⟩
  · exact ⟨(hw.1.2 _ h).2.1, (hw.1.2 _ h).1, (hw.1.2 _ h).2.2.1.symm⟩

private theorem noClaw_iff (hw : PartitionIntoCliques.WellFormed i) :
    NoClaw (arcs i.2.1) ↔ (Graph i).IsClawFree := by
  constructor
  · rintro h ⟨c, a, b, d, -, -, -, hab, had, hbd, ha, hb, hd, ab, ad, bd⟩
    exact h _ (mem_arcs.mpr ha.2) _ (mem_arcs.mpr hb.2) _ (mem_arcs.mpr hd.2)
      ⟨rfl, rfl, Fin.val_ne_of_ne hab, Fin.val_ne_of_ne had, Fin.val_ne_of_ne hbd,
        fun e => ab ⟨hab, mem_arcs.mp e⟩, fun e => ad ⟨had, mem_arcs.mp e⟩,
        fun e => bd ⟨hbd, mem_arcs.mp e⟩⟩
  · rintro h ⟨c, a⟩ ha ⟨r, b⟩ hb ⟨s, d⟩ hd ⟨rfl, rfl, hab, had, hbd, ab, ad, bd⟩
    have ne {u v : Fin i.1} (hn : u.val ≠ v.val) : u ≠ v := mt (congrArg Fin.val) hn
    exact h ⟨⟨c, (ends hw ha).1⟩, ⟨a, (ends hw ha).2.1⟩, ⟨b, (ends hw hb).2.1⟩,
      ⟨d, (ends hw hd).2.1⟩, ne (ends hw ha).2.2, ne (ends hw hb).2.2, ne (ends hw hd).2.2,
      ne hab, ne had, ne hbd, ⟨ne (ends hw ha).2.2, mem_arcs.mp ha⟩,
      ⟨ne (ends hw hb).2.2, mem_arcs.mp hb⟩, ⟨ne (ends hw hd).2.2, mem_arcs.mp hd⟩,
      fun e => ab (mem_arcs.mpr e.2), fun e => ad (mem_arcs.mpr e.2),
      fun e => bd (mem_arcs.mpr e.2)⟩

-- Each arc in R redirects its source to a representative. Other vertices represent themselves.
private def Valid (i : PartitionIntoCliquesInstance) (d : ℕ) (R : Edges) : Prop :=
  PartitionIntoCliques.WellFormed i ∧ NoClaw (arcs i.2.1) ∧ d = R.length ∧ i.2.2 + d = i.1 ∧
  (R.map Prod.fst).Nodup ∧ ∀ e ∈ R, e ∈ arcs i.2.1 ∧ e.2 ∉ R.map Prod.fst ∧
    ∀ f ∈ R, e.2 = f.2 → e.1 ≠ f.1 → (e.1, f.1) ∈ arcs i.2.1

private instance instDecidableValid (i : PartitionIntoCliquesInstance) (d : ℕ) (R : Edges) :
    Decidable (Valid i d R) := by
  let : Decidable (NoClaw (arcs i.2.1)) := by unfold NoClaw; infer_instance
  unfold Valid PartitionIntoCliques.WellFormed
  infer_instance

private def verify (z : PartitionIntoCliquesInstance × ℕ × Edges) : Bool :=
  decide (Valid z.1 z.2.1 z.2.2)

attribute [local fun_prop] PolyRaw.le in
private theorem polyVerify : PolyRaw verify := by
  classical
  unfold verify Valid PartitionIntoCliques.WellFormed NoClaw arcs Prod.swap
  simp only [← List.dedup_eq_self, ne_eq, List.decide_forall_mem, Bool.decide_and, decide_not]
  simp only [imp_iff_not_or, Bool.decide_or, decide_not]
  fun_prop

private theorem sound {d : ℕ} {R : Edges} (h : Valid i d R) :
    WellFormed i ∧ PartitionIntoCliquesFeasible i := by
  obtain ⟨hw, hc, rfl, hlen, nd, hr⟩ := h
  let S := Finset.range i.1 \ (R.map Prod.fst).toFinset
  have sub : (R.map Prod.fst).toFinset ⊆ Finset.range i.1 := by
    simp only [Finset.subset_iff, List.mem_toFinset, List.mem_map, Finset.mem_range]
    rintro _ ⟨e, he, rfl⟩
    exact (ends hw (hr e he).1).1
  have card : Fintype.card S ≤ i.2.2 := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset sub, List.toFinset_card_of_nodup nd,
      List.length_map, Finset.card_range, ← hlen, Nat.add_sub_cancel]
  have cover (x : Fin i.1) : ∃ t : S, x.val = t.val ∨ (x.val, t.val) ∈ R := by
    by_cases hx : x.val ∈ R.map Prod.fst
    · obtain ⟨⟨u, v⟩, he, rfl⟩ := List.mem_map.mp hx
      exact ⟨⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (ends hw (hr _ he).1).2.1,
        fun hm => (hr _ he).2.1 (List.mem_toFinset.mp hm)⟩⟩, .inr he⟩
    · exact ⟨⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr x.isLt,
        fun hm => hx (List.mem_toFinset.mp hm)⟩⟩, .inl rfl⟩
  choose t ht using cover
  refine ⟨⟨hw, (noClaw_iff hw).mp hc⟩, _, card, fun x => Fintype.equivFin S (t x),
    fun _ x hx y hy hxy => ⟨hxy, ?_⟩⟩
  change (x.val, y.val) ∈ i.2.1 ∨ (y.val, x.val) ∈ i.2.1
  have tx := ht x
  rw [(Fintype.equivFin S).injective (hx.trans hy.symm)] at tx
  rcases tx with a | a <;> rcases ht y with b | b
  · exact (hxy (Fin.ext (a.trans b.symm))).elim
  · rw [a]; exact (mem_arcs.mp (hr _ b).1).symm
  · rw [b]; exact mem_arcs.mp (hr _ a).1
  · exact mem_arcs.mp ((hr _ a).2.2 _ b rfl (Fin.val_ne_of_ne hxy))

private theorem complete (hw : WellFormed i) (hf : PartitionIntoCliquesFeasible i) :
    ∃ R : Edges, Valid i R.length R := by
  obtain ⟨k, hk, c, hc⟩ := hf
  let : Nonempty (Fin i.1) := ⟨⟨0, hw.1.2.1.trans_le hw.1.2.2⟩⟩
  let r := Function.invFun c
  -- Extend the representatives to exactly K vertices by splitting off singleton blocks.
  obtain ⟨S, hs, _, hK⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ
    (Finset.univ.image r)) (Finset.card_image_le.trans (by simpa using hk))
    (by simpa using hw.1.2.2)
  have rep (u : Fin i.1) : r (c u) ∈ S := hs (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have eq (u : Fin i.1) : c (r (c u)) = c u := Function.invFun_eq ⟨u, rfl⟩
  refine ⟨Sᶜ.toList.map fun u => (u.val, (r (c u)).val), hw.1, (noClaw_iff hw.1).mpr hw.2,
    rfl, ?_, ?_, ?_⟩
  · simp [Finset.card_compl, hK, Nat.add_sub_of_le hw.1.2.2]
  · rw [List.map_map]; exact Sᶜ.nodup_toList.map Fin.val_injective
  · simp only [List.forall_mem_map, List.map_map, Finset.mem_toList, Finset.mem_compl]
    simp only [List.mem_map, Function.comp_apply, Finset.mem_toList, Finset.mem_compl]
    intro u hu
    have ne : u ≠ r (c u) := fun h => hu (h.symm ▸ rep u)
    refine ⟨mem_arcs.mpr (hc (c u) rfl (eq u) ne).2, ?_, fun v _ he huv => ?_⟩
    · rintro ⟨v, hv, he⟩
      exact hv ((Fin.ext he : v = r (c u)).symm ▸ rep u)
    · have h := (eq u).symm.trans ((congrArg c (Fin.ext he)).trans (eq v))
      exact mem_arcs.mpr (hc (c v) h rfl (mt (congrArg Fin.val) huv)).2

/-- **PARTITION INTO CLIQUES for claw-free graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesClawFree_mem_NP :
    partitionIntoCliquesClawFreeDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  obtain ⟨q, hq⟩ := PolyRaw.length_bound (f := fun i : PartitionIntoCliquesInstance =>
    ((arcs i.2.1).length, arcs i.2.1)) (by unfold arcs Prod.swap; fun_prop)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod ce cn))
    (polyDecodable_prod dn (polyDecodable_prod de dn)) (polyCanonical_prod cn ce)
    (polyDecodable_prod dn de) (P := fun i => WellFormed i ∧ PartitionIntoCliquesFeasible i)
    ?_ polyVerify (fun _ _ h => sound (of_decide_eq_true h)) q ?_
  · intro x
    cases h : bitDecode (α := PartitionIntoCliquesInstance) x <;>
      simp [partitionIntoCliquesClawFreeDec, h]
  · rintro i ⟨hw, hf⟩
    obtain ⟨R, h⟩ := complete hw hf
    refine ⟨(R.length, R), decide_eq_true h, le_trans ?_ (hq i)⟩
    -- The redirections constructed above permute a sublist of the oriented edges.
    obtain ⟨-, -, -, -, nd, hr⟩ := h
    have hs : R.Subperm (arcs i.2.1) := (nd.of_map _).subperm fun e he => (hr e he).1
    rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
    refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (PolyRaw.length_encode_nat_mono hs.length_le)) _) ?_
    obtain ⟨l, hp, hl⟩ := hs
    exact ((hp.map bitEncode).map delimit).flatten.length_eq.symm.le.trans
      (((hl.map bitEncode).map delimit).flatten.length_le)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesClawFree
