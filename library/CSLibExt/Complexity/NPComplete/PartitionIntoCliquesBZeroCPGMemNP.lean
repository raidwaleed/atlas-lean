/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPGDefs
import CSLibExt.Complexity.NPComplete.IndependentSetBZeroCPGMemNP
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.Preimage
import Mathlib.Data.Finset.Sort

/-!
# PARTITION INTO CLIQUES on B₀-CPG graphs belongs to NP

The proof combines a sparse table of clique labels with `independentSetBZeroCPG_mem_NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPG

open MetaMathlibExt BitstringEncoding ComplexityTheory
open PartitionIntoCliques (PartitionIntoCliquesInstance PartitionIntoCliquesFeasible)
open IndependentSetBZeroCPG (IndependentSetBZeroCPGInstance independentSetBZeroCPGDec
  independentSetBZeroCPG_mem_NP)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

-- A row `(v, j)` gives the vertex `v` the label `j`. Each of the `i.1 - T.length` omitted vertices
-- gets a separate block; `i.2.2 + T.length - i.1` labels remain for the listed vertices.
private def Fits (i : PartitionIntoCliquesInstance) (T : List (ℕ × ℕ)) : Prop :=
  i.1 ≤ i.2.2 + T.length ∧ (T.map Prod.fst).Nodup ∧
    ∀ a ∈ T, a.1 < i.1 ∧ a.2 + i.1 < i.2.2 + T.length ∧ ∀ b ∈ T, a.2 = b.2 →
      a.1 = b.1 ∨ (a.1, b.1) ∈ i.2.1 ∨ (b.1, a.1) ∈ i.2.1

variable {i : PartitionIntoCliquesInstance} {T : List (ℕ × ℕ)}

private theorem Fits.feasible (h : Fits i T) : PartitionIntoCliquesFeasible i := by
  obtain ⟨hk, hd, hr⟩ := h
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hk
  let keys := (T.map Prod.fst).toFinset
  let outside := Finset.range i.1 \ keys
  have hs : keys ⊆ Finset.range i.1 := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact Finset.mem_range.mpr (hr a ha).1
  have hkeys : keys.card = T.length := by rw [List.toFinset_card_of_nodup hd, List.length_map]
  have hcard : Fintype.card (Fin q ⊕ ↥outside) = i.2.2 := by
    have := Finset.card_le_card hs
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset hs]
    rw [Finset.card_range] at this ⊢
    omega
  have label (v : Fin i.1) (hv : v.val ∈ keys) : ∃ j : Fin q, (v.val, j.val) ∈ T := by
    obtain ⟨⟨a, b⟩, hab, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have := (hr _ hab).2.1
    exact ⟨⟨b, by omega⟩, (show a = v.val from he) ▸ hab⟩
  choose l hl using label
  let block (v : Fin i.1) : Fin q ⊕ ↥outside :=
    if hv : v.val ∈ keys then .inl (l v hv)
    else .inr ⟨v.val, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr v.isLt, hv⟩⟩
  let e := Fintype.equivFin (Fin q ⊕ ↥outside)
  refine ⟨_, hcard.le, e ∘ block, fun j a ha b hb' hne => ⟨hne, ?_⟩⟩
  have he : block a = block b := e.injective ((show e (block a) = j from ha).trans hb'.symm)
  unfold block at he
  split at he <;> split at he
  · rename_i h₁ h₂
    exact ((hr _ (hl a h₁)).2.2 _ (hl b h₂) (congrArg Fin.val (Sum.inl.inj he))).resolve_left
      (fun h => hne (Fin.ext h))
  · cases he
  · cases he
  · exact (hne (Fin.ext (congrArg Subtype.val (Sum.inr.inj he)))).elim

private theorem small_table (hf : PartitionIntoCliquesFeasible i) :
    ∃ T, Fits i T ∧ T.length ≤ i.1 ∧ T.length ≤ 2 * i.2.1.length := by
  obtain ⟨m, hm, c, hc⟩ := hf
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  let S := Finset.univ.filter fun v : Fin i.1 => v.val ∈ ends
  have hsize : S.card ≤ 2 * i.2.1.length := by
    have hsub : S.image Fin.val ⊆ ends.toFinset := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    rw [← Finset.card_image_of_injective S Fin.val_injective]
    exact (Finset.card_le_card hsub).trans (by simpa [ends, two_mul] using ends.toFinset_card_le)
  -- An isolated vertex uses a label no other vertex can use.
  have unique {v w : Fin i.1} (hv : v ∈ Sᶜ) (he : c v = c w) : v = w := by
    by_contra hn
    apply Finset.mem_compl.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases (hc (c w) he rfl hn).2 with h | h
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩)
  let labels := S.image c
  have disj : Disjoint (Sᶜ.image c) labels := by
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hj'
    exact Finset.mem_compl.mp hv ((unique hv he.symm).symm ▸ hw)
  have budget : Sᶜ.card + labels.card ≤ i.2.2 := by
    have h := (Sᶜ.image c ∪ labels).card_le_univ
    rw [Finset.card_union_of_disjoint disj, Finset.card_image_of_injOn
      (show Set.InjOn c ↑(Sᶜ) from fun _ hv _ _ => unique hv), Fintype.card_fin] at h
    exact h.trans hm
  let label (v : Fin i.1) : ℕ :=
    if h : c v ∈ labels then (labels.equivFin ⟨c v, h⟩).val else 0
  let row (v : Fin i.1) := (v.val, label v)
  have hn := S.card_compl_add_card
  rw [Fintype.card_fin] at hn
  refine ⟨S.sort.map row, ⟨?_, ?_, fun a ha => ?_⟩, by simpa using S.card_le_univ,
    by simpa using hsize⟩
  · rw [List.length_map, Finset.length_sort]
    omega
  · rw [List.map_map]
    exact (Finset.sort_nodup ..).map Fin.val_injective
  · rw [List.length_map, Finset.length_sort]
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    have hv' : c v ∈ labels := Finset.mem_image_of_mem c ((Finset.mem_sort _).mp hv)
    refine ⟨v.isLt, ?_, fun b hb he => ?_⟩
    · have := (labels.equivFin ⟨c v, hv'⟩).isLt
      rw [show (row v).2 = _ from dite_eq_left hv']
      omega
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
      have hw' : c w ∈ labels := Finset.mem_image_of_mem c ((Finset.mem_sort _).mp hw)
      change label v = label w at he
      simp only [label, dite_eq_left hv', dite_eq_left hw', Fin.val_inj, Equiv.apply_eq_iff_eq,
        Subtype.mk.injEq] at he
      by_cases h : v = w
      · exact .inl (congrArg Fin.val h)
      · exact .inr (hc (c w) he rfl h).2

/-! ### Checking a sparse table on decoded values -/

private instance instDecidableFits (i : PartitionIntoCliquesInstance) (T : List (ℕ × ℕ)) :
    Decidable (Fits i T) := by
  unfold Fits
  infer_instance

private def check (z : PartitionIntoCliquesInstance × List (ℕ × ℕ)) : Bool :=
  decide ((0 < z.1.2.2 ∧ z.1.2.2 ≤ z.1.1) ∧ Fits z.1 z.2)

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw check := by
  unfold check
  -- `Fits` is unfolded after the split, so that each part is decidable by instance search.
  simp only [Bool.decide_and]
  simp only [Fits, ← List.dedup_eq_self, imp_iff_not_or, Bool.decide_and, Bool.decide_or,
    decide_not, List.decide_forall_mem]
  fun_prop

-- With `L` the encoded length of the instance, the table that `small_table` builds has at most `L`
-- rows of encoded length below `L`.
private theorem check_complete (hk : 0 < i.2.2 ∧ i.2.2 ≤ i.1)
    (hf : PartitionIntoCliquesFeasible i) :
    ∃ T, check (i, T) = true ∧ (bitEncode T).length ≤ 2 * (bitEncode i).length ^ 2 := by
  obtain ⟨T, hT, hn, hl⟩ := small_table hf
  refine ⟨T, decide_eq_true ⟨hk, hT⟩, ?_⟩
  have hE := PolyRaw.length_le_encode_list i.2.1
  have hb := PolyRaw.length_encode_list_le T (2 * i.1.size + 1 + i.2.2.size) fun a ha => by
    have h := hT.2.2 a ha
    have := Nat.size_le_size h.1.le
    have := Nat.size_le_size (show a.2 ≤ i.2.2 by omega)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  simp only [PolyRaw.length_encode_prod i, PolyRaw.length_encode_prod i.2,
    BinaryNatEncoding.length_bitEncode]
  generalize hL : 2 * i.1.size + 1 + (2 * (bitEncode i.2.1).length + 1 + i.2.2.size) = L
  nlinarith [Nat.mul_le_mul (show T.length ≤ L by omega)
    (show 2 * (2 * i.1.size + 1 + i.2.2.size) + 1 ≤ 2 * L by omega)]

/-! ### Combining the graph and partition certificates -/

-- With a positive vertex count, an independent set of size one always exists.
private def graphQuery (i : PartitionIntoCliquesInstance) : IndependentSetBZeroCPGInstance :=
  (i.1, i.2.1, 1)

private theorem graphQuery_iff (hk : 0 < i.2.2 ∧ i.2.2 ≤ i.1) :
    independentSetBZeroCPGDec (bitEncode (graphQuery i)) = true ↔ WellFormed i := by
  simp only [independentSetBZeroCPGDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h, hg, -⟩, -⟩
    exact ⟨⟨h, hk⟩, hg⟩
  · rintro ⟨⟨h, -⟩, hg⟩
    have hn := hk.1.trans_le hk.2
    exact ⟨⟨h, hg, Nat.zero_lt_one, hn⟩, {⟨0, hn⟩}, (Finset.card_singleton _).ge, by simp⟩

/-- **PARTITION INTO CLIQUES on `B₀-CPG` graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesBZeroCPG_mem_NP :
    partitionIntoCliquesBZeroCPGDec ∈ Cslib.Complexity.NP := by
  classical
  have cl := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have dl := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have ci := polyCanonical_prod polyCanonical_nat (polyCanonical_prod cl polyCanonical_nat)
  have di := polyDecodable_prod polyDecodable_nat (polyDecodable_prod dl polyDecodable_nat)
  let P (i : PartitionIntoCliquesInstance) : Prop :=
    (0 < i.2.2 ∧ i.2.2 ≤ i.1) ∧ PartitionIntoCliquesFeasible i
  have hP : (fun x => (bitDecode x).elim false fun i => decide (P i)) ∈ Cslib.Complexity.NP := by
    refine mem_NP_of_polyRaw ci di cl dl (P := P) (fun x => ?_) polyCheck (fun i T h => ?_)
      (2 * Polynomial.X ^ 2) fun i h => by simpa using check_complete h.1 h.2
    · cases bitDecode (α := PartitionIntoCliquesInstance) x <;> simp
    · exact (of_decide_eq_true h).imp_right Fits.feasible
  -- Rewrite the canonical form of the input into the encoded graph query.
  obtain ⟨C, hC, hCe⟩ := ci
  obtain ⟨Q, hQ, hQe⟩ : PolyRaw graphQuery := by unfold graphQuery; fun_prop
  convert Cslib.Complexity.and_mem_NP (comp_mem_NP independentSetBZeroCPG_mem_NP (hC.comp hQ)) hP
    using 1
  funext x
  cases hx : bitDecode (α := PartitionIntoCliquesInstance) x with
  | none => simp [partitionIntoCliquesBZeroCPGDec, hx]
  | some i =>
    rw [Bool.eq_iff_iff]
    simp only [partitionIntoCliquesBZeroCPGDec, hx, Function.comp_apply, hCe x i hx, hQe,
      Option.elim_some, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hw, hf⟩ => ⟨(graphQuery_iff hw.1.2).mpr hw, hw.1.2, hf⟩,
      fun ⟨hq, hk, hf⟩ => ⟨(graphQuery_iff hk).mp hq, hf⟩⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPG
