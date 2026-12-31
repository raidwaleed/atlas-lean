/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GeneDuplicationSpeciesTreeDefs
import CSLibExt.Bioinformatics.Phylogenetics.Splits
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# Gene duplication belongs to NP

The certificate of `geneDuplicationSpeciesTree_mem_NP` lists the clusters of a species tree. The
verifier works on decoded values: it checks that the instance is well formed and that the listed
clusters form a binary hierarchy on the species, and it compares the number of duplications of the
gene trees with the bound. A yes-instance has an accepted certificate of encoded length at most
`2 * m * (2 * m + 1)`, where `m` is the encoded length of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeneDuplicationSpeciesTree

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_cons length_bitEncode_list_le
  length_bitEncode_prod length_bitEncode_sublist length_le_length_bitEncode)

private abbrev Instance := GeneDuplicationSpeciesTreeInstance
private abbrev Family := List (List ℕ)

private def clusterFamily (f : Family) : Finset (Finset ℕ) :=
  (f.map List.toFinset).toFinset

/-! ### Counting duplications -/

open Classical in
/-- The number of distinct lists left when each listed cluster of `G` that is a duplication for the
species clusters in `f` is replaced by the increasing list of its elements that are leaves of `G`.
It is the number of duplications when the listed clusters contain only leaves of `G`
(`count_eq`). -/
private noncomputable def count (f : Family) (G : GeneTree) : ℕ :=
  ((G.2.filter fun c => IsDuplication (clusterFamily f) G c.toFinset).map fun c =>
    (List.range G.1.length).filter (· ∈ c)).dedup.length

private theorem count_eq (f : Family) {G : GeneTree} (h : ∀ c ∈ G.2, ∀ x ∈ c, x < G.1.length) :
    count f G = duplications (clusterFamily f) G := by
  classical
  unfold count duplications
  rw [← List.card_toFinset, ← Finset.card_image_of_injOn (f := fun C : Finset ℕ =>
    (List.range G.1.length).filter (· ∈ C))]
  · congr 1
    ext l
    simp [geneClusters, and_assoc]
  · refine Set.LeftInvOn.injOn (f₁' := List.toFinset) fun C hC => ?_
    obtain ⟨c, hc, rfl⟩ : ∃ c ∈ G.2, c.toFinset = C := by
      simpa [geneClusters] using (Finset.mem_filter.mp hC).1
    ext x
    simpa using h c hc x

/-! ### The species of a well-formed instance -/

-- The species of all gene leaves, with repetitions.
private def labels (i : Instance) : List ℕ :=
  (i.2.1.map Prod.fst).flatten

private theorem mem_labels {i : Instance} {s : ℕ} : s ∈ labels i ↔ ∃ G ∈ i.2.1, s ∈ G.1 := by
  simp [labels]

private theorem le_labels {i : Instance} (h : ∀ s < i.1, ∃ G ∈ i.2.1, s ∈ G.1) :
    i.1 ≤ (labels i).length := by
  have hsub : Finset.range i.1 ⊆ (labels i).toFinset := fun s hs =>
    List.mem_toFinset.mpr (mem_labels.mpr (h s (Finset.mem_range.mp hs)))
  simpa using (Finset.card_le_card hsub).trans (List.toFinset_card_le _)

private theorem range_eq {i : Instance} (h : WellFormed i) :
    Finset.range i.1 = (labels i).toFinset := by
  ext s
  rw [Finset.mem_range, List.mem_toFinset, mem_labels]
  exact ⟨h.2.1 s, fun ⟨G, hG, hs⟩ => (h.2.2 G hG).1 s hs⟩

-- The number of species is written in binary, so the test ranges over at most `|labels i|` species.
private theorem species_iff (i : Instance) : (∀ s < i.1, ∃ G ∈ i.2.1, s ∈ G.1) ↔
    i.1 ≤ (labels i).length ∧
      ∀ s ∈ List.range (labels i).length, s < i.1 → ∃ G ∈ i.2.1, s ∈ G.1 :=
  ⟨fun h => ⟨le_labels h, fun s _ => h s⟩,
    fun ⟨hl, h⟩ s hs => h s (List.mem_range.mpr (hs.trans_le hl)) hs⟩

/-! ### The verifier -/

private def Accept (i : Instance) (f : Family) : Prop :=
  WellFormed i ∧ IsBinaryHierarchy (labels i).toFinset (clusterFamily f) ∧
    (i.2.1.map (count f)).sum ≤ i.2.2

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

open Classical in
private theorem testAccept : PolyRaw fun z : Instance × Family => decide (Accept z.1 z.2) := by
  have himp (p q : Prop) [Decidable (p → q)] [Decidable p] [Decidable q] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  unfold Accept count
  simp only [WellFormed, species_iff, IsBinaryHierarchy, IsDuplication, species, geneClusters,
    clusterFamily, ← List.toFinset_range, List.mem_toFinset, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, exists_exists_and_eq_and, Finset.image_subset_iff]
  simp only [labels, Finset.one_lt_card, Finset.ssubset_def, Finset.Subset.antisymm_iff,
    Finset.subset_iff, Finset.disjoint_left, Finset.mem_union, Finset.mem_singleton,
    List.mem_toFinset, List.toFinset_nonempty_iff, ne_eq, forall_eq, or_imp, forall_and, himp,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or]
  fun_prop

private theorem length_labels_le (gs : List GeneTree) :
    (bitEncode (gs.map Prod.fst).flatten).length ≤ (bitEncode gs).length := by
  induction gs with
  | nil => exact le_rfl
  | cons G gs ih =>
    simp only [List.map_cons, List.flatten_cons, PolyRaw.encode_append, List.length_append,
      length_bitEncode_cons, length_bitEncode_prod]
    omega

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : GeneDuplicationSpeciesTreeFeasible i) : ∃ f : Family, Accept i f ∧
      (bitEncode f).length ≤ 2 * (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  classical
  obtain ⟨S, hS, hc⟩ := hf
  let row (C : Finset ℕ) : List ℕ := (labels i).filter (· ∈ C)
  have hrow C (hC : C ∈ S) : (row C).toFinset = C := by
    rw [List.toFinset_filter, ← range_eq hw]
    simpa [Finset.filter_mem_eq_inter] using (hS.2.1 C hC).2
  have he : clusterFamily (S.toList.map row) = S := by
    rw [clusterFamily, List.map_map, List.map_congr_left (g := id) (by simpa using hrow)]
    simp
  refine ⟨S.toList.map row, ⟨hw, by rwa [he, ← range_eq hw], ?_⟩, ?_⟩
  · rwa [List.map_congr_left fun G hG => count_eq _ (hw.2.2 G hG).2.1, he]
  · have hl : (bitEncode (labels i)).length ≤ (bitEncode i.2.1).length := length_labels_le i.2.1
    have hi := length_bitEncode_prod i
    have hi' := length_bitEncode_prod i.2
    refine (length_bitEncode_list_le (m := (bitEncode i).length) ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun C _ => (length_bitEncode_sublist List.filter_sublist).trans (by omega)
    · have hcard := Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.card_add_one hS
      have hn := le_labels hw.2.1
      have hn' := length_le_length_bitEncode (labels i)
      rw [Finset.card_range] at hcard
      rw [List.length_map, Finset.length_toList]
      omega

/-- **GENE DUPLICATION (species tree inference) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem geneDuplicationSpeciesTree_mem_NP :
    geneDuplicationSpeciesTreeDec ∈ Cslib.Complexity.NP := by
  classical
  have n := polyCanonical_nat
  have d := polyDecodable_nat
  have cf := polyCanonical_list (polyCanonical_list n)
  have df := polyDecodable_list (polyDecodable_list d)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ GeneDuplicationSpeciesTreeFeasible i)
    (polyCanonical_prod n (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod (polyCanonical_list n) cf)) n))
    (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod (polyDecodable_list d) df)) d)) cf df (fun x => ?_) testAccept
    (fun i f h => ?_) (2 * Polynomial.X * (2 * Polynomial.X + 1)) fun i ⟨hw, hf⟩ => ?_
  · cases hx : bitDecode (α := Instance) x <;> simp [geneDuplicationSpeciesTreeDec, hx]
  · obtain ⟨hw, hs, hc⟩ := of_decide_eq_true h
    rw [← range_eq hw] at hs
    rw [List.map_congr_left fun G hG => count_eq f (hw.2.2 G hG).2.1] at hc
    exact ⟨hw, _, hs, hc⟩
  · obtain ⟨f, ha, hl⟩ := complete hw hf
    exact ⟨f, decide_eq_true ha, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.GeneDuplicationSpeciesTree
