/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegreeDefs
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith

/-!
# PARTITION INTO CLIQUES with bounded maximum degree belongs to NP

The verifier checks that the decoded edge list describes a simple graph on `n` vertices and
that `0 < K ≤ n`. For each fixed `k : ℕ`, it checks the degree bound by counting only vertices
that occur as endpoints: in the list of edges and their reversals, each such vertex must appear
first at most `k` times. All other vertices have degree zero.

The binary vertex count `n` can be exponential in the input length. Instead of a label for each
vertex, the verifier asks for `n - K` pairs `(v, r)` assigning distinct vertices `v` to adjacent
representatives `r`. No representative is assigned away, and vertices assigned to the same
representative must be pairwise adjacent. The remaining `K` vertices represent the blocks,
including all singletons. Given a partition into at most `K` cliques, choose one representative
per nonempty block and retain just `n - K` assignments, splitting off any omitted vertices as
singletons. Each pair comes from an edge in one orientation, so a yes-instance has an accepted
assignment list of polynomial encoded length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegree

open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- Lists of ordered pairs of natural numbers used for edges and assignments to representatives. -/
public abbrev Pairs := List (ℕ × ℕ)

/-- Two natural numbers are linked by a list of ordered pairs if the list contains their
pair in at least one orientation. -/
public def linked (E : Pairs) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

/-- An assignment list `L` has distinct first entries, and each assignment links its first
entry to its second in `E`. No second entry occurs as a first entry, and distinct first entries
assigned to the same second entry are linked in `E`. -/
public def stars (E L : Pairs) : Prop :=
  (L.map Prod.fst).Nodup ∧ ∀ p ∈ L, linked E p.1 p.2 ∧ ∀ q ∈ L,
    p.2 ≠ q.1 ∧ (p.2 = q.2 → p.1 ≠ q.1 → linked E p.1 q.1)

private theorem endpoints {i : PartitionIntoCliquesInstance}
    (hw : PartitionIntoCliques.WellFormed i)
    {u v : ℕ} (h : linked i.2.1 u v) : u < i.1 ∧ v < i.1 ∧ u ≠ v := by
  rcases h with h | h
  · obtain ⟨a, b, c, -⟩ := hw.1.2 _ h
    exact ⟨a, b, c⟩
  · obtain ⟨a, b, c, -⟩ := hw.1.2 _ h
    exact ⟨b, a, Ne.symm c⟩

/-- For a well-formed PARTITION INTO CLIQUES instance with `n` vertices and bound `K`, if
`L` satisfies `stars` for the edge list and `K + L.length = n`, then the vertices can be
partitioned into at most `K` cliques. -/
public theorem feasible_of_stars {i : PartitionIntoCliquesInstance}
    (hw : PartitionIntoCliques.WellFormed i) {L : Pairs} (hs : stars i.2.1 L)
    (hlen : i.2.2 + L.length = i.1) : PartitionIntoCliquesFeasible i := by
  classical
  let D := (L.map Prod.fst).toFinset
  let R := Finset.range i.1 \ D
  have hD : D ⊆ Finset.range i.1 := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact Finset.mem_range.mpr (endpoints hw (hs.2 p hp).1).1
  have hR : Fintype.card R = i.2.2 := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hD, Finset.card_range,
      List.toFinset_card_of_nodup hs.1, List.length_map]
    omega
  have assign (v : Fin i.1) : ∃ r : R, v.val = r.val ∨ (v.val, r.val) ∈ L := by
    by_cases h : v.val ∈ D
    · obtain ⟨⟨a, b⟩, hp, ha⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      change a = v.val at ha
      subst a
      have hb : b ∉ D := by
        intro h'
        obtain ⟨q, hq, hqb⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
        exact (hs.2 _ hp).2 q hq |>.1 <| hqb.symm
      exact ⟨⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (endpoints hw
        (hs.2 _ hp).1).2.1, hb⟩⟩, Or.inr hp⟩
    · exact ⟨⟨v.val, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr v.isLt, h⟩⟩, Or.inl rfl⟩
  choose r hr using assign
  refine ⟨_, hR.le, fun v => Fintype.equivFin R (r v), ?_⟩
  intro j u hu v hv huv
  have he := (Fintype.equivFin R).injective (Eq.trans hu (Eq.symm hv))
  have h := hr u
  rw [he] at h
  refine ⟨huv, ?_⟩
  rcases h with h | h <;> rcases hr v with g | g
  · exact (huv (Fin.ext (h.trans g.symm))).elim
  · rw [← h] at g
    exact Or.symm (hs.2 _ g).1
  · rw [← g] at h
    exact (hs.2 _ h).1
  · exact ((hs.2 _ h).2 _ g).2 rfl (fun e => huv (Fin.ext e))

/-- For a well-formed PARTITION INTO CLIQUES instance with `n` vertices and bound `K`, a
partition into at most `K` cliques implies the existence of a list `L` satisfying `stars` for the
edge list and `K + L.length = n`. -/
public theorem stars_of_feasible {i : PartitionIntoCliquesInstance}
    (hw : PartitionIntoCliques.WellFormed i) (hf : PartitionIntoCliquesFeasible i) :
    ∃ L : Pairs, i.2.2 + L.length = i.1 ∧ stars i.2.1 L := by
  classical
  obtain ⟨m, hm, c, hc⟩ := hf
  have : Nonempty (Fin i.1) := ⟨⟨0, hw.2.1.trans_le hw.2.2⟩⟩
  let r := Function.invFun c
  have hr (u : Fin i.1) : c (r (c u)) = c u := Function.invFun_eq ⟨u, rfl⟩
  let R := Finset.univ.image r
  have hb : R.card ≤ m := Finset.card_image_le.trans (by simp)
  have hd : i.1 - i.2.2 ≤ (Finset.univ \ R).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨D, hD, hcard⟩ := Finset.exists_subset_card_eq hd
  have sep (u v : Fin i.1) (hv : v ∈ D) : r (c u) ≠ v := by
    intro e
    exact (Finset.mem_sdiff.mp (hD hv)).2 (Finset.mem_image.mpr ⟨c u, Finset.mem_univ _, e⟩)
  have adj (u v : Fin i.1) (h : c v = c u) (hne : u ≠ v) : linked i.2.1 u.val v.val :=
    (hc (c u) (show u ∈ {x | c x = c u} from rfl) (show v ∈ {x | c x = c u} from h) hne).2
  refine ⟨D.toList.map (fun u => (u.val, (r (c u)).val)), ?_, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList, hcard, Nat.add_sub_of_le hw.2.2]
  · rw [List.map_map]
    exact D.nodup_toList.map Fin.val_injective
  · simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    intro u hu
    refine ⟨adj u _ (hr u) (sep u u hu).symm, fun v hv => ⟨?_, ?_⟩⟩
    · exact fun e => sep u v hv (Fin.ext e)
    · intro e hne
      apply adj u v _ (fun he => hne (congrArg Fin.val he))
      rw [← hr v, ← Fin.ext e, hr]

/-! ### Degree as endpoint multiplicity -/

private def both (E : Pairs) := E ++ E.map Prod.swap

private theorem mem_both {E : Pairs} {u v : ℕ} : (u, v) ∈ both E ↔ linked E u v := by
  simp [both, linked]

open Classical in
private theorem degree_count {i : PartitionIntoCliquesInstance}
    (hw : PartitionIntoCliques.WellFormed i) (v : Fin i.1) :
    ((both i.2.1).map Prod.fst).count v.val = (Graph i).degree v := by
  classical
  have hn : (both i.2.1).Nodup := by
    refine List.nodup_append.mpr ⟨hw.1.1, hw.1.1.map Prod.swap_injective, ?_⟩
    intro e he p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rintro rfl
    exact (hw.1.2 q hq).2.2.2 he
  let A := (both i.2.1).filter fun p => p.1 == v.val
  have hA : (A.map Prod.snd).Nodup := by
    refine (hn.filter _).map_on fun p hp q hq e => Prod.ext ?_ e
    exact (beq_iff_eq.mp (List.mem_filter.mp hp).2).trans
      (beq_iff_eq.mp (List.mem_filter.mp hq).2).symm
  have he : (A.map Prod.snd).toFinset = ((Graph i).neighborFinset v).image Fin.val := by
    ext u
    simp only [A, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq,
      Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hp, ha⟩, hb⟩
      change a = v.val at ha
      change b = u at hb
      subst a b
      have h := mem_both.mp hp
      obtain ⟨-, hu, hne⟩ := endpoints hw h
      exact ⟨⟨u, hu⟩, ⟨fun e => hne (congrArg Fin.val e), h⟩, rfl⟩
    · rintro ⟨w, hw', rfl⟩
      exact ⟨(v.val, w.val), ⟨mem_both.mpr hw'.2, rfl⟩, rfl⟩
  rw [List.count, List.countP_map, List.countP_eq_length_filter]
  change A.length = _
  rw [← List.length_map (f := Prod.snd), ← List.toFinset_card_of_nodup hA, he,
    Finset.card_image_of_injective _ Fin.val_injective, SimpleGraph.card_neighborFinset_eq_degree]

private theorem degree_bound {i : PartitionIntoCliquesInstance}
    (hw : PartitionIntoCliques.WellFormed i) (k : ℕ) :
    (∀ a ∈ (both i.2.1).map Prod.fst, ((both i.2.1).map Prod.fst).count a ≤ k) ↔
      WellFormed k i := by
  constructor
  · refine fun h => ⟨hw, fun v => ?_⟩
    rw [← degree_count hw v]
    by_cases hv : v.val ∈ (both i.2.1).map Prod.fst
    · exact h _ hv
    · rw [List.count_eq_zero_of_not_mem hv]; exact Nat.zero_le _
  · intro h a ha
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := List.mem_map.mp ha
    let w : Fin i.1 := ⟨u, (endpoints hw (mem_both.mp hp)).1⟩
    exact (degree_count hw w).le.trans (h.2 w)

/-! ### Verification on decoded instances and assignment lists -/

private def check (k : ℕ) (z : PartitionIntoCliquesInstance × Pairs) : Bool :=
  let ends := (both z.1.2.1).map Prod.fst
  letI decGraph : Decidable (PartitionIntoCliques.WellFormed z.1) := by
    unfold PartitionIntoCliques.WellFormed
    infer_instance
  letI decStars : Decidable (stars z.1.2.1 z.2) := by unfold stars linked; infer_instance
  decide (PartitionIntoCliques.WellFormed z.1 ∧ (∀ a ∈ ends, ends.count a ≤ k) ∧
    z.1.2.2 + z.2.length = z.1.1 ∧ stars z.1.2.1 z.2)

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck (k : ℕ) : PolyRaw (check k) := by
  classical
  unfold check both Prod.swap
  -- Turn bounded quantifiers into list scans before rewriting the implications in `stars`.
  simp only [PartitionIntoCliques.WellFormed, stars, linked, ← List.dedup_eq_self,
    List.count_eq_length_filter, beq_eq_decide, ne_eq, ↓Bool.decide_and, ↓List.decide_forall_mem]
  simp only [imp_iff_not_or, Bool.decide_or, decide_not]
  fun_prop

/-! ### Length bound and membership -/

/-- If `x` decodes to a well-formed PARTITION INTO CLIQUES instance with `n` vertices and
bound `K`, and `L` satisfies `stars` for its edge list with `K + L.length = n`, the encoding of
`(L.length, L)` has length at most `16 * (x.length + 1) ^ 2`. -/
public theorem short {x : List Bool} {i : PartitionIntoCliquesInstance} (hx : bitDecode x = some i)
    (hw : PartitionIntoCliques.WellFormed i) {L : Pairs} (hs : stars i.2.1 L)
    (hlen : i.2.2 + L.length = i.1) :
    (bitEncode (L.length, L)).length ≤ 16 * (x.length + 1) ^ 2 := by
  have sub : L ⊆ both i.2.1 := fun p hp => mem_both.mpr (hs.2 p hp).1
  have hl := ((List.Nodup.of_map _ hs.1).subperm sub).length_le
  simp only [both, List.length_append, List.length_map] at hl
  have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : i.1.size ≤ x.length := by
    obtain ⟨n, E, K⟩ := i
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, (Option.some.inj hp : decodeNat p = n)] at h
    simp only [List.length_append, length_delimit]
    omega
  have hL := PolyRaw.length_encode_list_le L (3 * x.length + 1) fun p hp => by
    obtain ⟨hu, hv, -⟩ := endpoints hw (hs.2 p hp).1
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := Nat.size_le_size hu.le
    have := Nat.size_le_size hv.le
    omega
  have hd : L.length.size ≤ x.length := (Nat.size_le_size (by omega : L.length ≤ i.1)).trans hn
  change (delimit (encodeNat L.length) ++ bitEncode L).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  have hmul := Nat.mul_le_mul_right (2 * (3 * x.length + 1) + 1)
    (by omega : L.length ≤ 2 * x.length)
  nlinarith

/-- **PARTITION INTO CLIQUES on graphs of maximum degree at most `k` belongs to NP for every fixed
`k : ℕ`.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesMaxDegree_mem_NP (k : ℕ) :
    partitionIntoCliquesMaxDegreeDec k ∈ Cslib.Complexity.NP := by
  have canonPairs := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have decodePairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed k i ∧ PartitionIntoCliquesFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod canonPairs polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod decodePairs polyDecodable_nat))
    canonPairs decodePairs ?_ (polyCheck k) ?_
    (Polynomial.C 16 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := PartitionIntoCliquesInstance) x <;>
      simp [partitionIntoCliquesMaxDegreeDec, hx]
  · intro i L h
    simp only [check, decide_eq_true_eq] at h
    obtain ⟨hw, hk, he, hs⟩ := h
    exact ⟨(degree_bound hw k).mp hk, feasible_of_stars hw hs he⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨L, he, hs⟩ := stars_of_feasible hw.1 hf
    refine ⟨L, ?_, ?_⟩
    · simp only [check, decide_eq_true_eq]
      exact ⟨hw.1, (degree_bound hw.1 k).mpr hw, he, hs⟩
    · simpa using (PolyRaw.length_encode_snd_le (L.length, L)).trans
        (short (bitDecode_bitEncode i) hw.1 hs he)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegree
