/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolarDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.Linarith

/-!
# PARTITION INTO CLIQUES on monopolar graphs belongs to NP

The decoded check requires a simple edge list on `n` vertices (no loops or repetitions in
either orientation) and `0 < K ≤ n`. The proposed cluster side `B` must meet every edge, and
every two-step walk inside `B` with distinct endpoints must have a shortcut.

The certificate also supplies a count `d` and a list of assignments `(v, r)`. The check requires
`d` rows, `K + d = n` and distinct keys `v`. Each row joins adjacent vertices in range, no
representative `r` occurs as a key, and distinct keys assigned to the same `r` must be adjacent.

The sparse assignment argument follows `PartitionIntoCliquesMaxDegreeMemNP`. Given a partition
of a well-formed monopolar instance into at most `K` cliques, extend a set of representatives
to size `K` and assign only the remaining vertices. Each assigned vertex occurs on an edge,
so the construction need not list the isolated vertices, even when `n` is large in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolar

open MetaMathlibExt BitstringEncoding
open PartitionIntoCliques (PartitionIntoCliquesInstance WellFormed Graph
  PartitionIntoCliquesFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev linked (E : List (ℕ × ℕ)) (u v : ℕ) := (u, v) ∈ E ∨ (v, u) ∈ E

private def ClusterSide (E : List (ℕ × ℕ)) (B : List ℕ) : Prop :=
  (∀ e ∈ E, e.1 ∈ B ∨ e.2 ∈ B) ∧
    ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, linked E u v → linked E v w → u ≠ w → linked E u w

private theorem monopolar_of_side {i : PartitionIntoCliquesInstance} {B : List ℕ}
    (h : ClusterSide i.2.1 B) : IsMonopolar (Graph i) := by
  rw [isMonopolar_iff]
  let A : Set (Fin i.1) := {v | v.val ∉ B}
  refine ⟨A, ?_, ?_⟩
  · intro u hu v hv _ huv
    rcases huv.2 with e | e
    · exact (h.1 _ e).elim hu hv
    · exact (h.1 _ e).elim hv hu
  · have mem (v : ↥(Aᶜ)) : v.val.val ∈ B := not_not.mp v.property
    intro u w ne reach
    rw [SimpleGraph.reachable_iff_reflTransGen] at reach
    induction reach with
    | refl => exact (ne rfl).elim
    | @tail v w _ hvw ih =>
      by_cases e : u = v
      · exact e.symm ▸ hvw
      · have hn : u.val.val ≠ w.val.val := fun he => ne (Subtype.ext (Fin.ext he))
        exact ⟨fun he => ne (Subtype.ext he),
          h.2 _ (mem u) _ (mem v) _ (mem w) (ih e).2 hvw.2 hn⟩

private theorem short_side {i : PartitionIntoCliquesInstance}
    (hw : WellFormed i) (hm : IsMonopolar (Graph i)) :
    ∃ B, ClusterSide i.2.1 B ∧ (bitEncode B).length ≤ 2 * i.2.1.length * (2 * i.1.size + 1) := by
  classical
  obtain ⟨A, hi, hc⟩ := (isMonopolar_iff _).mp hm
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  let B := ends.filter fun a => decide (∃ v : ↥(Aᶜ), v.val.val = a)
  have mem (a : ℕ) : a ∈ B ↔ a ∈ ends ∧ ∃ v : ↥(Aᶜ), v.val.val = a := by simp [B]
  refine ⟨B, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨hu, hv, hne, -⟩ := hw.1.2 e he
    let u : Fin i.1 := ⟨e.1, hu⟩
    let v : Fin i.1 := ⟨e.2, hv⟩
    by_cases ha : u ∈ A
    · have hn : v ∉ A := fun hb => hi ha hb (fun h => hne (congrArg Fin.val h))
        ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
      exact Or.inr ((mem _).mpr ⟨List.mem_append_right _ (List.mem_map_of_mem he), ⟨v, hn⟩, rfl⟩)
    · exact Or.inl ((mem _).mpr ⟨List.mem_append_left _ (List.mem_map_of_mem he), ⟨u, ha⟩, rfl⟩)
  · intro a ha b hb c hd hab hbc hne
    obtain ⟨u, rfl⟩ := ((mem a).mp ha).2
    obtain ⟨v, rfl⟩ := ((mem b).mp hb).2
    obtain ⟨w, rfl⟩ := ((mem c).mp hd).2
    have reach (p q : ↥(Aᶜ)) (e : linked i.2.1 p.val q.val) :
        ((Graph i).induce Aᶜ).Reachable p q := by
      rcases eq_or_ne p q with rfl | h
      · exact .rfl
      · exact SimpleGraph.Adj.reachable ⟨fun he => h (Subtype.ext he), e⟩
    exact (hc u w (fun h => hne (congrArg (fun p : ↥(Aᶜ) => p.val.val) h))
      ((reach u v hab).trans (reach v w hbc))).2
  · refine (list_nat_encode_length_le B i.1.size ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro a ha
      obtain ⟨v, rfl⟩ := ((mem a).mp ha).2
      exact Nat.size_le_size v.val.isLt.le
    · simpa [ends, two_mul] using (show B.length ≤ ends.length from List.filter_sublist.length_le)

/-! ### The verifier on decoded data -/

private abbrev Certificate := List ℕ × ℕ × List (ℕ × ℕ)

private def Valid (i : PartitionIntoCliquesInstance) (w : Certificate) : Prop :=
  let L := w.2.2
  WellFormed i ∧ ClusterSide i.2.1 w.1 ∧ L.length = w.2.1 ∧ i.2.2 + w.2.1 = i.1 ∧
    (L.map Prod.fst).Nodup ∧ ∀ p ∈ L, p.1 < i.1 ∧ p.2 < i.1 ∧ p.2 ∉ L.map Prod.fst ∧
      linked i.2.1 p.1 p.2 ∧ ∀ q ∈ L, p.2 = q.2 → p.1 ≠ q.1 → linked i.2.1 p.1 q.1

private def check (z : PartitionIntoCliquesInstance × Certificate) : Bool :=
  letI decGraph : Decidable (WellFormed z.1) := by unfold WellFormed; infer_instance
  letI decLink (a b : ℕ) : Decidable (linked z.1.2.1 a b) := by unfold linked; infer_instance
  letI decSide : Decidable (ClusterSide z.1.2.1 z.2.1) := by unfold ClusterSide; infer_instance
  letI decValid : Decidable (Valid z.1 z.2) := by unfold Valid; infer_instance
  decide (Valid z.1 z.2)

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw check := by
  classical
  unfold check
  simp only [Valid, WellFormed, ClusterSide, linked, ← List.dedup_eq_self, ne_eq,
    ↓Bool.decide_and, ↓List.decide_forall_mem]
  simp only [imp_iff_not_or, Bool.decide_or, decide_not]
  fun_prop

private theorem sound (i : PartitionIntoCliquesInstance) (w : Certificate)
    (h : check (i, w) = true) :
    WellFormed i ∧ IsMonopolar (Graph i) ∧ PartitionIntoCliquesFeasible i := by
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨hw, hb, hd, hn, hkeys, rows⟩ := h
  let keys := w.2.2.map Prod.fst
  let R := Finset.range i.1 \ keys.toFinset
  have inRange : keys.toFinset ⊆ Finset.range i.1 := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact Finset.mem_range.mpr (rows p hp).1
  have card : Fintype.card R ≤ i.2.2 := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset inRange, Finset.card_range,
      List.toFinset_card_of_nodup hkeys, List.length_map, hd, ← hn, Nat.add_sub_cancel]
  have assign (u : Fin i.1) : ∃ r : R, u.val = r.val ∨ (u.val, r.val) ∈ w.2.2 := by
    by_cases hu : u.val ∈ keys
    · obtain ⟨p, hp, he⟩ := List.mem_map.mp hu
      obtain ⟨-, hlt, hout, -⟩ := rows p hp
      refine ⟨⟨p.2, by simp [R, keys, hlt, hout]⟩, .inr ?_⟩
      rwa [← he, Prod.mk.eta]
    · exact ⟨⟨u.val, by simp [R, u.isLt, hu]⟩, .inl rfl⟩
  choose r hr using assign
  refine ⟨hw, monopolar_of_side hb, _, card, fun u => Fintype.equivFin R (r u), ?_⟩
  intro j u hu v hv ne
  have eq := (Fintype.equivFin R).injective (Eq.trans hu (Eq.symm hv))
  have hv' := hr v
  rw [← eq] at hv'
  refine ⟨ne, ?_⟩
  change linked i.2.1 u v
  rcases hr u with a | a <;> rcases hv' with b | b
  · exact (ne (Fin.ext (a.trans b.symm))).elim
  · rw [a]; exact Or.symm (rows _ b).2.2.2.1
  · rw [b]; exact (rows _ a).2.2.2.1
  · exact (rows _ a).2.2.2.2 _ b rfl fun e => ne (Fin.ext e)

private theorem complete (i : PartitionIntoCliquesInstance)
    (hw : WellFormed i) (hm : IsMonopolar (Graph i)) (hf : PartitionIntoCliquesFeasible i) :
    ∃ w, check (i, w) = true ∧ (bitEncode w).length ≤ 24 * ((bitEncode i).length + 1) ^ 2 := by
  classical
  obtain ⟨B, hb, hB⟩ := short_side hw hm
  obtain ⟨k, hk, c, hc⟩ := hf
  have : Nonempty (Fin i.1) := ⟨⟨0, hw.2.1.trans_le hw.2.2⟩⟩
  let r := Function.invFun c
  have hcard : (Finset.univ.image r).card ≤ i.2.2 :=
    Finset.card_image_le.trans (by simpa using hk)
  obtain ⟨R, hR, -, hsize⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hcard
    (by simpa using hw.2.2)
  let L := Rᶜ.toList.map fun v => (v.val, (r (c v)).val)
  have rep (u : Fin i.1) : r (c u) ∈ R := hR (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have same (u : Fin i.1) : c (r (c u)) = c u := Function.invFun_eq ⟨u, rfl⟩
  have edge (u v : Fin i.1) (e : c v = c u) (ne : u ≠ v) : linked i.2.1 u v :=
    (hc (c u) (show u ∈ {x | c x = c u} from rfl) (show v ∈ {x | c x = c u} from e) ne).2
  have adj (u : Fin i.1) (hu : u ∉ R) := edge u _ (same u) (fun e => hu (e.symm ▸ rep u))
  have len : i.2.2 + L.length = i.1 := by
    simp [L, Finset.card_compl, hsize, Nat.add_sub_of_le hw.2.2]
  have fst : L.map Prod.fst = Rᶜ.toList.map Fin.val := List.map_map
  have keys : (L.map Prod.fst).Nodup := fst.symm ▸ Rᶜ.nodup_toList.map Fin.val_injective
  refine ⟨(B, L.length, L), ?_, ?_⟩
  · simp only [check, decide_eq_true_eq]
    refine ⟨hw, hb, rfl, len, keys, ?_⟩
    intro p hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    refine ⟨u.isLt, (r (c u)).isLt, ?_, adj u (by simpa using hu), ?_⟩
    · rw [fst]
      simpa [Fin.val_inj] using rep u
    · intro q hq
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hq
      intro e ne
      exact edge u v ((same v).symm.trans ((congrArg c (Fin.ext e).symm).trans (same u)))
        (fun he => ne (congrArg Fin.val he))
  · have sub : L.map Prod.fst ⊆ i.2.1.map Prod.fst ++ i.2.1.map Prod.snd := by
      intro a ha
      rw [fst] at ha
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      rcases adj u (by simpa using hu) with h | h
      · exact List.mem_append_left _ (List.mem_map_of_mem h)
      · exact List.mem_append_right _ (List.mem_map_of_mem h)
    have hl := (keys.subperm sub).length_le
    simp only [List.length_map, List.length_append] at hl
    have hs := PolyRaw.length_encode_list_le L (3 * i.1.size + 1) fun p hp => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
      simp only [BinaryNatEncoding.bitEncode_pair_nat_length]
      have := Nat.size_le_size u.isLt.le
      have := Nat.size_le_size (r (c u)).isLt.le
      omega
    let N := (bitEncode i).length
    have he : i.2.1.length ≤ N := (PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    have hn : i.1.size ≤ N := by
      simpa only [BinaryNatEncoding.length_bitEncode] using PolyRaw.length_encode_fst_le i
    have hd := (Nat.size_le_size (show L.length ≤ i.1 by omega)).trans hn
    have h₁ := hB.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ he) (by omega : _ ≤ 2 * N + 1))
    have h₂ := hs.trans (Nat.mul_le_mul (by omega : _ ≤ 2 * N) (by omega : _ ≤ 6 * N + 3))
    simp only [PolyRaw.length_encode_prod (B, L.length, L),
      PolyRaw.length_encode_prod (L.length, L), BinaryNatEncoding.length_bitEncode]
    linarith only [h₁, h₂, hd, Nat.zero_le N, Nat.zero_le (N ^ 2)]

/-- **PARTITION INTO CLIQUES on monopolar graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesMonopolar_mem_NP :
    partitionIntoCliquesMonopolarDec ∈ Cslib.Complexity.NP := by
  have cp := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have dp := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod cp polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dp polyDecodable_nat))
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_prod polyCanonical_nat cp))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod polyDecodable_nat dp))
    partitionIntoCliquesMonopolarDec_iff polyCheck sound
    (Polynomial.C 24 * (Polynomial.X + 1) ^ 2) ?_
  rintro i ⟨hw, hm, hf⟩
  simpa using complete i hw hm hf

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolar
