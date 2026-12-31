/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ShellabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Enum
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Order.Preorder.Finite

/-!
# SHELLABILITY belongs to NP

For each fixed `d ≥ 2`, the certificate lists one row for each distinct facet, in shelling
order. The verifier compares rows as sets of vertices and checks each facet against all its
predecessors.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Shellability

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared (IsFacet topCard)
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Face := Finset ℕ

/-! ### Facets and ridges -/

-- For the predecessor G of F, H witnesses a ridge of F containing F ∩ G.
private def Ridge (F G H : Face) : Prop := ∃ v ∈ F, v ∉ G ∧ F.erase v ⊆ H

private theorem pure_iff {d : ℕ} (hd : 2 ≤ d) {F : Face} (hF : F.card = d + 1)
    (L : List Face) : IsPureOfCard (intersectionComplex F L) d ↔
      L ≠ [] ∧ ∀ G ∈ L, ∃ H ∈ L, Ridge F G H := by
  rw [isPureOfCard_iff]
  let C := intersectionComplex F L
  have mem := mem_intersectionComplex F L
  constructor
  · rintro ⟨ht, hp⟩
    refine ⟨?_, fun G hG => ?_⟩
    · rintro rfl
      have he : intersectionComplex F [] = ∅ := by ext; simp [mem_intersectionComplex]
      simp [topCard, he] at ht
      omega
    have hm := (mem (F ∩ G)).mpr ⟨Finset.inter_subset_left, G, hG, Finset.inter_subset_right⟩
    obtain ⟨T, hsub, hT, hmax⟩ := C.exists_le_maximal hm
    have hc := hp T hT ⟨hT, fun U hU hTU => le_antisymm (hmax hU hTU) hTU⟩
    obtain ⟨hTF, H, hH, hTH⟩ := (mem T).mp hT
    obtain ⟨v, hv, he⟩ := Finset.ssubset_iff_exists_subset_erase.mp
      (show T ⊂ F from ⟨hTF, fun h => by have := Finset.card_le_card h; omega⟩)
    refine ⟨H, hH, v, hv, fun hvG => ?_, ?_⟩
    · exact (Finset.mem_erase.mp (he (hsub (Finset.mem_inter.mpr ⟨hv, hvG⟩)))).1 rfl
    · rwa [← Finset.eq_of_subset_of_card_le he (by simp [Finset.card_erase_of_mem hv, hF, hc])]
  · rintro ⟨hne, h⟩
    have extend (T : Face) (hT : T ∈ C) : ∃ U ∈ C, T ⊆ U ∧ U.card = d := by
      obtain ⟨hTF, G, hG, hTG⟩ := (mem T).mp hT
      obtain ⟨H, hH, v, hv, hvG, hu⟩ := h G hG
      refine ⟨F.erase v, (mem _).mpr ⟨Finset.erase_subset _ _, H, hH, hu⟩, ?_, ?_⟩
      · exact fun x hx => Finset.mem_erase.mpr ⟨fun e => hvG (e ▸ hTG hx), hTF hx⟩
      · rw [Finset.card_erase_of_mem hv, hF, Nat.add_sub_cancel]
    constructor
    · apply le_antisymm
      · apply Finset.sup_le
        intro T hT
        obtain ⟨U, _, hTU, hc⟩ := extend T hT
        exact (Finset.card_le_card hTU).trans_eq hc
      · obtain ⟨G, hG⟩ := List.exists_mem_of_ne_nil L hne
        obtain ⟨U, hU, _, hc⟩ := extend ∅ ((mem _).mpr ⟨Finset.empty_subset _, G, hG,
          Finset.empty_subset _⟩)
        exact hc.ge.trans (Finset.le_sup (f := Finset.card) hU)
    · intro T hT hmax
      obtain ⟨U, hU, hTU, hc⟩ := extend T hT
      rwa [← hmax.2 U hU hTU]

private def Ordered (l : List Face) : Prop :=
  ∀ j k : Fin l.length, k.val < j.val → ∃ r : Fin l.length, r.val < j.val ∧ Ridge l[j] l[k] l[r]

private theorem ordered_iff {d : ℕ} (hd : 2 ≤ d) {l : List Face}
    (hc : ∀ F ∈ l, F.card = d + 1) : Ordered l ↔ l.Nodup ∧
      ∀ j : Fin l.length, 0 < j.val → IsPureOfCard (intersectionComplex l[j] (l.take j)) d := by
  have mem (j : Fin l.length) (G : Face) : G ∈ l.take j.val ↔
      ∃ k : Fin l.length, k.val < j.val ∧ l[k] = G := by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [List.length_take] at hk
      exact ⟨⟨k, (lt_min_iff.mp hk).2⟩, (lt_min_iff.mp hk).1, (List.getElem_take ..).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k.val, by simp [hk], List.getElem_take ..⟩
  constructor
  · intro h
    constructor
    · rw [List.Nodup, List.pairwise_iff_getElem]
      intro k j hk hj hkj e
      obtain ⟨r, _, v, hv, hn, _⟩ := h ⟨j, hj⟩ ⟨k, hk⟩ hkj
      exact hn (show v ∈ l[k] from e.symm ▸ (show v ∈ l[j] from hv))
    · intro j hj
      apply (pure_iff hd (hc _ (List.getElem_mem j.isLt)) _).mpr
      refine ⟨List.ne_nil_of_mem ((mem j _).mpr ⟨⟨0, by omega⟩, hj, rfl⟩), fun G hG => ?_⟩
      obtain ⟨k, hk, rfl⟩ := (mem j G).mp hG
      obtain ⟨r, hr, hR⟩ := h j k hk
      exact ⟨_, (mem j _).mpr ⟨r, hr, rfl⟩, hR⟩
  · rintro ⟨_, hp⟩ j k hk
    have h := (pure_iff hd (hc _ (List.getElem_mem j.isLt)) _).mp (hp j (by omega))
    obtain ⟨H, hH, hR⟩ := h.2 _ ((mem j _).mpr ⟨k, hk, rfl⟩)
    obtain ⟨r, hr, rfl⟩ := (mem j H).mp hH
    exact ⟨r, hr, hR⟩

/-! ### Comparing the input and the certificate -/

private def covered (i s : ShellabilityInstance) : Bool :=
  i.all fun a => s.any fun b =>
    (b.all fun v => decide (v ∈ a)) && a.all fun v => decide (v ∈ b)

private theorem covered_spec (i s : ShellabilityInstance) :
    covered i s = true ↔ i.map List.toFinset ⊆ s.map List.toFinset := by
  simp only [covered, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.subset_def, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  simp only [Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset]

private def ridgeTest (a b c : List ℕ) : Bool :=
  a.any fun v => !decide (v ∈ b) && a.all fun x => decide (x = v) || decide (x ∈ c)

private theorem ridgeTest_spec (a b c : List ℕ) :
    ridgeTest a b c = true ↔ Ridge a.toFinset b.toFinset c.toFinset := by
  simp only [ridgeTest, Ridge, List.any_eq_true, List.all_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.or_eq_true, decide_eq_false_iff_not, decide_eq_true_eq,
    Finset.subset_iff, Finset.mem_erase, List.mem_toFinset]
  grind

/-! ### Quantifying over positions in the shelling order -/

private def orderedTest (s : ShellabilityInstance) : Bool :=
  s.zipIdx.all fun j => s.zipIdx.all fun k => !decide (k.2 < j.2) ||
    s.zipIdx.any fun r => decide (r.2 < j.2) && ridgeTest j.1 k.1 r.1

private theorem orderedTest_spec (s : ShellabilityInstance) :
    orderedTest s = true ↔ Ordered (s.map List.toFinset) := by
  simp only [orderedTest, List.all_eq_true, List.any_eq_true, List.forall_mem_zipIdx',
    List.exists_mem_zipIdx', Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or, ridgeTest_spec,
    Ordered, Fin.forall_iff, Fin.exists_iff, List.length_map, Fin.getElem_fin, List.getElem_map]

private def verify (d : ℕ) (q : ShellabilityInstance × ShellabilityInstance) : Bool :=
  !q.1.isEmpty && (q.1.all fun a => decide (a.dedup = a) && decide (a.length = d + 1)) &&
    covered q.1 q.2 && covered q.2 q.1 && orderedTest q.2

private theorem polyVerify (d : ℕ) : PolyRaw (verify d) := by
  unfold verify covered orderedTest ridgeTest
  fun_prop

private theorem verify_spec (d : ℕ) (i s : ShellabilityInstance) : verify d (i, s) = true ↔
    ((WellFormed d i ∧ i.map List.toFinset ⊆ s.map List.toFinset) ∧
      s.map List.toFinset ⊆ i.map List.toFinset) ∧ Ordered (s.map List.toFinset) := by
  simp only [verify, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq, List.dedup_eq_self, wellFormed_iff, covered_spec,
    orderedTest_spec]

/-! ### Certificate size and correctness -/

private theorem representatives {i : ShellabilityInstance} {l : List Face}
    (h : l ⊆ i.map List.toFinset) :
    ∃ s : ShellabilityInstance, s ⊆ i ∧ s.map List.toFinset = l := by
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons F l ih =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (h List.mem_cons_self)
    obtain ⟨s, hs, rfl⟩ := ih (fun _ hg => h (List.mem_cons_of_mem _ hg))
    exact ⟨a :: s, List.cons_subset.mpr ⟨ha, hs⟩, rfl⟩

/-- **SHELLABILITY belongs to NP for pure `d`-dimensional complexes, for every fixed `d ≥ 2`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem shellability_mem_NP (d : ℕ) (hd : 2 ≤ d) :
    shellabilityDec d ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hdec := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw hc hdec hc hdec (P := fun i => WellFormed d i ∧ ShellabilityFeasible d i)
    (shellabilityDec_eq_true d) (polyVerify d) ?_ Polynomial.X ?_
  · intro i s hv
    obtain ⟨⟨⟨hi, his⟩, hsi⟩, ho⟩ := (verify_spec d i s).mp hv
    obtain ⟨hn, hp⟩ := (ordered_iff hd (fun _ h => listed_card hi (hsi h))).mp ho
    rw [shellabilityFeasible_iff]
    exact ⟨hi, s.map List.toFinset, hn, fun F hF => (facet_iff hi F).mpr (hsi hF),
      fun F _ h => his ((facet_iff hi F).mp h), hp⟩
  · rintro i ⟨hi, hl⟩
    obtain ⟨l, hn, hf, hall, hp⟩ := (shellabilityFeasible_iff d i).mp hl
    have hli : l ⊆ i.map List.toFinset := fun F hF => (facet_iff hi F).mp (hf F hF)
    obtain ⟨s, hs, rfl⟩ := representatives hli
    refine ⟨s, (verify_spec d i s).mpr
      ⟨⟨⟨hi, ?_⟩, hli⟩, (ordered_iff hd (fun _ h => listed_card hi (hli h))).mpr ⟨hn, hp⟩⟩, ?_⟩
    · intro F hF
      have h := (facet_iff hi F).mpr hF
      exact hall F h.1 h
    · -- The chosen rows form a sublist of a permutation of the input rows.
      obtain ⟨t, ht, hst⟩ := List.subperm_iff.mp ((hn.of_map _).subperm hs)
      rw [Polynomial.eval_X, PolyRaw.encode_list s, PolyRaw.encode_list i]
      exact ((hst.map bitEncode).map delimit).flatten.length_le.trans_eq
        ((ht.map bitEncode).map delimit).flatten.length_eq

end MetaMathlibExt.Complexity.NPComplete.Shellability
