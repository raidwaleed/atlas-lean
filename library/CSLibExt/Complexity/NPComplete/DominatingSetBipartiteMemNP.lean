/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetBipartiteDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Sort

/-!
# DOMINATING SET on bipartite graphs belongs to NP

The binary vertex count `n` can be exponentially larger than the edge list. Instead of listing
all vertices of a dominating set, the certificate lists the vertices **omitted** from it, in
increasing order. Each must have an edge to a vertex outside the list, so there are at most
twice as many entries as edges. In particular, no isolated vertex needs to be listed.

The certificate also gives the set's size `m` and a two-colouring of the edge endpoints.
The verifier checks that the colours agree at repeated endpoints and that `m` plus the
number of omissions equals `n`, without enumerating `Fin n`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartite

open MetaMathlibExt BitstringEncoding
open DominatingSet (DominatingSetInstance DominatingSetFeasible Graph)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Describing a dominating set by its complement -/

private def Covered (es : List (ℕ × ℕ)) (ds : List ℕ) : Prop :=
  ∀ v ∈ ds, ∃ e ∈ es, (v = e.1 ∧ e.2 ∉ ds) ∨ (v = e.2 ∧ e.1 ∉ ds)

private theorem of_omissions {n k m : ℕ} {es : List (ℕ × ℕ)} {ds : List ℕ}
    (hw : DominatingSet.WellFormed (n, es, k)) (hm : m ≤ k) (hs : m + ds.length = n)
    (ho : ds.Pairwise (· < ·)) (hb : ∀ v ∈ ds, v < n) (hc : Covered es ds) :
    DominatingSetFeasible (n, es, k) := by
  let D := Finset.univ.filter fun v : Fin n => v.val ∈ ds
  have hD (v : Fin n) : v ∈ D ↔ v.val ∈ ds := by simp [D]
  have him : D.image Fin.val = ds.toFinset := by
    ext v
    rw [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hD u).mp hu
    · intro hv
      exact ⟨⟨v, hb v hv⟩, (hD _).mpr hv, rfl⟩
  refine ⟨Dᶜ, ?_, fun v => ?_⟩
  · have hcard := congrArg Finset.card him
    rw [Finset.card_image_of_injective _ Fin.val_injective,
      List.toFinset_card_of_nodup (ho.imp ne_of_lt)] at hcard
    change Dᶜ.card ≤ k
    rw [Finset.card_compl, Fintype.card_fin, hcard]
    omega
  · by_cases hv : v.val ∈ ds
    · right
      obtain ⟨⟨a, b⟩, he, h⟩ := hc v.val hv
      obtain ⟨ha, hb', -, -⟩ := hw.2 _ he
      rcases h with ⟨rfl, hout⟩ | ⟨rfl, hout⟩
      · refine ⟨⟨b, hb'⟩, Finset.mem_compl.mpr (mt (hD _).mp hout), ?_⟩
        exact ⟨fun h => hout (congrArg Fin.val h ▸ hv), Or.inr he⟩
      · refine ⟨⟨a, ha⟩, Finset.mem_compl.mpr (mt (hD _).mp hout), ?_⟩
        exact ⟨fun h => hout (congrArg Fin.val h ▸ hv), Or.inl he⟩
    · exact Or.inl (Finset.mem_compl.mpr (mt (hD _).mp hv))

private theorem omissions {n k : ℕ} {es : List (ℕ × ℕ)}
    (hf : DominatingSetFeasible (n, es, k)) :
    ∃ (m : ℕ) (ds : List ℕ), m ≤ k ∧ m + ds.length = n ∧ ds.Pairwise (· < ·) ∧
      (∀ v ∈ ds, v < n) ∧ Covered es ds ∧ ds.length ≤ 2 * es.length := by
  obtain ⟨S, hS, hd⟩ := hf
  let D := Sᶜ.image Fin.val
  let ds := D.sort (· ≤ ·)
  have hmem (v : Fin n) : v.val ∈ ds ↔ v ∉ S := by
    simp [ds, D, Fin.val_injective.eq_iff]
  have ho := D.sortedLT_sort.pairwise
  have hc : Covered es ds := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp ha)
    obtain ⟨u, hu, -, h⟩ := (hd v).resolve_left (Finset.mem_compl.mp hv)
    have hu' : u.val ∉ ds := fun h => (hmem u).mp h hu
    rcases h with h | h
    · exact ⟨_, h, Or.inr ⟨rfl, hu'⟩⟩
    · exact ⟨_, h, Or.inl ⟨rfl, hu'⟩⟩
  refine ⟨S.card, ds, hS, ?_, ho, ?_, hc, ?_⟩
  · have hl : S.card ≤ n := by simpa using S.card_le_univ
    simp only [ds, D, Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective,
      Finset.card_compl, Fintype.card_fin]
    omega
  · intro v hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hv)
    exact u.isLt
  · have hsub : ds ⊆ es.map Prod.fst ++ es.map Prod.snd := by
      intro v hv
      obtain ⟨e, he, h⟩ := hc v hv
      rw [List.mem_append]
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl (List.mem_map_of_mem he)
      · exact Or.inr (List.mem_map_of_mem he)
    simpa [two_mul, ds] using List.Nodup.length_le_of_subset (ho.imp ne_of_lt) hsub

/-! ### Checking the decoded certificate -/

private abbrev Certificate := List (ℕ × ℕ) × ℕ × List ℕ

private def endpoints (es : List (ℕ × ℕ)) : List ℕ := es.map Prod.fst ++ es.map Prod.snd

-- Read the zero colour class, assigning colour one also to isolated vertices.
private def colour (es cs : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  if (v, 0) ∈ (endpoints es).zip (endpoints cs) then 0 else 1

private def Check (i : DominatingSetInstance) (w : Certificate) : Prop :=
  let f := colour i.2.1 w.1
  DominatingSet.WellFormed i ∧ w.1 = i.2.1.map (fun e => (f e.1, f e.2)) ∧
    (∀ c ∈ w.1, c.1 ≠ c.2) ∧ 0 < i.2.2 ∧ w.2.1 ≤ i.2.2 ∧ w.2.1 + w.2.2.length = i.1 ∧
    w.2.2.Pairwise (· < ·) ∧ (∀ v ∈ w.2.2, v < i.1) ∧ Covered i.2.1 w.2.2

private instance instDecidableCheck (i : DominatingSetInstance) (w : Certificate) :
    Decidable (Check i w) := by
  unfold Check DominatingSet.WellFormed Covered
  infer_instance

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polynomial :
    PolyRaw (fun z : DominatingSetInstance × Certificate => decide (Check z.1 z.2)) := by
  have hord : PolyRaw (fun z : DominatingSetInstance × Certificate =>
      decide (z.2.2.2.Pairwise (· < ·))) := by
    simpa only [decide_eq_true_eq] using PolyRaw.listPairwise
      (h := fun z : DominatingSetInstance × Certificate => z.2.2.2)
      (R := fun _ x y => decide (x < y)) (by fun_prop) (by fun_prop)
  simp only [Check, DominatingSet.WellFormed, Covered, colour, endpoints, ← List.dedup_eq_self,
    ne_eq, List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or,
    decide_not]
  fun_prop

private theorem sound (i : DominatingSetInstance) (w : Certificate) (h : Check i w) :
    WellFormed i ∧ DominatingSetFeasible i := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨cs, m, ds⟩ := w
  obtain ⟨hw, heq, hcol, hpos, hm, hs, ho, hb, hc⟩ := h
  refine ⟨⟨hw, ?_, hpos⟩, of_omissions hw hm hs ho hb hc⟩
  let f := colour es cs
  have hdiff (e : ℕ × ℕ) (he : e ∈ es) : f e.1 ≠ f e.2 := by
    apply hcol (f e.1, f e.2)
    rw [heq]
    exact List.mem_map_of_mem he
  refine (SimpleGraph.colorable_iff_exists_bdd_nat_coloring 2).mpr
    ⟨SimpleGraph.Coloring.mk (fun v => f v.val) ?_, fun v => ?_⟩
  · rintro u v ⟨-, huv | hvu⟩
    · exact hdiff _ huv
    · exact (hdiff _ hvu).symm
  · change colour es cs v.val < 2
    unfold colour
    split <;> decide

private theorem complete {n k : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, k))
    (hf : DominatingSetFeasible (n, es, k)) :
    ∃ w : Certificate, Check (n, es, k) w ∧
      (bitEncode w).length ≤ 40 * ((bitEncode (n, es, k)).length + 1) ^ 2 := by
  obtain ⟨hw, ⟨C⟩, hpos⟩ := hw
  obtain ⟨m, ds, hm, hs, ho, hb, hc, hd⟩ := omissions hf
  let f (v : ℕ) := if h : v < n then (C ⟨v, h⟩).val else 0
  have hf2 (v : ℕ) : f v < 2 := by
    unfold f
    split
    · exact Fin.isLt _
    · decide
  let cs := es.map fun e => (f e.1, f e.2)
  refine ⟨(cs, m, ds), ⟨hw, ?_, ?_, hpos, hm, hs, ho, hb, hc⟩, ?_⟩
  · have hz : (endpoints es).zip (endpoints cs) = (endpoints es).map (fun v => (v, f v)) := by
      have he : endpoints cs = (endpoints es).map f := by
        simp [cs, endpoints, List.map_map, Function.comp_def]
      rw [he]
      simpa using (List.zip_map' (f := id) (g := f) (l := endpoints es))
    have hread (v : ℕ) (hv : v ∈ endpoints es) : f v = colour es cs v := by
      have := hf2 v
      simp [colour, hz, hv]
      split <;> omega
    apply List.map_congr_left
    intro e he
    exact Prod.ext (hread _ (List.mem_append_left _ (List.mem_map_of_mem he)))
      (hread _ (List.mem_append_right _ (List.mem_map_of_mem he)))
  · intro c hmem
    obtain ⟨⟨a, b⟩, he, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨ha, hb, hab, -⟩ := hw.2 _ he
    have hadj : (Graph (n, es, k)).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
      ⟨fun h => hab (congrArg Fin.val h), Or.inl he⟩
    change f a ≠ f b
    simpa [f, ha, hb] using Fin.val_injective.ne (C.valid hadj)
  · have hcs := PolyRaw.length_encode_list_le cs 4 fun c h => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
      rw [PolyRaw.length_encode_prod]
      have hlen (v : ℕ) : (bitEncode (f v)).length ≤ 1 :=
        PolyRaw.length_encode_nat_mono (show f v ≤ 1 from Nat.le_of_lt_succ (hf2 v))
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hlen e.1)) _) (hlen e.2)
    have hds := PolyRaw.length_encode_list_le ds (bitEncode n).length fun v hv =>
      PolyRaw.length_encode_nat_mono (hb v hv).le
    have hmn := PolyRaw.length_encode_nat_mono (show m ≤ n by omega)
    rw [show cs.length = es.length by simp [cs]] at hcs
    let L := (bitEncode (n, es, k)).length
    have ⟨hn, he⟩ : 2 * (bitEncode n).length + 1 ≤ L ∧ 2 * es.length ≤ L := by
      have := PolyRaw.length_le_encode_list es
      simp only [L, PolyRaw.length_encode_prod]
      omega
    have hd' := hds.trans (Nat.mul_le_mul (hd.trans he) hn)
    rw [show (L + 1) ^ 2 = L * L + 2 * L + 1 by ring]
    simp only [PolyRaw.length_encode_prod]
    omega

/-- **DOMINATING SET on bipartite graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem dominatingSetBipartite_mem_NP :
    dominatingSetBipartiteDec ∈ Cslib.Complexity.NP := by
  have pairs := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have pairs' := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ DominatingSetFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod pairs polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod pairs' polyDecodable_nat))
    (polyCanonical_prod pairs
      (polyCanonical_prod polyCanonical_nat (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod pairs'
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat)))
    ?_ polynomial (fun i w h => sound i w (of_decide_eq_true h))
    (Polynomial.C 40 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := DominatingSetInstance) x <;> simp [dominatingSetBipartiteDec, hx]
  · rintro ⟨n, es, k⟩ ⟨hw, hf⟩
    simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartite
