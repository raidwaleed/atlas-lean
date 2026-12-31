/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# INDEPENDENT DOMINATING SET on bipartite graphs belongs to NP

This module proves that INDEPENDENT DOMINATING SET on bipartite graphs belongs to
`Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetBipartite

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

-- Membership in the first list gives the colour. The second lists the vertices outside the
-- independent dominating set: isolated vertices must be in the set, so need not be listed.
private abbrev Witness := List ℕ × List ℕ

private def checks (z : IndependentDominatingSetInstance × Witness) : Bool :=
  let n := z.1.1
  let es := z.1.2.1
  let K := z.1.2.2
  let cs := z.2.1
  let ds := z.2.2
  decide (es.dedup = es) &&
    es.all (fun e => decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ es)) &&
    decide (0 < K) &&
    es.all (fun e => !decide (decide (e.1 ∈ cs) = decide (e.2 ∈ cs))) &&
    decide (ds.dedup = ds) && ds.all (fun d => decide (d < n)) &&
    !decide (K + ds.length < n) &&
    ds.all (fun d => es.any fun e =>
      decide (e.1 = d) && !decide (e.2 ∈ ds) || decide (e.2 = d) && !decide (e.1 ∈ ds)) &&
    es.all (fun e => decide (e.1 ∈ ds) || decide (e.2 ∈ ds))

private theorem polyChecks : PolyRaw checks := by
  unfold checks
  fun_prop

private theorem checks_iff (n : ℕ) (es : List (ℕ × ℕ)) (K : ℕ) (cs ds : List ℕ) :
    checks ((n, es, K), (cs, ds)) = true ↔
      (es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) ∧
      0 < K ∧ (∀ e ∈ es, decide (e.1 ∈ cs) ≠ decide (e.2 ∈ cs)) ∧
      ds.Nodup ∧ (∀ d ∈ ds, d < n) ∧ n ≤ K + ds.length ∧
      (∀ d ∈ ds, ∃ e ∈ es, (e.1 = d ∧ e.2 ∉ ds) ∨ (e.2 = d ∧ e.1 ∉ ds)) ∧
      ∀ e ∈ es, e.1 ∈ ds ∨ e.2 ∈ ds := by
  simp only [checks, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq, decide_eq_false_iff_not,
    List.dedup_eq_self, not_lt, and_assoc, ne_eq]

-- Count the vertices by identifying the listed values with the image of the complement.
private theorem card_add_length {n : ℕ} (S : Finset (Fin n)) {ds : List ℕ}
    (hnd : ds.Nodup) (hlt : ∀ d ∈ ds, d < n)
    (hout : ∀ v : Fin n, (v : ℕ) ∈ ds ↔ v ∉ S) : S.card + ds.length = n := by
  have he : Sᶜ.map Fin.valEmbedding = ds.toFinset := by
    ext x
    simp only [Finset.mem_map, Finset.mem_compl, Fin.valEmbedding_apply, List.mem_toFinset, ← hout]
    exact ⟨fun ⟨v, hv, hx⟩ => hx ▸ hv, fun hx => ⟨⟨x, hlt x hx⟩, hx, rfl⟩⟩
  rw [← List.toFinset_card_of_nodup hnd, ← he, Finset.card_map, Finset.card_add_card_compl,
    Fintype.card_fin]

private theorem sound (i : IndependentDominatingSetInstance) (c : Witness)
    (h : checks (i, c) = true) :
    DominatingSetBipartite.WellFormed i ∧ IndependentDominatingSetFeasible i := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨cs, ds⟩ := c
  obtain ⟨hwf, hK, hcol, hnd, hlt, hnK, hdom, hind⟩ := (checks_iff _ _ _ _ _).mp h
  have hadj := SimpleGraph.fromRel_adj fun u v : Fin n => ((u : ℕ), (v : ℕ)) ∈ es
  let col : (Graph (n, es, K)).Coloring Bool :=
    .mk (fun v => decide ((v : ℕ) ∈ cs)) fun {u v} huv =>
      ((hadj u v).mp huv).2.elim (fun he => hcol _ he) (fun he => (hcol _ he).symm)
  let S := Finset.univ.filter (fun v : Fin n => (v : ℕ) ∉ ds)
  have hout (v : Fin n) : (v : ℕ) ∈ ds ↔ v ∉ S := by simp [S]
  refine ⟨⟨hwf, ?_, hK⟩, S, ?_, ?_, ?_⟩
  · change (Graph (n, es, K)).Colorable 2
    simpa only [Fintype.card_bool] using col.colorable
  · exact Nat.le_of_add_le_add_right ((card_add_length S hnd hlt hout).le.trans hnK)
  · intro v
    by_cases hv : v ∈ S
    · exact Or.inl hv
    right
    obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hdom v ((hout v).mpr hv)
    · let u : Fin n := ⟨e.2, (hwf.2 e he).2.1⟩
      have hu : u ∈ S := by simpa [S, u] using h2
      exact ⟨u, hu, (hadj u v).mpr ⟨fun h => hv (h ▸ hu), Or.inr (by simpa [u, ← h1] using he)⟩⟩
    · let u : Fin n := ⟨e.1, (hwf.2 e he).1⟩
      have hu : u ∈ S := by simpa [S, u] using h2
      exact ⟨u, hu, (hadj u v).mpr ⟨fun h => hv (h ▸ hu), Or.inl (by simpa [u, ← h1] using he)⟩⟩
  · intro u hu v hv _ huv
    simp only [S, Finset.mem_filter] at hu hv
    obtain he | he := ((hadj u v).mp huv).2
    · exact (hind _ he).elim hu.2 hv.2
    · exact (hind _ he).elim hv.2 hu.2

private theorem exists_witness (i : IndependentDominatingSetInstance)
    (hw : DominatingSetBipartite.WellFormed i) (hf : IndependentDominatingSetFeasible i) :
    ∃ c : Witness, checks (i, c) = true ∧ (bitEncode c).length ≤ 2 * (bitEncode i).length := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨hwf, hbip, hK⟩ := hw
  obtain ⟨S, hS, hdom, hind⟩ := hf
  have hadj := SimpleGraph.fromRel_adj fun u v : Fin n => ((u : ℕ), (v : ℕ)) ∈ es
  let ends := es.flatMap fun e => [e.1, e.2]
  have hends (e : ℕ × ℕ) (he : e ∈ es) : e.1 ∈ ends ∧ e.2 ∈ ends :=
    ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩
  let col : (Graph (n, es, K)).Coloring Bool := hbip.toColoring (by simp)
  let cs := ends.filter fun d => if h : d < n then col ⟨d, h⟩ else false
  let ds := ends.dedup.filter fun d =>
    if h : d < n then decide ((⟨d, h⟩ : Fin n) ∉ S) else false
  have hnd : ds.Nodup := (List.nodup_dedup ends).filter _
  have hlt (d : ℕ) (hd : d ∈ ds) : d < n := by
    by_contra h
    simp [ds, h] at hd
  have hout (v : Fin n) : (v : ℕ) ∈ ds ↔ v ∉ S := by
    simp only [ds, List.mem_filter, List.mem_dedup, dite_eq_left v.isLt, decide_eq_true_eq]
    refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
    obtain ⟨u, -, huv⟩ := (hdom v).resolve_left hv
    obtain he | he := ((hadj u v).mp huv).2
    · exact (hends _ he).2
    · exact (hends _ he).1
  refine ⟨(cs, ds), (checks_iff _ _ _ _ _).mpr ⟨hwf, hK, ?_, hnd, hlt, ?_, ?_, ?_⟩, ?_⟩
  · have hc (v : Fin n) (hv : (v : ℕ) ∈ ends) : decide ((v : ℕ) ∈ cs) = col v := by
      simp [cs, hv, v.isLt]
    intro e he
    obtain ⟨ha, hb, hne, -⟩ := hwf.2 e he
    let u : Fin n := ⟨e.1, ha⟩
    let v : Fin n := ⟨e.2, hb⟩
    rw [hc u (hends e he).1, hc v (hends e he).2]
    exact col.valid ((hadj u v).mpr ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩)
  · exact (card_add_length S hnd hlt hout).symm.le.trans (Nat.add_le_add_right hS _)
  · intro d hd
    let v : Fin n := ⟨d, hlt d hd⟩
    obtain ⟨u, hu, huv⟩ := (hdom v).resolve_left ((hout v).mp hd)
    have hu' : (u : ℕ) ∉ ds := fun h => (hout u).mp h hu
    obtain he | he := ((hadj u v).mp huv).2
    · exact ⟨_, he, Or.inr ⟨rfl, hu'⟩⟩
    · exact ⟨_, he, Or.inl ⟨rfl, hu'⟩⟩
  · intro e he
    obtain ⟨ha, hb, hne, -⟩ := hwf.2 e he
    let u : Fin n := ⟨e.1, ha⟩
    let v : Fin n := ⟨e.2, hb⟩
    have huv : u ≠ v := fun h => hne (congrArg Fin.val h)
    by_cases hu : u ∈ S
    · exact Or.inr ((hout v).mpr fun hv => hind u hu v hv huv ((hadj u v).mpr ⟨huv, Or.inl he⟩))
    · exact Or.inl ((hout u).mpr hu)
  · -- Both lists we constructed are sublists of the edge endpoints.
    have hcs := length_bitEncode_sublist (show cs.Sublist ends from List.filter_sublist)
    have hds := length_bitEncode_sublist (show ds.Sublist ends from
      List.filter_sublist.trans (List.dedup_sublist ends))
    have hlen : (bitEncode ends).length ≤ (bitEncode es).length := by
      unfold ends
      clear * - es
      induction es with
      | nil => exact le_rfl
      | cons e es ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, length_bitEncode_cons,
          length_bitEncode_prod]
        omega
    simp only [length_bitEncode_prod]
    omega

/-- **INDEPENDENT DOMINATING SET on bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem independentDominatingSetBipartite_mem_NP :
    independentDominatingSetBipartiteDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => DominatingSetBipartite.WellFormed i ∧ IndependentDominatingSetFeasible i)
    (polyCanonical_prod hc (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc hc)) hc))
    (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd hd)) hd))
    (polyCanonical_prod (polyCanonical_list hc) (polyCanonical_list hc))
    (polyDecodable_prod (polyDecodable_list hd) (polyDecodable_list hd))
    ?_ polyChecks sound (Polynomial.C 2 * Polynomial.X) ?_
  · intro x
    cases h : bitDecode (α := IndependentDominatingSetInstance) x <;>
      simp [independentDominatingSetBipartiteDec, h]
  · rintro i ⟨hw, hf⟩
    simpa using exists_witness i hw hf

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetBipartite
