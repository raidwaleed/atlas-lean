/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# BICLIQUE EDGE COVER belongs to NP

Group the listed edges into at most `K` lists, allowing overlaps. A group generates a biclique
exactly when the left endpoint of each member and the right endpoint of each member form a
listed edge. This includes pairing a member with itself. Whenever a cover by at most `K`
bicliques exists, some grouping into at most `K` and at most `|E|` lists covers `E`, each list being
a sublist of `E` that generates a biclique.

The verifier runs on the decoded instance and the decoded groups, and also checks that the
instance is well formed. The groups that `short_cover` builds number at most `|E|`, and each has an
encoding no longer than that of `E`, so their encoding has length at most `2 * n ^ 2 + n`, where `n`
is the length of the encoding of the instance.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.BicliqueEdgeCover

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Groups := List (List (ℕ × ℕ))

private def Covers (i : BicliqueEdgeCoverInstance) (gs : Groups) : Prop :=
  gs.length ≤ i.2.2.2 ∧
  (∀ g ∈ gs, ∀ e ∈ g, ∀ f ∈ g, (e.1, f.2) ∈ i.2.2.1) ∧
  ∀ e ∈ i.2.2.1, ∃ g ∈ gs, e ∈ g

private def Check (i : BicliqueEdgeCoverInstance) (gs : Groups) : Prop :=
  WellFormed i ∧ Covers i gs

private instance instDecidableCheck (i : BicliqueEdgeCoverInstance) (gs : Groups) :
    Decidable (Check i gs) := by
  unfold Check WellFormed Covers
  infer_instance

private theorem feasible_of_covers {i : BicliqueEdgeCoverInstance} {gs : Groups}
    (hw : WellFormed i) (h : Covers i gs) : BicliqueEdgeCoverFeasible i := by
  obtain ⟨hk, hcross, hcover⟩ := h
  let sides := fun g : List (ℕ × ℕ) => (g.map Prod.fst, g.map Prod.snd)
  refine ⟨gs.map sides, by simpa using hk, ?_, fun e he => ?_⟩
  · intro p hp
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
    constructor
    · intro a ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      exact (hw.2 e (hcross g hg e he e he)).1
    · intro b hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact (hw.2 e (hcross g hg e he e he)).2
  · obtain ⟨g, hg, heg⟩ := hcover e he
    refine ⟨sides g, List.mem_map_of_mem hg, List.mem_map_of_mem heg, List.mem_map_of_mem heg, ?_⟩
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact hcross g hg x hx y hy

/-- Use singletons if the budget allows. Otherwise discard any proposed sides which do not
form a biclique, and list just the edges lying between the remaining pairs of sides. -/
private theorem short_cover {i : BicliqueEdgeCoverInstance} (h : BicliqueEdgeCoverFeasible i) :
    ∃ gs : Groups, Covers i gs ∧ gs.length ≤ i.2.2.1.length ∧
      ∀ g ∈ gs, g.Sublist i.2.2.1 := by
  classical
  obtain ⟨L, R, E, K⟩ := i
  obtain ⟨bs, hb, -, hc⟩ := h
  dsimp only [Covers] at hb hc ⊢
  by_cases hK : E.length ≤ K
  · refine ⟨E.map (fun e => [e]), ⟨by simpa, ?_, ?_⟩, by simp, ?_⟩
    · intro g hg
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
      simpa using he
    · exact fun e he => ⟨[e], List.mem_map_of_mem (f := fun e => [e]) he, by simp⟩
    · intro g hg
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
      exact List.singleton_sublist.mpr he
  let good := fun p : List ℕ × List ℕ => ∀ a ∈ p.1, ∀ b ∈ p.2, (a, b) ∈ E
  let group := fun p : List ℕ × List ℕ => E.filter fun e => decide (e.1 ∈ p.1 ∧ e.2 ∈ p.2)
  let valid := bs.filter fun p => decide (good p)
  have hlen : (valid.map group).length ≤ K := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans hb
  refine ⟨valid.map group, ⟨hlen, ?_, ?_⟩, hlen.trans (by omega), ?_⟩
  · intro g hg e he f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    have hv : good p := of_decide_eq_true (List.mem_filter.mp hp).2
    exact hv e.1 (of_decide_eq_true (List.mem_filter.mp he).2).1 f.2
      (of_decide_eq_true (List.mem_filter.mp hf).2).2
  · intro e he
    obtain ⟨p, hp, ha, hb', hv⟩ := hc e he
    have hp' : p ∈ valid := List.mem_filter.mpr ⟨hp, decide_eq_true hv⟩
    exact ⟨group p, List.mem_map_of_mem hp', List.mem_filter.mpr ⟨he, decide_eq_true ⟨ha, hb'⟩⟩⟩
  · intro g hg
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
    exact List.filter_sublist

private theorem length_groups {i : BicliqueEdgeCoverInstance} {gs : Groups}
    (hl : gs.length ≤ i.2.2.1.length) (hs : ∀ g ∈ gs, g.Sublist i.2.2.1) :
    (bitEncode gs).length ≤ 2 * (bitEncode i).length ^ 2 + (bitEncode i).length := by
  have hE : (bitEncode i.2.2.1).length ≤ (bitEncode i).length :=
    (PolyRaw.length_encode_fst_le _).trans
      ((PolyRaw.length_encode_snd_le _).trans (PolyRaw.length_encode_snd_le i))
  have h := PolyRaw.length_encode_list_le gs _ fun g hg =>
    (Cslib.Complexity.PolyTimeKit.length_bitEncode_sublist (hs g hg)).trans hE
  have hn := (hl.trans (PolyRaw.length_le_encode_list _)).trans hE
  nlinarith

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : BicliqueEdgeCoverInstance × Groups =>
    decide (Check q.1 q.2) := by
  simp only [Check, WellFormed, Covers, ← List.dedup_eq_self, Bool.decide_and,
    List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-- **BICLIQUE EDGE COVER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem bicliqueEdgeCover_mem_NP :
    bicliqueEdgeCoverDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (α := BicliqueEdgeCoverInstance) (β := Groups)
    (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod ce cn)))
    (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod de dn)))
    (polyCanonical_list ce) (polyDecodable_list de)
    (P := fun i => WellFormed i ∧ BicliqueEdgeCoverFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => ?_) (2 * Polynomial.X ^ 2 + Polynomial.X) fun i h => ?_
  · cases h : bitDecode (α := BicliqueEdgeCoverInstance) x <;> simp [bicliqueEdgeCoverDec, h]
  · obtain ⟨hw, hc⟩ := of_decide_eq_true h
    exact ⟨hw, feasible_of_covers hw hc⟩
  · obtain ⟨gs, hc, hl, hs⟩ := short_cover h.2
    exact ⟨gs, decide_eq_true ⟨h.1, hc⟩, by simpa using length_groups hl hs⟩

end MetaMathlibExt.Complexity.NPComplete.BicliqueEdgeCover
