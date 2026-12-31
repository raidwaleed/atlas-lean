/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MonochromaticCliqueFixedKDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTime.List
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MONOCHROMATIC K_k belongs to NP

Fix `k ≥ 4`. The certificate lists red edges, in either orientation. An input edge is red if the
certificate lists it and blue otherwise. The verifier checks that the input is well formed and
that neither color class contains a clique on `k` vertices. For a yes-instance, the input edges
that lie in the red subgraph form an accepted certificate whose encoding is no longer than that of
the instance.

The number of vertices is in binary, so we search only the endpoints of listed edges. Every
vertex of a clique of size at least two occurs there. For each color, the verifier runs through
all lists of `k` endpoints of edges of that color and tests each for pairwise adjacency. Since `k`
is fixed, there are only polynomially many such lists.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MonochromaticCliqueFixedK

open MetaMathlibExt BitstringEncoding
open MonochromaticTriangle (MonochromaticTriangleInstance Graph WellFormed)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_sublist)
open MetaMathlibExt.ComplexityTheory.PolyTime (mem_sections_replicate)

private abbrev Edges := List (ℕ × ℕ)

/-! ### Searching for a clique -/

private def adjacent (es : Edges) (u v : ℕ) : Bool :=
  !decide (u = v) && (decide ((u, v) ∈ es) || decide ((v, u) ∈ es))

-- No `k` endpoints of listed edges, in any order, are pairwise adjacent.
private def noClique (k : ℕ) (es : Edges) : Bool :=
  (List.replicate k (es.map Prod.fst ++ es.map Prod.snd)).sections.all fun t =>
    !decide (t.Pairwise fun u v => adjacent es u v = true)

private theorem adjacent_iff {n : ℕ} {es : Edges} {u v : Fin n} :
    adjacent es u v = true ↔ (edgeGraph n es).Adj u v := by
  simp [adjacent, edgeGraph, SimpleGraph.fromRel_adj, Fin.val_inj]

private theorem noClique_iff {n k : ℕ} {es : Edges} (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hk : 2 ≤ k) : noClique k es = true ↔ (edgeGraph n es).CliqueFree k := by
  simp only [noClique, List.all_eq_true, mem_sections_replicate, Bool.not_eq_true',
    decide_eq_false_iff_not, List.mem_append, List.mem_map]
  constructor
  · intro h t ht
    refine h (t.toList.map Fin.val) ⟨by simp [ht.card_eq], fun u hu => ?_⟩ ?_
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      rw [Finset.mem_toList] at ha
      obtain ⟨b, hb, hne⟩ := Finset.exists_mem_ne (show 1 < t.card by rw [ht.card_eq]; omega) a
      exact (ht.isClique ha hb hne.symm).2.imp (fun h => ⟨_, h, rfl⟩) fun h => ⟨_, h, rfl⟩
    · refine List.pairwise_map.mpr (t.nodup_toList.pairwise_of_forall_ne fun a ha b hb hne => ?_)
      exact adjacent_iff.mpr (ht.isClique (by simpa using ha) (by simpa using hb) hne)
  · rintro h t ⟨hl, ht⟩ hp
    lift t to List (Fin n) using fun u hu => by
      rcases ht u hu with ⟨e, h, rfl⟩ | ⟨e, h, rfl⟩
      exacts [(he e h).1, (he e h).2]
    simp only [List.pairwise_map, adjacent_iff] at hp
    have hn := hp.imp fun h => h.ne
    have : Std.Symm (edgeGraph n es).Adj := (edgeGraph n es).symm
    exact h t.toFinset ⟨(List.pairwise_iff_coe_toFinset_pairwise hn).mpr hp,
      by rw [List.toFinset_card_of_nodup hn, ← hl, List.length_map]⟩

/-! ### The two color classes -/

private def isRed (rs : Edges) (e : ℕ × ℕ) : Bool := decide (e ∈ rs) || decide (e.swap ∈ rs)

private def check (k : ℕ) (q : MonochromaticTriangleInstance × Edges) : Bool :=
  let _ : Decidable (WellFormed q.1) := by unfold WellFormed; infer_instance
  decide (WellFormed q.1) && noClique k (q.1.2.filter (isRed q.2)) &&
    noClique k (q.1.2.filter fun e => !isRed q.2 e)

private theorem check_iff {k n : ℕ} {es rs : Edges} (hk : 2 ≤ k) :
    check k ((n, es), rs) = true ↔ WellFormed (n, es) ∧
      (edgeGraph n es ⊓ edgeGraph n rs).CliqueFree k ∧
      (edgeGraph n es \ edgeGraph n rs).CliqueFree k := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun hw => ?_
  have hb (p : ℕ × ℕ → Bool) : ∀ e ∈ es.filter p, e.1 < n ∧ e.2 < n := fun e he =>
    (hw.2 e (List.mem_of_mem_filter he)).imp_right And.left
  rw [noClique_iff (hb _) hk, noClique_iff (hb _) hk]
  have h₁ : edgeGraph n (es.filter (isRed rs)) = edgeGraph n es ⊓ edgeGraph n rs := by
    ext u v
    simp [edgeGraph, isRed]
    tauto
  have h₂ : edgeGraph n (es.filter fun e => !isRed rs e) = edgeGraph n es \ edgeGraph n rs := by
    ext u v
    simp [edgeGraph, isRed]
    tauto
  rw [h₁, h₂]

private theorem sound {k : ℕ} (hk : 2 ≤ k) (i : MonochromaticTriangleInstance) (rs : Edges)
    (h : check k (i, rs) = true) : WellFormed i ∧ MonochromaticCliqueFeasible k i := by
  obtain ⟨hw, hr, hb⟩ := (check_iff hk).mp h
  exact ⟨hw, edgeGraph i.1 i.2 ⊓ edgeGraph i.1 rs, inf_le_left, hr, by
    rwa [Graph, sdiff_inf_self_left]⟩

-- Retain the input edges that lie in the red subgraph.
private theorem complete {k : ℕ} (hk : 2 ≤ k) (i : MonochromaticTriangleInstance)
    (h : WellFormed i ∧ MonochromaticCliqueFeasible k i) : ∃ rs, check k (i, rs) = true ∧
      (bitEncode rs).length ≤ (Polynomial.X : Polynomial ℕ).eval (bitEncode i).length := by
  classical
  obtain ⟨n, es⟩ := i
  obtain ⟨hw, H, hH, hr, hb⟩ := h
  let rs := es.filter fun e => ∃ a b : Fin n, a.val = e.1 ∧ b.val = e.2 ∧ H.Adj a b
  have he : edgeGraph n rs = H := by
    ext a b
    have := @hH a b
    simp [Graph, edgeGraph, rs, Fin.val_inj] at this ⊢
    grind [H.adj_comm]
  refine ⟨rs, (check_iff hk).mpr ⟨hw, ?_⟩, ?_⟩
  · change H ≤ edgeGraph n es at hH
    rw [he, inf_of_le_right hH]
    exact ⟨hr, hb⟩
  · have h : (bitEncode rs).length ≤ _ := length_bitEncode_sublist List.filter_sublist
    simp only [Polynomial.eval_X, length_bitEncode_prod]
    omega

/-! ### Membership in NP -/

private theorem polyNoClique (k : ℕ) : PolyRaw (noClique k) := by
  have hs : PolyRaw fun es : Edges =>
      (List.replicate k (es.map Prod.fst ++ es.map Prod.snd)).sections := by
    induction k with
    | zero => exact PolyRaw.const [[]]
    | succ k ih => simp only [List.replicate_succ, List.sections]; fun_prop
  refine PolyRaw.all_comp hs (PolyRaw.not_comp (PolyRaw.listPairwise PolyRaw.snd ?_))
  unfold adjacent
  fun_prop

private theorem polyCheck (k : ℕ) : PolyRaw (check k) := by
  have h := polyNoClique k
  unfold check isRed
  simp only [WellFormed, ← List.dedup_eq_self, ne_eq, Bool.decide_and, decide_not,
    List.decide_forall_mem, Prod.swap]
  fun_prop

/-- **MONOCHROMATIC K_k belongs to NP for every fixed `k ≥ 4`.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem monochromaticCliqueFixedK_mem_NP (k : ℕ) (_hk : 4 ≤ k) :
    monochromaticCliqueFixedKDec k ∈ Cslib.Complexity.NP := by
  have hk : 2 ≤ k := by omega
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list (polyCanonical_prod cn cn)
  have dl := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn cl) (polyDecodable_prod dn dl) cl dl
    (fun x => ?_) (polyCheck k) (sound hk) Polynomial.X (complete hk)
  cases h : bitDecode (α := MonochromaticTriangleInstance) x <;>
    simp [monochromaticCliqueFixedKDec, h]

end MetaMathlibExt.Complexity.NPComplete.MonochromaticCliqueFixedK
