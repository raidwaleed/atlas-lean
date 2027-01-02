/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EmbeddingDimensionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.OfFn

/-!
# EMBEDDING DIMENSION belongs to NP

The verifier never enumerates a binary bound `K`. When `K ≥ n`, every graph on `Fin n`
embeds: coordinate `u` distinguishes vertex `u` from all others and separates it from its
non-neighbors. Otherwise the certificate lists one ternary word of length `K` per vertex, in
vertex order. Comparing every pair of words tests injectivity and both directions of adjacency.

The verifier also tests directly that the instance is well formed: the vertex count is written in
unary, the edge list is simple, and `K` is positive. It works on decoded values; the theorem
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` reads them from the bit strings, including
noncanonical ones.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EmbeddingDimension

open MetaMathlibExt BitstringEncoding
open NesetrilRodlDimension (NesetrilRodlDimensionInstance Graph)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private theorem host_iff {K : ℕ} {f g : Fin K → Fin 3} :
    (Host K).Adj f g ↔ f ≠ g ∧ ∀ k, (f k : ℕ) ≤ g k + 1 ∧ (g k : ℕ) ≤ f k + 1 := by
  rw [Host, SimpleGraph.fromRel_adj]
  exact and_congr_right fun _ => ⟨fun h k => h.elim (· k) (fun t => (t k).symm), Or.inl⟩

/-- A coordinate for each vertex suffices, even with isolated vertices. -/
private theorem feasible_of_le (i : NesetrilRodlDimensionInstance) (h : i.1.length ≤ i.2.2) :
    EmbeddingDimensionFeasible i := by
  classical
  let f : Fin i.1.length → Fin i.2.2 → Fin 3 := fun u k =>
    if hk : k.val < i.1.length then
      if u = ⟨k, hk⟩ then 0 else if (Graph i).Adj u ⟨k, hk⟩ then 1 else 2
    else 0
  have at_u (u v : Fin i.1.length) : f v (u.castLE h) =
      if v = u then 0 else if (Graph i).Adj v u then 1 else 2 := by simp [f]
  have hinj : Function.Injective f := by
    intro u v he
    by_contra huv
    have ht := congrFun he (u.castLE h)
    rw [at_u, at_u, ite_eq_left rfl, ite_eq_right (Ne.symm huv)] at ht
    split at ht <;> contradiction
  refine ⟨⟨⟨f, hinj⟩, fun {u v} => ?_⟩⟩
  change (Host _).Adj (f u) (f v) ↔ _
  rw [host_iff]
  constructor
  · rintro ⟨hne, hc⟩
    have huv := hinj.ne_iff.mp hne
    by_contra ha
    have hv := (hc (v.castLE h)).1
    rw [at_u, at_u, ite_eq_right huv, ite_eq_right ha, ite_eq_left rfl] at hv
    exact absurd hv (by decide)
  · intro ha
    refine ⟨hinj.ne ha.ne, fun k => ?_⟩
    by_cases hk : k.val < i.1.length
    · let w : Fin i.1.length := ⟨k, hk⟩
      change (f u (w.castLE h) : ℕ) ≤ f v (w.castLE h) + 1 ∧
        (f v (w.castLE h) : ℕ) ≤ f u (w.castLE h) + 1
      rw [at_u, at_u]
      by_cases hu : u = w
      · rw [← hu, ite_eq_left rfl, ite_eq_right ha.ne.symm, ite_eq_left ha.symm]; decide
      by_cases hv : v = w
      · rw [← hv, ite_eq_right ha.ne, ite_eq_left ha, ite_eq_left rfl]; decide
      rw [ite_eq_right hu, ite_eq_right hv]
      split <;> split <;> decide
    · simp [f, hk]

-- The entry at position `u` is the word of vertex `u`.
private abbrev Certificate := List (List ℕ)

private def digits {K : ℕ} (f : Fin K → Fin 3) : List ℕ := List.ofFn fun k => (f k).val

-- The condition on the words `a` and `b` of the vertices `u` and `v`. The coordinate `k` ranges
-- over the positions below the unary `n`, not below the binary `K`; a missing digit counts as `0`.
private def PairOk (n : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) (a b : List ℕ) : Prop :=
  u = v ∨ a ≠ b ∧
    ((∀ k ∈ List.range n, a.getD k 0 ≤ b.getD k 0 + 1 ∧ b.getD k 0 ≤ a.getD k 0 + 1) ↔
      (u, v) ∈ E ∨ (v, u) ∈ E)

-- For `K ≥ n` the certificate is not read. Otherwise only its first `n` words are.
private def Check (i : NesetrilRodlDimensionInstance) (c : Certificate) : Prop :=
  WellFormed i ∧ (i.1.length ≤ i.2.2 ∨ ∀ u ∈ List.range i.1.length,
    (c.getD u []).length = i.2.2 ∧ (∀ x ∈ c.getD u [], x < 3) ∧
      ∀ v ∈ List.range i.1.length, PairOk i.1.length i.2.1 u v (c.getD u []) (c.getD v []))

private instance instDecidableCheck (i : NesetrilRodlDimensionInstance) (c : Certificate) :
    Decidable (Check i c) := by
  unfold Check WellFormed PairOk
  infer_instance

private theorem pairOk_iff {i : NesetrilRodlDimensionInstance} (hK : i.2.2 < i.1.length)
    {u v : Fin i.1.length} {f g : Fin i.2.2 → Fin 3} :
    PairOk i.1.length i.2.1 u v (digits f) (digits g) ↔
      u = v ∨ f ≠ g ∧ ((Host i.2.2).Adj f g ↔ (Graph i).Adj u v) := by
  have he : digits f = digits g ↔ f = g := by
    simp only [digits, List.ofFn_inj, funext_iff, Fin.val_inj]
  have hc : (∀ k ∈ List.range i.1.length, (digits f).getD k 0 ≤ (digits g).getD k 0 + 1 ∧
      (digits g).getD k 0 ≤ (digits f).getD k 0 + 1) ↔
        ∀ k, (f k : ℕ) ≤ g k + 1 ∧ (g k : ℕ) ≤ f k + 1 := by
    refine ⟨fun h k => ?_, fun h k _ => ?_⟩
    · simpa [digits] using h k (List.mem_range.mpr (k.2.trans hK))
    · by_cases hk : k < i.2.2
      · simpa [digits, hk] using h ⟨k, hk⟩
      · simp [digits, hk]
  simp only [PairOk, Fin.val_inj, ne_eq, he, hc, host_iff, Graph, Cslib.Complexity.Karp.edgeGraph,
    SimpleGraph.fromRel_adj]
  by_cases huv : u = v <;> by_cases hfg : f = g <;> simp [huv, hfg]

private theorem sound {i : NesetrilRodlDimensionInstance} {c : Certificate} (h : Check i c) :
    WellFormed i ∧ EmbeddingDimensionFeasible i := by
  refine ⟨h.1, (le_or_gt i.1.length i.2.2).elim (feasible_of_le i) fun hK => ?_⟩
  have hr := h.2.resolve_left hK.not_ge
  have covers (u : Fin i.1.length) : ∃ f : Fin i.2.2 → Fin 3, digits f = c.getD u [] := by
    obtain ⟨hl, ht, -⟩ := hr u (List.mem_range.mpr u.2)
    exact ⟨fun k => ⟨(c.getD u [])[k], ht _ (List.getElem_mem _)⟩,
      List.ext_getElem (by rw [digits, List.length_ofFn, hl]) (by simp [digits])⟩
  choose f hf using covers
  have good (u v : Fin i.1.length) := (pairOk_iff hK).mp (hf u ▸ hf v ▸
    (hr u (List.mem_range.mpr u.2)).2.2 v (List.mem_range.mpr v.2))
  refine ⟨⟨⟨f, fun u v he => (good u v).elim id fun h => absurd he h.1⟩, fun {u v} => ?_⟩⟩
  rcases good u v with rfl | h
  · simp
  · exact h.2

private theorem complete {i : NesetrilRodlDimensionInstance} (hw : WellFormed i)
    (hf : EmbeddingDimensionFeasible i) :
    ∃ c, Check i c ∧ (bitEncode c).length ≤ 11 * (bitEncode i).length ^ 2 := by
  obtain hK | hK := le_or_gt i.1.length i.2.2
  · exact ⟨[], ⟨hw, .inl hK⟩, Nat.zero_le _⟩
  obtain ⟨f⟩ := hf
  let c : Certificate := List.ofFn fun u => digits (f u)
  have hc (u : Fin i.1.length) : c.getD u [] = digits (f u) := by simp [c]
  refine ⟨c, ⟨hw, .inr fun u hu => ?_⟩, ?_⟩
  · lift u to Fin i.1.length using List.mem_range.mp hu
    refine ⟨by rw [hc, digits, List.length_ofFn], fun x hx => ?_, fun v hv => ?_⟩
    · rw [hc] at hx
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
      exact (f u k).2
    · lift v to Fin i.1.length using List.mem_range.mp hv
      rw [hc, hc, pairOk_iff hK]
      exact or_iff_not_imp_left.mpr fun h => ⟨f.injective.ne h, f.map_rel_iff⟩
  · have hrow : ∀ a ∈ c, (bitEncode a).length ≤ 5 * i.1.length := fun a ha => by
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp ha
      have hd := list_nat_encode_length_le (digits (f u)) 2 fun x hx => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
        exact Nat.size_le.mpr ((f u k).2.trans (by decide))
      rw [digits, List.length_ofFn] at hd
      rw [digits]
      omega
    have h := PolyRaw.length_encode_list_le c _ hrow
    have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    rw [show c.length = i.1.length from List.length_ofFn] at h
    nlinarith

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : NesetrilRodlDimensionInstance × Certificate =>
    decide (Check q.1 q.2) := by
  simp only [Check, WellFormed, PairOk, ← List.dedup_eq_self, ← List.all_eq_true, ne_eq,
    Bool.decide_and, Bool.decide_or, decide_not, Bool.decide_iff_dist, beq_eq_decide,
    List.decide_forall_mem]
  fun_prop

/-- **EMBEDDING DIMENSION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem embeddingDimension_mem_NP :
    embeddingDimensionDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := NesetrilRodlDimensionInstance) (β := Certificate)
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ EmbeddingDimensionFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (11 * Polynomial.X ^ 2) fun i h => ?_
  · cases h : bitDecode (α := NesetrilRodlDimensionInstance) x <;> simp [embeddingDimensionDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.EmbeddingDimension
