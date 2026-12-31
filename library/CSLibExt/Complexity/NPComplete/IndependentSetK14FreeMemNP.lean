/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# INDEPENDENT SET on `K_1,4`-free graphs belongs to NP

The vertex count is binary. Rather than list an independent set, which could have exponentially
many isolated vertices, we list a vertex cover drawn from the endpoints of the edges. This list is
the whole certificate. The verifier accepts any list of natural numbers that contains an endpoint
of every edge and whose length plus `K` is at most the vertex count. It also checks that the edge
list describes a simple graph and that `K` is positive.

The absence of an induced star is checked, not promised, with the polynomial-time test
`GraphColoring.exists_isPolyTime_isIndContained` for a fixed pattern without isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK14Free

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)

-- Every vertex of the star has a neighbour, as the induced-subgraph test requires.
private theorem star_adj_exists (a : Fin 1 ⊕ Fin 4) :
    ∃ b, (completeBipartiteGraph (Fin 1) (Fin 4)).Adj a b := by
  cases a with
  | inl _ => exact ⟨.inr 0, by simp⟩
  | inr _ => exact ⟨.inl 0, by simp⟩

/-! ### A sparse cover certificate -/

private def covers (E : List (ℕ × ℕ)) (L : List ℕ) : Prop := ∀ p ∈ E, p.1 ∈ L ∨ p.2 ∈ L

-- Repetitions and out-of-range entries in a witness can only increase its length. Removing
-- the listed vertices therefore leaves at least K vertices, and hits on all edges suffice.
private theorem feasible_of_cover {n K : ℕ} {E : List (ℕ × ℕ)} {L : List ℕ} (hc : covers E L)
    (hk : K + L.length ≤ n) : TriangleFreeIndependentSetFeasible (n, E, K) := by
  let c := Finset.univ.filter fun v : Fin n => v.val ∈ L
  have hcard : c.card ≤ L.length := by
    refine le_trans (b := L.toFinset.card) ?_ (List.toFinset_card_le _)
    exact Finset.card_le_card_of_injOn Fin.val (fun v hv =>
      List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2) Fin.val_injective.injOn
  refine ⟨cᶜ, ?_, ?_⟩
  · change K ≤ (cᶜ).card
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  · intro a ha b hb _ hab
    have ha' : a.val ∉ L := fun h => Finset.mem_compl.mp ha (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h⟩)
    have hb' : b.val ∉ L := fun h => Finset.mem_compl.mp hb (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h⟩)
    rcases hab.2 with h | h
    · exact (hc _ h).elim ha' hb'
    · exact (hc _ h).elim hb' ha'

-- The cover: the endpoints of edges that lie outside the independent set.
private theorem short_cover {n K : ℕ} {E : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, E, K)) (hf : TriangleFreeIndependentSetFeasible (n, E, K)) :
    ∃ L : List ℕ, covers E L ∧ K + L.length ≤ n ∧ L.length ≤ 2 * E.length ∧ ∀ v ∈ L, v < n := by
  obtain ⟨s, hk, hs⟩ := hf
  change Finset (Fin n) at s
  change K ≤ s.card at hk
  let c := (E.map Prod.fst ++ E.map Prod.snd).toFinset ∩ (sᶜ).image Fin.val
  have hsub : c.card ≤ (sᶜ).card :=
    (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
  have hlen : c.card ≤ (E.map Prod.fst ++ E.map Prod.snd).length :=
    (Finset.card_le_card Finset.inter_subset_left).trans (List.toFinset_card_le _)
  refine ⟨c.toList, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, hne, -⟩ := hw.2 _ he
    by_cases h : (⟨u, hu⟩ : Fin n) ∈ s
    · have h' : (⟨v, hv⟩ : Fin n) ∉ s := fun hv' => hs h hv'
        (fun eq => hne (congrArg Fin.val eq)) ⟨fun eq => hne (congrArg Fin.val eq), Or.inl he⟩
      exact Or.inr (Finset.mem_toList.mpr (Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) he)),
          Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_compl.mpr h', rfl⟩⟩))
    · exact Or.inl (Finset.mem_toList.mpr (Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) he)),
          Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_compl.mpr h, rfl⟩⟩))
  · rw [Finset.length_toList]
    have h := Finset.card_add_card_compl s
    rw [Fintype.card_fin] at h
    omega
  · simpa [two_mul] using hlen
  · intro v hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_toList.mp hv)).2
    exact u.isLt

/-! ### The verifier on decoded values -/

-- The check on an instance and a list of numbers. The Boolean test `s` must be false on the
-- instance; the verifier takes the test for an induced star.
private def Check (s : TriangleFreeIndependentSetInstance → Bool)
    (i : TriangleFreeIndependentSetInstance) (L : List ℕ) : Prop :=
  GraphColoring.WellFormed i ∧ s i = false ∧ 0 < i.2.2 ∧ i.2.2 + L.length ≤ i.1 ∧ covers i.2.1 L

private instance instDecidableCheck (s : TriangleFreeIndependentSetInstance → Bool)
    (i : TriangleFreeIndependentSetInstance) (L : List ℕ) : Decidable (Check s i L) := by
  unfold Check GraphColoring.WellFormed covers
  infer_instance

private theorem polyCheck {s : TriangleFreeIndependentSetInstance → Bool} (hs : PolyRaw s) :
    PolyRaw fun q : TriangleFreeIndependentSetInstance × List ℕ => decide (Check s q.1 q.2) := by
  simp only [Check, GraphColoring.WellFormed, covers, ← List.dedup_eq_self, ne_eq, ← not_lt,
    Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem]
  fun_prop

/-- **INDEPENDENT SET on `K_1,4`-free graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem independentSetK14Free_mem_NP :
    independentSetK14FreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨t, ht, hstar⟩ := GraphColoring.exists_isPolyTime_isIndContained _ star_adj_exists
  let s (i : TriangleFreeIndependentSetInstance) := t (bitEncode i)
  have hs : PolyRaw s := ⟨fun x => [t x], polyBit ht, fun _ => rfl⟩
  have hS (i) (hw : GraphColoring.WellFormed i) : s i = false ↔
      ¬ (completeBipartiteGraph (Fin 1) (Fin 4)).IsIndContained (Graph i) :=
    Bool.eq_false_iff.trans (not_congr (hstar _ i (bitDecode_bitEncode i) hw))
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TriangleFreeIndependentSetFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) (polyCheck hs)
    (fun i L h => ?_) (Polynomial.X ^ 2) ?_
  · cases h : bitDecode (α := TriangleFreeIndependentSetInstance) x <;>
      simp [independentSetK14FreeDec, h]
  · obtain ⟨hw, hfree, hpos, hsum, hc⟩ := of_decide_eq_true h
    exact ⟨⟨hw, (hS i hw).mp hfree, hpos, (Nat.le_add_right _ _).trans hsum⟩,
      feasible_of_cover hc hsum⟩
  · rintro ⟨n, E, K⟩ ⟨⟨(hw : GraphColoring.WellFormed (n, E, K)), hfree, hpos, -⟩, hf⟩
    obtain ⟨L, hc, hsum, hlen, hv⟩ := short_cover hw hf
    refine ⟨L, decide_eq_true ⟨hw, (hS _ hw).mpr hfree, hpos, hsum, hc⟩, ?_⟩
    have hx : (bitEncode (n, E, K)).length =
        2 * n.size + 1 + (2 * (bitEncode E).length + 1 + K.size) := by simp [PolyRaw.encode_prod]
    have hE := PolyRaw.length_le_encode_list E
    rw [Polynomial.eval_pow, Polynomial.eval_X, sq]
    exact (list_nat_encode_length_le L n.size fun v h => Nat.size_le_size (hv v h).le).trans
      (Nat.mul_le_mul (by omega) (by omega))

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK14Free
