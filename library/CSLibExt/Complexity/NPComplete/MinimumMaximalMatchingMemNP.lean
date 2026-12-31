/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MINIMUM MAXIMAL MATCHING belongs to NP

A certificate for an instance `(n, E, K)` is a list `D` of pairs. The check `check i D` asks that
`D` has at most `K` entries, that every entry of `D` is an entry of `E`, that two entries of `D`
that meet (an entry of one equals an entry of the other) are equal, and that every entry of `E`
meets some entry of `D`. The verifier also checks `WellFormed i` directly: `0 < K ≤ |E|`, no
repeated entry in `E`, and `u, v < n`, `u ≠ v` and `(v, u) ∉ E` for every entry `(u, v)` of `E`.

* `check_sound`, `exists_check`: on a well-formed instance, a passing certificate gives a maximal
  matching with at most `K` edges (the edges joining the two entries of each pair of `D`), and a
  maximal matching with at most `K` edges gives a passing certificate that is a sublist of `E`
  (the entries of `E` whose endpoints the matching joins).
* `minimumMaximalMatching_mem_NP` applies `mem_NP_of_polyRaw` to these checks on decoded values.
  The sublist constructed by `exists_check` has a canonical encoding no longer than that of `E`
  by `length_bitEncode_sublist`, hence no longer than the canonical encoding of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatching

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_sublist)

/-! ### The check on decoded instances -/

/-- Two pairs meet: an entry of one equals an entry of the other. -/
private def meets (d e : ℕ × ℕ) : Bool :=
  decide (d.1 = e.1) || decide (d.1 = e.2) || decide (d.2 = e.1) || decide (d.2 = e.2)

/-- The check of a list `D` of pairs against a decoded instance `(n, E, K)`: `D` has at most `K`
entries, each entry of `D` is an entry of `E`, two entries of `D` that meet are equal, and each
entry of `E` meets some entry of `D`. -/
private def check (i : MinimumMaximalMatchingInstance) (D : List (ℕ × ℕ)) : Bool :=
  !decide (i.2.2 < D.length) &&
    D.all (fun d => i.2.1.any fun e => decide (e.1 = d.1) && decide (e.2 = d.2)) &&
    D.all (fun d => D.all fun d' =>
      !meets d d' || (decide (d'.1 = d.1) && decide (d'.2 = d.2))) &&
    i.2.1.all fun e => D.any fun d => meets e d

/-- The subgraph of the graph of `i` in which distinct vertices `u` and `v` are adjacent when
`(u, v)` or `(v, u)` is an entry of `D`, and whose vertices are those with a neighbour in it. Every
entry of `D` is an entry of the edge list (`hD`), so its edges are edges of the graph. -/
private def subgraphOf (i : MinimumMaximalMatchingInstance) (D : List (ℕ × ℕ))
    (hD : ∀ d ∈ D, d ∈ i.2.1) : (Graph i).Subgraph where
  verts := {v | ∃ w, (Cslib.Complexity.Karp.edgeGraph i.1 D).Adj v w}
  Adj := (Cslib.Complexity.Karp.edgeGraph i.1 D).Adj
  adj_sub {u v} h := by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h ⊢
    exact ⟨h.1, h.2.imp (hD _) (hD _)⟩
  edge_vert {_ v} h := ⟨v, h⟩
  symm := (Cslib.Complexity.Karp.edgeGraph i.1 D).symm

private theorem subgraphOf_adj {i : MinimumMaximalMatchingInstance} {D : List (ℕ × ℕ)}
    {hD : ∀ d ∈ D, d ∈ i.2.1} {u v : Fin i.1} :
    (subgraphOf i D hD).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ D ∨ (v.val, u.val) ∈ D) := by
  simp only [subgraphOf, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

/-- The subgraph of the pairs of `D` has at most as many edges as `D` has entries. -/
private theorem ncard_edgeSet_subgraphOf_le {i : MinimumMaximalMatchingInstance}
    {D : List (ℕ × ℕ)} {hD : ∀ d ∈ D, d ∈ i.2.1} :
    (subgraphOf i D hD).edgeSet.ncard ≤ D.length := by
  classical
  let f : Sym2 (Fin i.1) → Sym2 ℕ := Sym2.map Fin.val
  have himg : f '' (subgraphOf i D hD).edgeSet ⊆ ↑(D.map fun d => s(d.1, d.2)).toFinset := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.Subgraph.mem_edgeSet, subgraphOf_adj] at he
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      rcases he.2 with h | h
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
  calc (subgraphOf i D hD).edgeSet.ncard = (f '' (subgraphOf i D hD).edgeSet).ncard :=
        (Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)).symm
    _ ≤ (↑(D.map fun d => s(d.1, d.2)).toFinset : Set (Sym2 ℕ)).ncard := Set.ncard_le_ncard himg
    _ = (D.map fun d => s(d.1, d.2)).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (D.map fun d => s(d.1, d.2)).length := List.toFinset_card_le _
    _ = D.length := List.length_map _

/-- In a list of pairs in which two entries that meet are equal, a number `a` paired with `b` and
with `c`, in either order, has `c = b`. -/
private theorem partner_eq {D : List (ℕ × ℕ)}
    (hD : ∀ d ∈ D, ∀ d' ∈ D, meets d d' = true → d' = d) {a b c : ℕ}
    (hab : (a, b) ∈ D ∨ (b, a) ∈ D) (hac : (a, c) ∈ D ∨ (c, a) ∈ D) : c = b := by
  rcases hab with h₁ | h₁ <;> rcases hac with h₂ | h₂ <;>
    have := hD _ h₁ _ h₂ (by simp [meets]) <;> simp only [Prod.mk.injEq] at this <;> omega

/-- A vertex that is an entry of a pair of `D` has a neighbour in the subgraph of the pairs of `D`,
when the instance is well formed. -/
private theorem exists_adj_subgraphOf {i : MinimumMaximalMatchingInstance} {D : List (ℕ × ℕ)}
    {hD : ∀ d ∈ D, d ∈ i.2.1} (hw : WellFormed i) {d : ℕ × ℕ} (hd : d ∈ D) {x : Fin i.1}
    (hx : x.val = d.1 ∨ x.val = d.2) : ∃ y, (subgraphOf i D hD).Adj x y := by
  obtain ⟨h₁, h₂, hne, -⟩ := hw.1.2 d (hD d hd)
  rcases hx with hx | hx
  · refine ⟨⟨d.2, h₂⟩, subgraphOf_adj.2 ⟨fun h => hne ?_, Or.inl ?_⟩⟩
    · rw [← hx, h]
    · rwa [hx]
  · refine ⟨⟨d.1, h₁⟩, subgraphOf_adj.2 ⟨fun h => hne ?_, Or.inr ?_⟩⟩
    · rw [← hx, h]
    · rwa [hx]

/-- **Soundness.** On a well-formed instance, a passing certificate `D` makes the instance
feasible: the subgraph of the pairs of `D` is a maximal matching with at most `K` edges. -/
private theorem check_sound {i : MinimumMaximalMatchingInstance} {D : List (ℕ × ℕ)}
    (hw : WellFormed i) (h : check i D = true) : MinimumMaximalMatchingFeasible i := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlen, hmem⟩, hmatch⟩, hdom⟩ := h
  have hsub : ∀ d ∈ D, d ∈ i.2.1 := fun d hd => by
    obtain ⟨e, he, h₁, h₂⟩ := hmem d hd
    rwa [← Prod.ext h₁ h₂]
  have hmatch' : ∀ d ∈ D, ∀ d' ∈ D, meets d d' = true → d' = d := by
    intro d hd d' hd' hm
    rcases hmatch d hd d' hd' with h | h
    · rw [h] at hm
      exact absurd hm Bool.false_ne_true
    · exact Prod.ext h.1 h.2
  refine ⟨subgraphOf i D hsub, ?_, ncard_edgeSet_subgraphOf_le.trans hlen, ?_⟩
  · rintro v ⟨w, hvw⟩
    change (subgraphOf i D hsub).Adj v w at hvw
    refine ⟨w, hvw, fun w' hvw' => ?_⟩
    exact Fin.ext (partner_eq hmatch' (subgraphOf_adj.1 hvw).2 (subgraphOf_adj.1 hvw').2)
  · intro u v huv _
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at huv
    obtain ⟨e, he, hue⟩ : ∃ e ∈ i.2.1, (e.1 = u.val ∧ e.2 = v.val) ∨ (e.1 = v.val ∧ e.2 = u.val) :=
      huv.2.elim (fun h => ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩) (fun h => ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩)
    obtain ⟨d, hd, hm⟩ := hdom e he
    simp only [meets, Bool.or_eq_true, decide_eq_true_eq] at hm
    have huv' : (u.val = d.1 ∨ u.val = d.2) ∨ (v.val = d.1 ∨ v.val = d.2) := by omega
    rcases huv' with h | h
    · obtain ⟨y, hy⟩ := exists_adj_subgraphOf hw hd h
      exact ⟨y, Or.inl hy⟩
    · obtain ⟨y, hy⟩ := exists_adj_subgraphOf hw hd h
      exact ⟨y, Or.inr hy⟩

/-- **Completeness.** On a well-formed instance, a maximal matching with at most `K` edges gives
a passing certificate that is a sublist of the edge list: the entries of `E` whose endpoints the
matching joins. -/
private theorem exists_check {i : MinimumMaximalMatchingInstance} (hw : WellFormed i)
    (hf : MinimumMaximalMatchingFeasible i) :
    ∃ D : List (ℕ × ℕ), D.Sublist i.2.1 ∧ check i D = true := by
  classical
  obtain ⟨M, hM, hcard, hmax⟩ := hf
  obtain ⟨⟨hnd, hwf⟩, -, -⟩ := hw
  let P : ℕ × ℕ → Prop := fun e => ∃ h : e.1 < i.1 ∧ e.2 < i.1, M.Adj ⟨e.1, h.1⟩ ⟨e.2, h.2⟩
  let D := i.2.1.filter fun e => decide (P e)
  have memD : ∀ {e}, e ∈ D ↔ e ∈ i.2.1 ∧ P e := by
    intro e
    simp [D]
  -- Each edge of the matching is an entry of `D`, in one of its two orientations.
  have hcover : ∀ u v : Fin i.1, M.Adj u v → (u.val, v.val) ∈ D ∨ (v.val, u.val) ∈ D := by
    intro u v huv
    have hG := M.adj_sub huv
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hG
    rcases hG.2 with h | h
    · exact Or.inl (memD.2 ⟨h, ⟨u.isLt, v.isLt⟩, huv⟩)
    · exact Or.inr (memD.2 ⟨h, ⟨v.isLt, u.isLt⟩, huv.symm⟩)
  -- A vertex has at most one partner in the matching.
  have huniq : ∀ (a b c : ℕ) (ha : a < i.1) (hb : b < i.1) (hc : c < i.1),
      M.Adj ⟨a, ha⟩ ⟨b, hb⟩ → M.Adj ⟨a, ha⟩ ⟨c, hc⟩ → b = c :=
    fun _ _ _ _ _ _ h₁ h₂ => congrArg Fin.val (hM.eq_of_adj_left h₁ h₂)
  refine ⟨D, List.filter_sublist, ?_⟩
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, fun d hd => ⟨d, (memD.1 hd).1, rfl, rfl⟩⟩, ?_⟩, ?_⟩
  · -- `D` has at most `K` entries: distinct entries of `D` are distinct edges of the matching.
    let f : Sym2 (Fin i.1) → Sym2 ℕ := Sym2.map Fin.val
    let g : ℕ × ℕ → Sym2 ℕ := fun d => s(d.1, d.2)
    have hg : ∀ d ∈ D, ∀ d' ∈ D, g d = g d' → d = d' := by
      rintro ⟨a, b⟩ hd ⟨a', b'⟩ hd' h
      simp only [g, Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd (memD.1 hd).1 (hwf _ (memD.1 hd').1).2.2.2
    have himg : (↑(D.map g).toFinset : Set (Sym2 ℕ)) ⊆ f '' M.edgeSet := by
      intro z hz
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hz
      obtain ⟨⟨a, b⟩, hd, rfl⟩ := hz
      obtain ⟨-, ⟨ha, hb⟩, hab⟩ := memD.1 hd
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), SimpleGraph.Subgraph.mem_edgeSet.2 hab, rfl⟩
    calc D.length = (D.map g).length := (List.length_map _).symm
      _ = (D.map g).toFinset.card :=
        (List.toFinset_card_of_nodup ((hnd.filter _).map_on hg)).symm
      _ = (↑(D.map g).toFinset : Set (Sym2 ℕ)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (f '' M.edgeSet).ncard := Set.ncard_le_ncard himg
      _ = M.edgeSet.ncard :=
        Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)
      _ ≤ i.2.2 := hcard
  · -- Two entries of `D` that meet are equal: the matching gives each vertex at most one partner,
    -- and the edge list holds no edge in both orientations.
    rintro ⟨a, b⟩ hd ⟨a', b'⟩ hd'
    obtain ⟨he, ⟨ha, hb⟩, hab⟩ := memD.1 hd
    obtain ⟨he', ⟨ha', hb'⟩, hab'⟩ := memD.1 hd'
    by_cases hm : meets (a, b) (a', b') = true
    · right
      simp only [meets, Bool.or_eq_true, decide_eq_true_eq] at hm
      rcases hm with ((h | h) | h) | h
      · subst h
        exact ⟨rfl, (huniq _ _ _ ha hb hb' hab hab').symm⟩
      · subst h
        obtain rfl := huniq _ _ _ ha hb ha' hab hab'.symm
        exact absurd he' (hwf _ he).2.2.2
      · subst h
        obtain rfl := huniq _ _ _ hb ha hb' hab.symm hab'
        exact absurd he' (hwf _ he).2.2.2
      · subst h
        exact ⟨(huniq _ _ _ hb ha ha' hab.symm hab'.symm).symm, rfl⟩
    · left
      simpa using hm
  · -- Each entry of `E` meets an entry of `D`, by maximality of the matching.
    rintro ⟨a, b⟩ he
    obtain ⟨ha, hb, hne, -⟩ := hwf _ he
    have hG : (Graph i).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    by_cases hab : M.Adj ⟨a, ha⟩ ⟨b, hb⟩
    · exact ⟨(a, b), memD.2 ⟨he, ⟨ha, hb⟩, hab⟩, by simp [meets]⟩
    · obtain ⟨w, hw | hw⟩ := hmax _ _ hG hab
      · rcases hcover _ _ hw with h | h
        · exact ⟨_, h, by simp [meets]⟩
        · exact ⟨_, h, by simp [meets]⟩
      · rcases hcover _ _ hw with h | h
        · exact ⟨_, h, by simp [meets]⟩
        · exact ⟨_, h, by simp [meets]⟩

/-- **MINIMUM MAXIMAL MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumMaximalMatching_mem_NP :
    minimumMaximalMatchingDec ∈ Cslib.Complexity.NP := by
  classical
  have hC := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hD := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ MinimumMaximalMatchingFeasible i)
    (V := fun z => decide (WellFormed z.1) && check z.1 z.2)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hC polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hD polyDecodable_nat))
    hC hD ?_ ?_ ?_ Polynomial.X ?_
  · intro x
    cases hx : bitDecode (α := MinimumMaximalMatchingInstance) x <;>
      simp [minimumMaximalMatchingDec, hx]
  · simp only [WellFormed, ← List.dedup_eq_self, Bool.decide_and, List.decide_forall_mem,
      ne_eq, ← not_lt, decide_not, check, meets]
    fun_prop
  · intro i D h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, check_sound h.1 h.2⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨D, hsub, hc⟩ := exists_check hw hf
    refine ⟨D, by simp [hw, hc], ?_⟩
    rw [Polynomial.eval_X, length_bitEncode_prod i, length_bitEncode_prod i.2]
    have := length_bitEncode_sublist hsub
    omega

end MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatching
