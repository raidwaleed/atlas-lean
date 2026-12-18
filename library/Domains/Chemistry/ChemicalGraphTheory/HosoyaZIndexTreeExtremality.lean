/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Hosoya's $Z$-index tree extremality theorem

Proves `hosoyaMatchingIndex_starGraph`, `hosoyaMatchingIndex_pathGraph`, and
`extremal_hosoyaMatchingIndex_of_isTree`: among trees on $n$ vertices, the star uniquely minimizes
the Hosoya index ($Z(K_{1,n-1}) = n$) and the path uniquely maximizes it ($Z(P_n) = F_{n+1}$)
for $n \ge 4$, while for $n \le 3$ every tree is isomorphic to both and attains both bounds.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

section PolymorphicHosoya

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The finset of matchings of a finite simple graph `G` on an arbitrary finite vertex type `V`. -/
private def matchingsFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter fun M ↦
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v : V, v ∈ e → v ∉ f

/-- The Hosoya matching index on an arbitrary finite vertex type `V`. -/
private def hosoyaIndex (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (matchingsFinset G).card

private lemma hosoyaIndex_eq_hosoyaMatchingIndex {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : hosoyaIndex G = hosoyaMatchingIndex G := by
  unfold hosoyaIndex hosoyaMatchingIndex matchingsFinset
  congr 1
  ext M
  simp

private lemma mem_matchingsFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} :
    M ∈ matchingsFinset G ↔
      M ⊆ G.edgeFinset ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v : V, v ∈ e → v ∉ f := by
  simp [matchingsFinset]

private lemma empty_mem_matchingsFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∅ : Finset (Sym2 V)) ∈ matchingsFinset G := by
  simp [mem_matchingsFinset]

private lemma singleton_mem_matchingsFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    ({e} : Finset (Sym2 V)) ∈ matchingsFinset G := by
  rw [mem_matchingsFinset]
  refine ⟨Finset.singleton_subset_iff.mpr he, ?_⟩
  intro e₁ he₁ e₂ he₂ hne
  simp only [Finset.mem_singleton] at he₁ he₂
  exact absurd (he₁.trans he₂.symm) hne

private lemma hosoyaIndex_of_edgeFinset_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hempty : G.edgeFinset = ∅) : hosoyaIndex G = 1 := by
  have hset : matchingsFinset G = {∅} := by
    ext M
    simp only [mem_matchingsFinset, hempty, Finset.subset_empty, Finset.mem_singleton,
      and_iff_left_iff_imp]
    rintro rfl
    simp
  rw [hosoyaIndex, hset, Finset.card_singleton]

private lemma hosoyaIndex_congr {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    hosoyaIndex G = hosoyaIndex H := by
  unfold hosoyaIndex
  let emb : Sym2 V ↪ Sym2 W := ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩
  let emb' : Sym2 W ↪ Sym2 V := ⟨Sym2.map φ.symm, Sym2.map.injective φ.symm.injective⟩
  refine Finset.card_bij (fun M _ ↦ M.map emb) ?_ ?_ ?_
  · intro M hM
    rw [mem_matchingsFinset] at hM ⊢
    refine ⟨?_, ?_⟩
    · intro e' he'
      rcases Finset.mem_map.mp he' with ⟨e, heM, rfl⟩
      have heG := hM.1 heM
      rw [SimpleGraph.mem_edgeFinset] at heG ⊢
      induction e using Sym2.ind with
      | _ a b =>
        simpa [emb, SimpleGraph.mem_edgeSet] using (φ.map_rel_iff.mpr heG)
    · intro e₁' he₁' e₂' he₂' hne' w hw₁ hw₂
      rcases Finset.mem_map.mp he₁' with ⟨e₁, he₁M, rfl⟩
      rcases Finset.mem_map.mp he₂' with ⟨e₂, he₂M, rfl⟩
      have hne : e₁ ≠ e₂ := fun h ↦ hne' (by simp [h])
      rcases Sym2.mem_map.mp hw₁ with ⟨v₁, hv₁, hφ₁⟩
      rcases Sym2.mem_map.mp hw₂ with ⟨v₂, hv₂, hφ₂⟩
      have hveq : v₂ = v₁ := φ.injective (hφ₂.trans hφ₁.symm)
      exact hM.2 e₁ he₁M e₂ he₂M hne v₁ hv₁ (hveq ▸ hv₂)
  · intro M₁ _ M₂ _ heq
    exact Finset.map_injective emb heq
  · intro M' hM'
    rw [mem_matchingsFinset] at hM'
    refine ⟨M'.map emb', ?_, ?_⟩
    · rw [mem_matchingsFinset]
      refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_map.mp he with ⟨e', he'M', rfl⟩
        have he'H := hM'.1 he'M'
        rw [SimpleGraph.mem_edgeFinset] at he'H ⊢
        induction e' using Sym2.ind with
        | _ a b =>
          simpa [emb', SimpleGraph.mem_edgeSet] using (φ.symm.map_rel_iff.mpr he'H)
      · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
        rcases Finset.mem_map.mp he₁ with ⟨e₁', he₁'M', rfl⟩
        rcases Finset.mem_map.mp he₂ with ⟨e₂', he₂'M', rfl⟩
        have hne' : e₁' ≠ e₂' := fun h ↦ hne (by simp [h])
        rcases Sym2.mem_map.mp hv₁ with ⟨w₁, hw₁, hφ₁⟩
        rcases Sym2.mem_map.mp hv₂ with ⟨w₂, hw₂, hφ₂⟩
        have hweq : w₂ = w₁ := φ.symm.injective (hφ₂.trans hφ₁.symm)
        exact hM'.2 e₁' he₁'M' e₂' he₂'M' hne' w₁ hw₁ (hweq ▸ hw₂)
    · ext e'
      simp only [Finset.mem_map, emb, emb', Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨e'', he'', rfl⟩, rfl⟩
        simpa [Sym2.map_map] using he''
      · intro he'
        exact ⟨Sym2.map φ.symm e', ⟨e', he', rfl⟩, by simp [Sym2.map_map]⟩

/-- Matchings of `G` not incident to any vertex outside `S` biject with matchings of
`G.induce S`. -/
private lemma card_matchings_avoiding (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] :
    ((matchingsFinset G).filter fun M ↦ ∀ e ∈ M, ∀ x ∈ e, x ∈ S).card =
      hosoyaIndex (G.induce S) := by
  unfold hosoyaIndex
  let emb : Sym2 {x : V // x ∈ S} ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  refine (Finset.card_bij (fun M' _ ↦ M'.map emb) ?_ ?_ ?_).symm
  · intro M' hM'
    rw [mem_matchingsFinset] at hM'
    rw [Finset.mem_filter, mem_matchingsFinset]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      rcases Finset.mem_map.mp he with ⟨e', he'M', rfl⟩
      have he'G := hM'.1 he'M'
      rw [SimpleGraph.mem_edgeFinset] at he'G ⊢
      induction e' using Sym2.ind with
      | _ a b => simpa [emb, SimpleGraph.mem_edgeSet] using he'G
    · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
      rcases Finset.mem_map.mp he₁ with ⟨e₁', he₁'M', rfl⟩
      rcases Finset.mem_map.mp he₂ with ⟨e₂', he₂'M', rfl⟩
      have hne' : e₁' ≠ e₂' := fun h ↦ hne (by simp [h])
      rcases Sym2.mem_map.mp hx₁ with ⟨a₁, ha₁, rfl⟩
      rcases Sym2.mem_map.mp hx₂ with ⟨a₂, ha₂, hval⟩
      have haeq : a₂ = a₁ := Subtype.ext hval
      exact hM'.2 e₁' he₁'M' e₂' he₂'M' hne' a₁ ha₁ (haeq ▸ ha₂)
    · intro e he x hx
      rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩
      rcases Sym2.mem_map.mp hx with ⟨a, _, rfl⟩
      exact a.2
  · intro M₁ _ M₂ _ heq
    exact Finset.map_injective emb heq
  · intro M hM
    rw [Finset.mem_filter, mem_matchingsFinset] at hM
    obtain ⟨⟨hsub, hdisj⟩, hS⟩ := hM
    let M' : Finset (Sym2 {x : V // x ∈ S}) :=
      (G.induce S).edgeFinset.filter fun e' ↦ emb e' ∈ M
    refine ⟨M', ?_, ?_⟩
    · rw [mem_matchingsFinset]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro e₁' he₁' e₂' he₂' hne' a ha₁ ha₂
      have he₁M := (Finset.mem_filter.mp he₁').2
      have he₂M := (Finset.mem_filter.mp he₂').2
      have hne : emb e₁' ≠ emb e₂' := fun h ↦ hne' (emb.injective h)
      exact hdisj (emb e₁') he₁M (emb e₂') he₂M hne a.1
        (Sym2.mem_map.mpr ⟨a, ha₁, rfl⟩) (Sym2.mem_map.mpr ⟨a, ha₂, rfl⟩)
    · ext e
      simp only [M', Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨e', ⟨_, he'M⟩, rfl⟩
        exact he'M
      · intro heM
        have heG := hsub heM
        rw [SimpleGraph.mem_edgeFinset] at heG
        induction e using Sym2.ind with
        | _ a b =>
          have haS : a ∈ S := hS s(a, b) heM a (Sym2.mem_mk_left a b)
          have hbS : b ∈ S := hS s(a, b) heM b (Sym2.mem_mk_right a b)
          refine ⟨s(⟨a, haS⟩, ⟨b, hbS⟩), ⟨?_, ?_⟩, rfl⟩
          · rw [SimpleGraph.mem_edgeFinset]; exact heG
          · exact heM

/-- Isolated vertex invariance: deleting an isolated vertex does not change `hosoyaIndex`. -/
private lemma hosoyaIndex_isolated {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (hv : G.neighborFinset v = ∅) :
    hosoyaIndex G = hosoyaIndex (G.induce {x : V | x ≠ v}) := by
  rw [← card_matchings_avoiding G {x : V | x ≠ v}]
  unfold hosoyaIndex
  congr 1
  ext M
  rw [Finset.mem_filter]
  refine ⟨fun hM ↦ ⟨hM, ?_⟩, fun h ↦ h.1⟩
  intro e heM x hx hxv
  have heG := (mem_matchingsFinset.mp hM).1 heM
  rw [SimpleGraph.mem_edgeFinset] at heG
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at hx
    rcases hx with hxa | hxb
    · have ha : a = v := hxa.symm.trans hxv
      have hb : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr (ha ▸ heG)
      rw [hv] at hb; exact Finset.notMem_empty _ hb
    · have hb : b = v := hxb.symm.trans hxv
      have ha : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr (hb ▸ heG.symm)
      rw [hv] at ha; exact Finset.notMem_empty _ ha

/-- Leaf recurrence: if `v` has unique neighbor `u`, then
`Z(G) = Z(G - v) + Z(G - {v, u})`. -/
private lemma hosoyaIndex_leaf {G : SimpleGraph V} [DecidableRel G.Adj] {v u : V}
    (hvu : G.neighborFinset v = {u}) :
    hosoyaIndex G =
      hosoyaIndex (G.induce {x : V | x ≠ v}) +
      hosoyaIndex (G.induce {x : V | x ≠ v ∧ x ≠ u}) := by
  have hadj : G.Adj v u := by
    have hu : u ∈ G.neighborFinset v := by rw [hvu]; exact Finset.mem_singleton_self u
    exact (G.mem_neighborFinset v u).mp hu
  have hsplit : (matchingsFinset G).card =
      ((matchingsFinset G).filter fun M ↦ s(v, u) ∉ M).card +
      ((matchingsFinset G).filter fun M ↦ s(v, u) ∈ M).card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := matchingsFinset G)
      (p := fun M ↦ s(v, u) ∈ M)).symm
  rw [hosoyaIndex, hsplit]
  congr 1
  · rw [← card_matchings_avoiding G {x : V | x ≠ v}]
    congr 1
    ext M
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hM
    constructor
    · intro hnot e heM x hx hxv
      have heG := (mem_matchingsFinset.mp hM).1 heM
      rw [SimpleGraph.mem_edgeFinset] at heG
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hx
        rcases hx with hxa | hxb
        · have hav : a = v := hxa.symm.trans hxv
          have hb : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr (hav ▸ heG)
          rw [hvu, Finset.mem_singleton] at hb
          exact hnot (hav ▸ hb ▸ heM)
        · have hbv : b = v := hxb.symm.trans hxv
          have ha : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr (hbv ▸ heG.symm)
          rw [hvu, Finset.mem_singleton] at ha
          rw [Sym2.eq_swap] at heM
          exact hnot (hbv ▸ ha ▸ heM)
    · intro havoid hmem
      exact havoid s(v, u) hmem v (Sym2.mem_mk_left v u) rfl
  · rw [← card_matchings_avoiding G {x : V | x ≠ v ∧ x ≠ u}]
    refine Finset.card_bij (fun M _ ↦ M.erase s(v, u)) ?_ ?_ ?_
    · intro M hM
      rw [Finset.mem_filter, mem_matchingsFinset] at hM ⊢
      obtain ⟨⟨hsub, hdisj⟩, hvuM⟩ := hM
      refine ⟨⟨(Finset.erase_subset _ _).trans hsub, ?_⟩, ?_⟩
      · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
        exact hdisj e₁ (Finset.mem_of_mem_erase he₁) e₂ (Finset.mem_of_mem_erase he₂) hne x hx₁ hx₂
      · intro e he x hx
        have he_ne : e ≠ s(v, u) := (Finset.mem_erase.mp he).1
        have heM : e ∈ M := Finset.mem_of_mem_erase he
        refine ⟨?_, ?_⟩
        · intro hxv
          exact hdisj e heM s(v, u) hvuM he_ne x hx (hxv ▸ Sym2.mem_mk_left v u)
        · intro hxu
          exact hdisj e heM s(v, u) hvuM he_ne x hx (hxu ▸ Sym2.mem_mk_right v u)
    · intro M₁ hM₁ M₂ hM₂ heq
      have h1 := (Finset.mem_filter.mp hM₁).2
      have h2 := (Finset.mem_filter.mp hM₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro M' hM'
      rw [Finset.mem_filter, mem_matchingsFinset] at hM'
      obtain ⟨⟨hsub, hdisj⟩, havoid⟩ := hM'
      have hnot : s(v, u) ∉ M' := fun h ↦ (havoid s(v, u) h v (Sym2.mem_mk_left v u)).1 rfl
      refine ⟨insert s(v, u) M', ?_, Finset.erase_insert hnot⟩
      rw [Finset.mem_filter, mem_matchingsFinset]
      refine ⟨⟨Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr hadj) hsub, ?_⟩,
        Finset.mem_insert_self _ _⟩
      intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
      simp only [Finset.mem_insert] at he₁ he₂
      rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
      · exact hne rfl
      · simp only [Sym2.mem_iff] at hx₁
        rcases hx₁ with rfl | rfl
        · exact (havoid e₂ he₂ x hx₂).1 rfl
        · exact (havoid e₂ he₂ x hx₂).2 rfl
      · simp only [Sym2.mem_iff] at hx₂
        rcases hx₂ with rfl | rfl
        · exact (havoid e₁ he₁ x hx₁).1 rfl
        · exact (havoid e₁ he₁ x hx₁).2 rfl
      · exact hdisj e₁ he₁ e₂ he₂ hne x hx₁ hx₂

/-- If a partition `V = S ∪ Sᶜ` has no crossing edges in `G`, then
`Z(G) = Z(G[S]) * Z(G[Sᶜ])`. -/
private lemma hosoyaIndex_mul_of_no_crossing (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [DecidablePred (· ∈ S)]
    (hsep : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∈ S)) :
    hosoyaIndex G = hosoyaIndex (G.induce S) * hosoyaIndex (G.induce Sᶜ) := by
  rw [← card_matchings_avoiding G S, ← card_matchings_avoiding G Sᶜ, ← Finset.card_product]
  unfold hosoyaIndex
  let A := (matchingsFinset G).filter fun M ↦ ∀ e ∈ M, ∀ x ∈ e, x ∈ S
  let B := (matchingsFinset G).filter fun M ↦ ∀ e ∈ M, ∀ x ∈ e, x ∈ Sᶜ
  have hdisj_AB : ∀ M₁ ∈ A, ∀ M₂ ∈ B, Disjoint M₁ M₂ := by
    intro M₁ hM₁ M₂ hM₂
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with
    | _ a b =>
      exact (Finset.mem_filter.mp hM₂).2 s(a, b) he₂ a (Sym2.mem_mk_left a b)
        ((Finset.mem_filter.mp hM₁).2 s(a, b) he₁ a (Sym2.mem_mk_left a b))
  refine (Finset.card_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_).symm
  · intro ⟨M₁, M₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hM₁, hM₂⟩
    have h₁ := Finset.mem_filter.mp hM₁
    have h₂ := Finset.mem_filter.mp hM₂
    rw [mem_matchingsFinset] at h₁ h₂ ⊢
    refine ⟨Finset.union_subset h₁.1.1 h₂.1.1, ?_⟩
    intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
    rcases Finset.mem_union.mp he₁ with he₁ | he₁ <;>
      rcases Finset.mem_union.mp he₂ with he₂ | he₂
    · exact h₁.1.2 e₁ he₁ e₂ he₂ hne x hx₁ hx₂
    · exact h₂.2 e₂ he₂ x hx₂ (h₁.2 e₁ he₁ x hx₁)
    · exact h₂.2 e₁ he₁ x hx₁ (h₁.2 e₂ he₂ x hx₂)
    · exact h₂.1.2 e₁ he₁ e₂ he₂ hne x hx₁ hx₂
  · intro ⟨M₁, M₂⟩ hp ⟨N₁, N₂⟩ hq heq
    rcases Finset.mem_product.mp hp with ⟨hM₁, hM₂⟩
    rcases Finset.mem_product.mp hq with ⟨hN₁, hN₂⟩
    have h1 : M₁ = N₁ := by
      ext e
      have hmem := Finset.ext_iff.mp heq e
      simp only [Finset.mem_union] at hmem
      constructor
      · intro he
        rcases hmem.mp (Or.inl he) with he' | he'
        · exact he'
        · exact absurd he' (Finset.disjoint_left.mp (hdisj_AB M₁ hM₁ N₂ hN₂) he)
      · intro he
        rcases hmem.mpr (Or.inl he) with he' | he'
        · exact he'
        · exact absurd he' (Finset.disjoint_left.mp (hdisj_AB N₁ hN₁ M₂ hM₂) he)
    have h2 : M₂ = N₂ := by
      ext e
      have hmem := Finset.ext_iff.mp heq e
      simp only [Finset.mem_union] at hmem
      constructor
      · intro he
        rcases hmem.mp (Or.inr he) with he' | he'
        · exact absurd he (Finset.disjoint_left.mp (hdisj_AB N₁ hN₁ M₂ hM₂) he')
        · exact he'
      · intro he
        rcases hmem.mpr (Or.inr he) with he' | he'
        · exact absurd he (Finset.disjoint_left.mp (hdisj_AB M₁ hM₁ N₂ hN₂) he')
        · exact he'
    exact Prod.ext h1 h2
  · intro M hM
    rw [mem_matchingsFinset] at hM
    let M₁ := M.filter fun e ↦ ∀ x ∈ e, x ∈ S
    let M₂ := M.filter fun e ↦ ∀ x ∈ e, x ∈ Sᶜ
    refine ⟨(M₁, M₂), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.mem_filter, mem_matchingsFinset]
      refine ⟨⟨(Finset.filter_subset _ _).trans hM.1, fun e₁ he₁ e₂ he₂ ↦
        hM.2 e₁ (Finset.mem_of_mem_filter _ he₁) e₂ (Finset.mem_of_mem_filter _ he₂)⟩,
        fun e he ↦ (Finset.mem_filter.mp he).2⟩
    · rw [Finset.mem_filter, mem_matchingsFinset]
      refine ⟨⟨(Finset.filter_subset _ _).trans hM.1, fun e₁ he₁ e₂ he₂ ↦
        hM.2 e₁ (Finset.mem_of_mem_filter _ he₁) e₂ (Finset.mem_of_mem_filter _ he₂)⟩,
        fun e he ↦ (Finset.mem_filter.mp he).2⟩
    · ext e
      simp only [M₁, M₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        have heG := SimpleGraph.mem_edgeFinset.mp (hM.1 he)
        induction e using Sym2.ind with
        | _ a b =>
          by_cases ha : a ∈ S
          · left
            refine ⟨he, fun x hx ↦ ?_⟩
            simp only [Sym2.mem_iff] at hx
            rcases hx with hxa | hxb
            · exact hxa ▸ ha
            · exact hxb ▸ (hsep a b heG).mp ha
          · right
            refine ⟨he, fun x hx ↦ ?_⟩
            simp only [Sym2.mem_iff] at hx
            rcases hx with hxa | hxb
            · exact hxa ▸ ha
            · exact fun hb ↦ ha ((hsep a b heG).mpr (hxb ▸ hb))

end PolymorphicHosoya

section StarAndPath

/-- **Hosoya index of the star.** For every vertex $r$ of the vertex set $\{0, \dots, n - 1\}$,
so that $n \ge 1$, the star $K_{1,n-1}$ with centre $r$ has Hosoya index $Z(K_{1,n-1}) = n$.

Source: S. Wagner and I. Gutman, *Maxima and minima of the Hosoya index and the
Merrifield-Simmons index: a survey of results and techniques*, Acta Applicandae Mathematicae
112(3) (2010) 323–346, https://doi.org/10.1007/s10440-010-9575-5; read in the authors'
preprint (Section 2.2, Theorem 2), which gives $Z(S_n) = n$. -/
public theorem hosoyaMatchingIndex_starGraph (n : ℕ) (r : Fin n) :
    hosoyaMatchingIndex (SimpleGraph.starGraph r) = n := by
  rw [← hosoyaIndex_eq_hosoyaMatchingIndex, hosoyaIndex]
  let S := SimpleGraph.starGraph r
  have hmem_r : ∀ e ∈ S.edgeFinset, r ∈ e := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hab := SimpleGraph.starGraph_adj.mp he
      rcases hab.2 with rfl | rfl
      · exact Sym2.mem_mk_left a b
      · exact Sym2.mem_mk_right a b
  have hcard_le : ∀ M ∈ matchingsFinset S, M.card ≤ 1 := by
    intro M hM
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    by_contra hne
    exact (mem_matchingsFinset.mp hM).2 e₁ he₁ e₂ he₂ hne r
      (hmem_r e₁ ((mem_matchingsFinset.mp hM).1 he₁))
      (hmem_r e₂ ((mem_matchingsFinset.mp hM).1 he₂))
  have hset : matchingsFinset S =
      insert (∅ : Finset (Sym2 (Fin n))) (S.edgeFinset.image ({·})) := by
    ext M
    simp only [Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hM
      have hc := hcard_le M hM
      by_cases hne : M.Nonempty
      · right
        obtain ⟨e₀, he₀⟩ := hne
        have hMe : M = {e₀} := by
          ext e
          simp only [Finset.mem_singleton]
          exact ⟨fun he ↦ Finset.card_le_one.mp hc e he e₀ he₀, fun he ↦ he ▸ he₀⟩
        exact ⟨e₀, (mem_matchingsFinset.mp hM).1 he₀, hMe.symm⟩
      · left
        exact Finset.not_nonempty_iff_eq_empty.mp hne
    · rintro (rfl | ⟨e, he, rfl⟩)
      · exact empty_mem_matchingsFinset S
      · exact singleton_mem_matchingsFinset he
  have hnot : (∅ : Finset (Sym2 (Fin n))) ∉ S.edgeFinset.image ({·}) := by
    intro h
    rcases Finset.mem_image.mp h with ⟨e, _, he⟩
    exact Finset.singleton_ne_empty e he
  rw [hset, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ Finset.singleton_injective]
  have hedge : S.edgeFinset.card + 1 = n := by
    have htree : S.IsTree := SimpleGraph.isTree_starGraph r
    have hnc := htree.ncard_edgeSet_add_one
    rw [← SimpleGraph.coe_edgeFinset S, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hnc
    exact hnc
  omega

/-- **Hosoya index of the path.** The path $P_n$ on the vertices $0, \dots, n - 1$, in which
$i$ is adjacent to $i + 1$, has Hosoya index $Z(P_n) = F_{n+1}$, where $F_0 = 0$, $F_1 = 1$ and
$F_{j+2} = F_{j+1} + F_j$ are the Fibonacci numbers.

Source: S. Wagner and I. Gutman, *Maxima and minima of the Hosoya index and the
Merrifield-Simmons index: a survey of results and techniques*, Acta Applicandae Mathematicae
112(3) (2010) 323–346, https://doi.org/10.1007/s10440-010-9575-5; read in the authors'
preprint (Section 2.2, Theorem 2), which gives $Z(P_n) = F_{n+1}$ with $F_0 = 0$ and
$F_1 = 1$. The source does not treat $n = 0$, where both sides are $1$. -/
public theorem hosoyaMatchingIndex_pathGraph (n : ℕ) :
    hosoyaMatchingIndex (SimpleGraph.pathGraph n) = Nat.fib (n + 1) := by
  rw [← hosoyaIndex_eq_hosoyaMatchingIndex]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      have hempty : (SimpleGraph.pathGraph 0).edgeFinset = ∅ := by
        ext e; exact Fin.elim0 e.out.1
      rw [hosoyaIndex_of_edgeFinset_empty hempty]
      rfl
    | 1 =>
      have hempty : (SimpleGraph.pathGraph 1).edgeFinset = ∅ := by
        ext e
        simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
        induction e using Sym2.ind with
        | _ a b =>
          intro h
          have := SimpleGraph.pathGraph_adj.mp h
          omega
      rw [hosoyaIndex_of_edgeFinset_empty hempty]
      rfl
    | m + 2 =>
      let v₀ : Fin (m + 2) := ⟨0, by omega⟩
      let v₁ : Fin (m + 2) := ⟨1, by omega⟩
      have hnb : (SimpleGraph.pathGraph (m + 2)).neighborFinset v₀ = {v₁} := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Finset.mem_singleton, Fin.ext_iff, v₀, v₁]
        omega
      rw [hosoyaIndex_leaf hnb]
      have h1 : hosoyaIndex ((SimpleGraph.pathGraph (m + 2)).induce {x | x ≠ v₀}) =
          hosoyaIndex (SimpleGraph.pathGraph (m + 1)) := by
        refine (hosoyaIndex_congr ?_).symm
        exact
          { toFun := fun i ↦
              ⟨i.succ, by intro h; have := congrArg Fin.val h; dsimp [v₀] at this; omega⟩
            invFun := fun x ↦ ⟨x.1.val - 1, by
              have hne : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
              omega⟩
            left_inv := fun i ↦ by ext; change i.val + 1 - 1 = i.val; omega
            right_inv := fun x ↦ by
              ext
              have hne : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
              change (x.1.val - 1) + 1 = x.1.val
              omega
            map_rel_iff' := by
              intro a b
              simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, Equiv.coe_fn_mk,
                SimpleGraph.pathGraph_adj, Fin.val_succ]
              omega }
      have h2 : hosoyaIndex ((SimpleGraph.pathGraph (m + 2)).induce {x | x ≠ v₀ ∧ x ≠ v₁}) =
          hosoyaIndex (SimpleGraph.pathGraph m) := by
        refine (hosoyaIndex_congr ?_).symm
        exact
          { toFun := fun i ↦ ⟨i.succ.succ, by
              refine ⟨?_, ?_⟩
              · intro h; have := congrArg Fin.val h; change i.val + 1 + 1 = 0 at this; omega
              · intro h; have := congrArg Fin.val h; change i.val + 1 + 1 = 1 at this; omega⟩
            invFun := fun x ↦ ⟨x.1.val - 2, by
              have hne0 : x.1.val ≠ 0 := fun h ↦ x.2.1 (Fin.ext h)
              have hne1 : x.1.val ≠ 1 := fun h ↦ x.2.2 (Fin.ext h)
              omega⟩
            left_inv := fun i ↦ by ext; change i.val + 1 + 1 - 2 = i.val; omega
            right_inv := fun x ↦ by
              ext
              have hne0 : x.1.val ≠ 0 := fun h ↦ x.2.1 (Fin.ext h)
              have hne1 : x.1.val ≠ 1 := fun h ↦ x.2.2 (Fin.ext h)
              change (x.1.val - 2) + 1 + 1 = x.1.val
              omega
            map_rel_iff' := by
              intro a b
              simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, Equiv.coe_fn_mk,
                SimpleGraph.pathGraph_adj, Fin.val_succ]
              omega }
      rw [h1, h2, ih (m + 1) (by omega), ih m (by omega),
        show m + 2 + 1 = (m + 1) + 2 by omega, Nat.fib_add_two (n := m + 1),
        show m + 1 + 1 = m + 2 by omega]
      omega

end StarAndPath

section TreeExtremality

private lemma fib_add_one_eq_add_mul (a b : ℕ) :
    Nat.fib (a + b + 1) = Nat.fib (a + 1) * Nat.fib (b + 1) + Nat.fib a * Nat.fib b := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    have h1 : a + (b + 1) + 1 = (a + 1) + b + 1 := by omega
    rw [h1, ih (a + 1)]
    have hfa : Nat.fib (a + 2) = Nat.fib a + Nat.fib (a + 1) := Nat.fib_add_two
    have hfb : Nat.fib (b + 2) = Nat.fib b + Nat.fib (b + 1) := Nat.fib_add_two
    rw [hfa, hfb]
    ring

private lemma fib_lt_succ_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nat.fib n < Nat.fib (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 + 1 = (k + 1) + 2 by omega, Nat.fib_add_two (n := k + 1),
    show k + 1 + 1 = k + 2 by omega]
  have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  omega

private lemma isAcyclic_induce {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) (S : Set V) :
    (G.induce S).IsAcyclic := by
  intro v c hc
  exact hG (c.map (SimpleGraph.Embedding.induce (G := G) S).toHom)
    (hc.map (SimpleGraph.Embedding.induce (G := G) S).injective)

private lemma exists_leaf_of_isAcyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) (hcard : 1 ≤ Fintype.card V)
    (hnoiso : ∀ v : V, (G.neighborFinset v).Nonempty) :
    ∃ v u : V, G.neighborFinset v = {u} := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hedge : G.edgeFinset.card + 1 ≤ Fintype.card V := by
    have hnc := hG.ncard_edgeSet_add_one_le_card
    rw [← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hnc
    exact hnc
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hex : ∃ v : V, G.degree v < 2 := by
    by_contra hall
    push Not at hall
    have hge : ∑ _v : V, 2 ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hall v
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hge
    omega
  obtain ⟨v, hv⟩ := hex
  have hpos : 0 < G.degree v := (hnoiso v).card_pos
  have hdeg1 : (G.neighborFinset v).card = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hv hpos
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdeg1
  exact ⟨v, u, hu⟩

/-- Deleting an interior vertex `k` (`0 < k.val`, `k.val + 1 < m`) from `pathGraph m` leaves a
graph with Hosoya index `Nat.fib (k.val + 1) * Nat.fib (m - k.val)`. -/
private lemma hosoyaIndex_pathGraph_erase_interior {m : ℕ} (k : Fin m)
    (hkm : k.val + 1 < m) :
    hosoyaIndex ((SimpleGraph.pathGraph m).induce {x : Fin m | x ≠ k}) =
      Nat.fib (k.val + 1) * Nat.fib (m - k.val) := by
  let G := (SimpleGraph.pathGraph m).induce {x : Fin m | x ≠ k}
  let S : Set {x : Fin m // x ≠ k} := {x | x.1.val < k.val}
  have hsep : ∀ x y : {x : Fin m // x ≠ k}, G.Adj x y → (x ∈ S ↔ y ∈ S) := by
    intro x y hadj
    have hxy : x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val :=
      SimpleGraph.pathGraph_adj.mp hadj
    have hxne : x.1.val ≠ k.val := fun h ↦ x.2 (Fin.ext h)
    have hyne : y.1.val ≠ k.val := fun h ↦ y.2 (Fin.ext h)
    change x.1.val < k.val ↔ y.1.val < k.val
    omega
  rw [hosoyaIndex_mul_of_no_crossing G S hsep]
  have hL : hosoyaIndex (G.induce S) = hosoyaIndex (SimpleGraph.pathGraph k.val) := by
    refine (hosoyaIndex_congr ?_).symm
    exact
      { toFun := fun i ↦
          ⟨⟨⟨i.val, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
           i.isLt⟩
        invFun := fun x ↦ ⟨x.1.1.val, x.2⟩
        left_inv := fun i ↦ by ext; rfl
        right_inv := fun x ↦ by ext; rfl
        map_rel_iff' := by
          intro a b
          simp only [G, SimpleGraph.comap_adj, Function.Embedding.coe_subtype, Equiv.coe_fn_mk,
            SimpleGraph.pathGraph_adj] }
  have hR : hosoyaIndex (G.induce Sᶜ) = hosoyaIndex (SimpleGraph.pathGraph (m - 1 - k.val)) := by
    refine (hosoyaIndex_congr ?_).symm
    exact
      { toFun := fun i ↦
          ⟨⟨⟨k.val + 1 + i.val, by omega⟩,
            by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
           by change ¬(k.val + 1 + i.val < k.val); omega⟩
        invFun := fun x ↦ ⟨x.1.1.val - (k.val + 1), by
          have hxgt : ¬x.1.1.val < k.val := x.2
          have hxne : x.1.1.val ≠ k.val := fun h ↦ x.1.2 (Fin.ext h)
          omega⟩
        left_inv := fun i ↦ by ext; change k.val + 1 + i.val - (k.val + 1) = i.val; omega
        right_inv := fun x ↦ by
          ext
          have hxgt : ¬x.1.1.val < k.val := x.2
          have hxne : x.1.1.val ≠ k.val := fun h ↦ x.1.2 (Fin.ext h)
          change k.val + 1 + (x.1.1.val - (k.val + 1)) = x.1.1.val
          omega
        map_rel_iff' := by
          intro a b
          simp only [G, SimpleGraph.comap_adj, Function.Embedding.coe_subtype, Equiv.coe_fn_mk,
            SimpleGraph.pathGraph_adj]
          omega }
  have hL' : hosoyaIndex (G.induce S) = Nat.fib (k.val + 1) := by
    rw [hL, hosoyaIndex_eq_hosoyaMatchingIndex, hosoyaMatchingIndex_pathGraph]
  have hR' : hosoyaIndex (G.induce Sᶜ) = Nat.fib (m - k.val) := by
    rw [hR, hosoyaIndex_eq_hosoyaMatchingIndex, hosoyaMatchingIndex_pathGraph,
      show m - 1 - k.val + 1 = m - k.val by omega]
  convert congrArg₂ (· * ·) hL' hR'

/-- Attaching a leaf `v` to an endpoint (`0` or `m - 1`) of a path `G - v ≃g pathGraph m`
produces an isomorphism `G ≃g pathGraph (m + 1)`. -/
private lemma iso_pathGraph_of_leaf_at_endpoint {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u : V} (hvu : G.neighborFinset v = {u})
    {m : ℕ} (φ : G.induce {x : V | x ≠ v} ≃g SimpleGraph.pathGraph m)
    (hu : u ≠ v) (hend : (φ ⟨u, hu⟩).val = 0 ∨ (φ ⟨u, hu⟩).val + 1 = m) :
    Nonempty (G ≃g SimpleGraph.pathGraph (m + 1)) := by
  classical
  have hnb_iff : ∀ x : V, G.Adj v x ↔ x = u := fun x ↦ by
    rw [← G.mem_neighborFinset v x, hvu, Finset.mem_singleton]
  rcases hend with h0 | hlast
  · let e : V ≃ Fin (m + 1) :=
      { toFun := fun x ↦ if hx : x = v then ⟨0, by omega⟩ else (φ ⟨x, hx⟩).succ
        invFun := fun i ↦ if hi : i.val = 0 then v else (φ.symm ⟨i.val - 1, by omega⟩).1
        left_inv := fun x ↦ by
          by_cases hx : x = v
          · simp [hx]
          · simp only [hx, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, Nat.add_sub_cancel, Fin.eta, RelIso.symm_apply_apply]
        right_inv := fun i ↦ by
          by_cases hi : i.val = 0
          · simp only [hi, ↓reduceDIte]
            ext; exact hi.symm
          · simp only [hi, ↓reduceDIte]
            have hne : (φ.symm ⟨i.val - 1, by omega⟩).1 ≠ v := (φ.symm ⟨i.val - 1, by omega⟩).2
            simp only [hne, ↓reduceDIte, Subtype.coe_eta, RelIso.apply_symm_apply]
            ext; change (i.val - 1) + 1 = i.val; omega }
    refine ⟨{
      toEquiv := e
      map_rel_iff' := by
        intro x y
        change (SimpleGraph.pathGraph (m + 1)).Adj (e x) (e y) ↔ G.Adj x y
        dsimp only [e, Equiv.coe_fn_mk]
        by_cases hx : x = v <;> by_cases hy : y = v
        · subst hx hy; simp [SimpleGraph.irrefl]
        · subst hx
          simp only [↓reduceDIte, hy, SimpleGraph.pathGraph_adj, Fin.val_succ, hnb_iff]
          constructor
          · intro h
            have h0' : (φ ⟨y, hy⟩).val = 0 := by omega
            have hEq : φ ⟨y, hy⟩ = φ ⟨u, hu⟩ := Fin.ext (h0'.trans h0.symm)
            exact congrArg Subtype.val (φ.injective hEq)
          · rintro rfl
            omega
        · subst hy
          simp only [hx, ↓reduceDIte, SimpleGraph.pathGraph_adj, Fin.val_succ]
          rw [SimpleGraph.adj_comm, hnb_iff]
          constructor
          · intro h
            have h0' : (φ ⟨x, hx⟩).val = 0 := by omega
            have hEq : φ ⟨x, hx⟩ = φ ⟨u, hu⟩ := Fin.ext (h0'.trans h0.symm)
            exact congrArg Subtype.val (φ.injective hEq)
          · rintro rfl
            omega
        · simp only [hx, hy, ↓reduceDIte, SimpleGraph.pathGraph_adj, Fin.val_succ]
          have hφ := φ.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
          simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
            SimpleGraph.pathGraph_adj] at hφ
          rw [← hφ]
          omega
    }⟩
  · let e : V ≃ Fin (m + 1) :=
      { toFun := fun x ↦ if hx : x = v then ⟨m, by omega⟩ else (φ ⟨x, hx⟩).castSucc
        invFun := fun i ↦ if hi : i.val = m then v else (φ.symm ⟨i.val, by omega⟩).1
        left_inv := fun x ↦ by
          by_cases hx : x = v
          · simp [hx]
          · have hlt : (φ ⟨x, hx⟩).val < m := (φ ⟨x, hx⟩).isLt
            simp only [hx, ↓reduceDIte, Fin.val_castSucc, ne_of_lt hlt, Fin.eta,
              RelIso.symm_apply_apply]
        right_inv := fun i ↦ by
          by_cases hi : i.val = m
          · simp only [hi, ↓reduceDIte]
            ext; exact hi.symm
          · simp only [hi, ↓reduceDIte]
            have hne : (φ.symm ⟨i.val, by omega⟩).1 ≠ v := (φ.symm ⟨i.val, by omega⟩).2
            simp only [hne, ↓reduceDIte, Subtype.coe_eta, RelIso.apply_symm_apply]
            ext; rfl }
    refine ⟨{
      toEquiv := e
      map_rel_iff' := by
        intro x y
        change (SimpleGraph.pathGraph (m + 1)).Adj (e x) (e y) ↔ G.Adj x y
        dsimp only [e, Equiv.coe_fn_mk]
        by_cases hx : x = v <;> by_cases hy : y = v
        · subst hx hy; simp [SimpleGraph.irrefl]
        · subst hx
          simp only [↓reduceDIte, hy, SimpleGraph.pathGraph_adj, Fin.val_castSucc, hnb_iff]
          constructor
          · intro h
            have hl' : (φ ⟨y, hy⟩).val + 1 = m := by have := (φ ⟨y, hy⟩).isLt; omega
            have hEq : φ ⟨y, hy⟩ = φ ⟨u, hu⟩ := Fin.ext (by omega)
            exact congrArg Subtype.val (φ.injective hEq)
          · rintro rfl
            omega
        · subst hy
          simp only [hx, ↓reduceDIte, SimpleGraph.pathGraph_adj, Fin.val_castSucc]
          rw [SimpleGraph.adj_comm, hnb_iff]
          constructor
          · intro h
            have hl' : (φ ⟨x, hx⟩).val + 1 = m := by have := (φ ⟨x, hx⟩).isLt; omega
            have hEq : φ ⟨x, hx⟩ = φ ⟨u, hu⟩ := Fin.ext (by omega)
            exact congrArg Subtype.val (φ.injective hEq)
          · rintro rfl
            omega
        · simp only [hx, hy, ↓reduceDIte]
          have hφ := φ.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
          simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
            SimpleGraph.pathGraph_adj] at hφ ⊢
          simpa only [Fin.val_castSucc] using hφ
    }⟩

/-- Upper bound and path equality characterization for every acyclic graph on `n` vertices. -/
private lemma hosoyaIndex_le_fib_and_eq_iff (n : ℕ) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj],
      Fintype.card V = n → F.IsAcyclic →
      hosoyaIndex F ≤ Nat.fib (n + 1) ∧
      (1 ≤ n → hosoyaIndex F = Nat.fib (n + 1) → Nonempty (F ≃g SimpleGraph.pathGraph n)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ F _ hcard hacyc
    match n with
    | 0 =>
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
      have hempty : F.edgeFinset = ∅ := by ext e; exact IsEmpty.elim this e.out.1
      refine ⟨by rw [hosoyaIndex_of_edgeFinset_empty hempty]; decide, fun h1 _ ↦ by omega⟩
    | 1 =>
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      have huniq : ∀ x : V, x = v₀ := fun x ↦
        (Fintype.card_le_one_iff.mp (by omega : Fintype.card V ≤ 1)) x v₀
      have hempty : F.edgeFinset = ∅ := by
        ext e
        simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
        induction e using Sym2.ind with
        | _ a b => intro h; exact h.ne ((huniq a).trans (huniq b).symm)
      refine ⟨by rw [hosoyaIndex_of_edgeFinset_empty hempty]; decide, fun _ _ ↦ ⟨{
        toFun := fun _ ↦ ⟨0, by omega⟩
        invFun := fun _ ↦ v₀
        left_inv := fun x ↦ (huniq x).symm
        right_inv := fun i ↦ by ext; omega
        map_rel_iff' := by
          intro a b
          simp only [SimpleGraph.pathGraph_adj]
          constructor
          · intro h; omega
          · intro h; exact absurd ((huniq a).trans (huniq b).symm) h.ne
      }⟩⟩
    | m + 2 =>
      by_cases hiso : ∃ v : V, F.neighborFinset v = ∅
      · obtain ⟨v, hv⟩ := hiso
        have hcard' : Fintype.card {x : V // x ≠ v} = m + 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
        have hle := (ih (m + 1) (by omega) (F.induce {x : V | x ≠ v}) hcard'
          (isAcyclic_induce hacyc _)).1
        have hlt : Nat.fib (m + 1 + 1) < Nat.fib (m + 2 + 1) := by
          rw [show m + 1 + 1 = m + 2 by omega]
          exact fib_lt_succ_of_two_le (by omega)
        rw [hosoyaIndex_isolated hv]
        exact ⟨le_trans hle hlt.le, fun _ heq ↦ by omega⟩
      · push Not at hiso
        obtain ⟨v, u, hvu⟩ := exists_leaf_of_isAcyclic hacyc (by omega) hiso
        have hadj : F.Adj v u := (F.mem_neighborFinset v u).mp (by rw [hvu]; simp)
        have huv : u ≠ v := hadj.ne.symm
        have hcard1 : Fintype.card {x : V // x ≠ v} = m + 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
        have hcard2 : Fintype.card {x : V // x ≠ v ∧ x ≠ u} = m := by
          have hsub : Fintype.card {x : V // x ≠ v ∧ x ≠ u} =
              Fintype.card {x : V // x ∉ ({v, u} : Finset V)} := by
            refine Fintype.card_congr ?_
            exact Equiv.subtypeEquivRight fun x ↦ by simp
          rw [hsub, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair huv.symm, hcard]
          omega
        have ih1 := ih (m + 1) (by omega) (F.induce {x : V | x ≠ v}) hcard1
          (isAcyclic_induce hacyc _)
        have ih2 := ih m (by omega) (F.induce {x : V | x ≠ v ∧ x ≠ u}) hcard2
          (isAcyclic_induce hacyc _)
        have hrec := hosoyaIndex_leaf hvu
        have hfib : Nat.fib (m + 2 + 1) = Nat.fib (m + 1 + 1) + Nat.fib (m + 1) := by
          rw [show m + 2 + 1 = (m + 1) + 2 by omega, Nat.fib_add_two]
          omega
        refine ⟨by omega, fun _ heq ↦ ?_⟩
        have heq1 : hosoyaIndex (F.induce {x : V | x ≠ v}) = Nat.fib (m + 1 + 1) := by omega
        have heq2 : hosoyaIndex (F.induce {x : V | x ≠ v ∧ x ≠ u}) = Nat.fib (m + 1) := by omega
        obtain ⟨φ⟩ := ih1.2 (by omega) heq1
        let k : Fin (m + 1) := φ ⟨u, huv⟩
        by_cases hend : k.val = 0 ∨ k.val + 1 = m + 1
        · exact iso_pathGraph_of_leaf_at_endpoint hvu φ huv hend
        · push Not at hend
          have hk0 : 0 < k.val := by omega
          have hkm : k.val + 1 < m + 1 := by omega
          have hiso2 : F.induce {x : V | x ≠ v ∧ x ≠ u} ≃g
              (SimpleGraph.pathGraph (m + 1)).induce {y : Fin (m + 1) | y ≠ k} :=
            { toFun := fun x ↦
                ⟨φ ⟨x.1, x.2.1⟩, fun h ↦ x.2.2 (congrArg Subtype.val (φ.injective h))⟩
              invFun := fun y ↦ ⟨(φ.symm y.1).1, (φ.symm y.1).2, fun h ↦ y.2 (by
                have hEq : φ.symm y.1 = ⟨u, huv⟩ := Subtype.ext h
                simpa [k] using (congrArg φ hEq))⟩
              left_inv := fun x ↦ by ext; simp
              right_inv := fun y ↦ by ext; simp
              map_rel_iff' := by
                intro a b
                exact φ.map_rel_iff (a := ⟨a.1, a.2.1⟩) (b := ⟨b.1, b.2.1⟩) }
          have hval2 : hosoyaIndex (F.induce {x : V | x ≠ v ∧ x ≠ u}) =
              Nat.fib (k.val + 1) * Nat.fib (m + 1 - k.val) := by
            rw [hosoyaIndex_congr hiso2, hosoyaIndex_pathGraph_erase_interior k hkm]
          have hfib_split := fib_add_one_eq_add_mul k.val (m - k.val)
          have hsum_idx : k.val + (m - k.val) + 1 = m + 1 := by omega
          have hsub_idx : m - k.val + 1 = m + 1 - k.val := by omega
          rw [hsum_idx, hsub_idx] at hfib_split
          have hpos_a : 0 < Nat.fib k.val := Nat.fib_pos.mpr hk0
          have hpos_b : 0 < Nat.fib (m - k.val) := Nat.fib_pos.mpr (by omega)
          have hprod_pos : 0 < Nat.fib k.val * Nat.fib (m - k.val) :=
            Nat.mul_pos hpos_a hpos_b
          omega

/-- A tree on `n ≥ 4` vertices with no pair of disjoint edges is equal to `starGraph c`
for some center `c`. -/
private lemma eq_starGraph_of_no_disjoint_edges {n : ℕ} (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (hT : T.IsTree) (hn4 : 4 ≤ n)
    (hno_disj : ∀ e₁ ∈ T.edgeFinset, ∀ e₂ ∈ T.edgeFinset, ∃ x : Fin n, x ∈ e₁ ∧ x ∈ e₂) :
    ∃ c : Fin n, T = SimpleGraph.starGraph c := by
  have hedge : T.edgeFinset.card + 1 = n := by
    have hnc := hT.ncard_edgeSet_add_one
    rw [← SimpleGraph.coe_edgeFinset T, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hnc
    exact hnc
  obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < T.edgeFinset.card)
  obtain ⟨e₂, he₂, hne12⟩ := Finset.exists_mem_ne (by omega : 1 < T.edgeFinset.card) e₁
  obtain ⟨c, hc₁, hc₂⟩ := hno_disj e₁ he₁ e₂ he₂
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with
  | _ a₂ b₂ =>
  have he₁_adj : T.Adj a₁ b₁ := SimpleGraph.mem_edgeFinset.mp he₁
  have he₂_adj : T.Adj a₂ b₂ := SimpleGraph.mem_edgeFinset.mp he₂
  have hv₁_ex : ∃ v₁, v₁ ≠ c ∧ T.Adj c v₁ ∧ s(a₁, b₁) = s(c, v₁) := by
    simp only [Sym2.mem_iff] at hc₁
    rcases hc₁ with rfl | rfl
    · exact ⟨b₁, he₁_adj.ne.symm, he₁_adj, rfl⟩
    · exact ⟨a₁, he₁_adj.ne, he₁_adj.symm, Sym2.eq_swap⟩
  have hv₂_ex : ∃ v₂, v₂ ≠ c ∧ T.Adj c v₂ ∧ s(a₂, b₂) = s(c, v₂) := by
    simp only [Sym2.mem_iff] at hc₂
    rcases hc₂ with rfl | rfl
    · exact ⟨b₂, he₂_adj.ne.symm, he₂_adj, rfl⟩
    · exact ⟨a₂, he₂_adj.ne, he₂_adj.symm, Sym2.eq_swap⟩
  obtain ⟨v₁, hv₁c, hadj₁, heq₁⟩ := hv₁_ex
  obtain ⟨v₂, hv₂c, hadj₂, heq₂⟩ := hv₂_ex
  have hv₁₂ : v₁ ≠ v₂ := fun h ↦ hne12 (by rw [heq₁, heq₂, h])
  have hall_c : ∀ x y : Fin n, T.Adj x y → x = c ∨ y = c := by
    intro x y hxy
    by_contra hnc
    push Not at hnc
    have hmem : s(x, y) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
    obtain ⟨p, hp1, hp2⟩ := hno_disj s(x, y) hmem s(c, v₁) (heq₁ ▸ he₁)
    obtain ⟨q, hq1, hq2⟩ := hno_disj s(x, y) hmem s(c, v₂) (heq₂ ▸ he₂)
    simp only [Sym2.mem_iff] at hp1 hp2 hq1 hq2
    have hpv₁ : p = v₁ := hp2.resolve_left (by rintro rfl; rcases hp1 with rfl | rfl <;> tauto)
    have hqv₂ : q = v₂ := hq2.resolve_left (by rintro rfl; rcases hq1 with rfl | rfl <;> tauto)
    rw [hpv₁] at hp1
    rw [hqv₂] at hq1
    have hadj12 : T.Adj v₁ v₂ := by
      rcases hp1 with rfl | rfl <;> rcases hq1 with rfl | rfl
      · exact absurd rfl hv₁₂
      · exact hxy
      · exact hxy.symm
      · exact absurd rfl hv₁₂
    have hcl : T.IsNClique 3 ({c, v₁, v₂} : Finset (Fin n)) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hadj₁
        · exact hadj₂
        · exact hadj₁.symm
        · exact absurd rfl hab
        · exact hadj12
        · exact hadj₂.symm
        · exact hadj12.symm
        · exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem (by simp [hv₁c.symm, hv₂c.symm]),
          Finset.card_pair hv₁₂]
    exact hT.isAcyclic.cliqueFree_three {c, v₁, v₂} hcl
  refine ⟨c, ?_⟩
  ext x y
  rw [SimpleGraph.starGraph_adj]
  constructor
  · intro hxy
    exact ⟨hxy.ne, hall_c x y hxy⟩
  · rintro ⟨hne, rfl | rfl⟩
    · obtain ⟨wy⟩ := hT.connected.preconnected y x
      cases wy with
      | nil => exact absurd rfl hne.symm
      | cons hadj_yz _ =>
        rcases hall_c _ _ hadj_yz with hyx | hzx
        · exact absurd hyx hne.symm
        · exact (hzx ▸ hadj_yz).symm
    · obtain ⟨wx⟩ := hT.connected.preconnected x y
      cases wx with
      | nil => exact absurd rfl hne
      | cons hadj_xz _ =>
        rcases hall_c _ _ hadj_xz with hxy | hzy
        · exact absurd hxy hne
        · exact hzy ▸ hadj_xz

/-- Lower bound and star equality characterization for trees on `Fin n`. -/
private lemma hosoyaIndex_ge_card_and_star_iff {n : ℕ} (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (hT : T.IsTree) :
    n ≤ hosoyaIndex T ∧
      (4 ≤ n → (hosoyaIndex T = n ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) := by
  have hedge : T.edgeFinset.card + 1 = n := by
    have hnc := hT.ncard_edgeSet_add_one
    rw [← SimpleGraph.coe_edgeFinset T, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hnc
    exact hnc
  let singletons : Finset (Finset (Sym2 (Fin n))) :=
    T.edgeFinset.map ⟨({·}), Finset.singleton_injective⟩
  have hnot_empty : (∅ : Finset (Sym2 (Fin n))) ∉ singletons := by
    intro h
    rcases Finset.mem_map.mp h with ⟨e, _, he⟩
    exact Finset.singleton_ne_empty e he
  let base : Finset (Finset (Sym2 (Fin n))) := insert ∅ singletons
  have hbase_sub : base ⊆ matchingsFinset T := by
    intro M hM
    rcases Finset.mem_insert.mp hM with rfl | hM'
    · exact empty_mem_matchingsFinset T
    · rcases Finset.mem_map.mp hM' with ⟨e, he, rfl⟩
      exact singleton_mem_matchingsFinset he
  have hbase_card : base.card = n := by
    rw [Finset.card_insert_of_notMem hnot_empty, Finset.card_map]
    omega
  have hlo : n ≤ hosoyaIndex T := by
    have h : base.card ≤ hosoyaIndex T := Finset.card_le_card hbase_sub
    omega
  refine ⟨hlo, fun hn4 ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
  · have hno_disj : ∀ e₁ ∈ T.edgeFinset, ∀ e₂ ∈ T.edgeFinset,
        ∃ x : Fin n, x ∈ e₁ ∧ x ∈ e₂ := by
      intro e₁ he₁ e₂ he₂
      by_contra hno
      push Not at hno
      have hne : e₁ ≠ e₂ := by
        rintro rfl
        induction e₁ using Sym2.ind with
        | _ a b => exact hno a (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a b)
      have hpair : ({e₁, e₂} : Finset (Sym2 (Fin n))) ∈ matchingsFinset T := by
        rw [mem_matchingsFinset]
        refine ⟨Finset.insert_subset_iff.mpr ⟨he₁, Finset.singleton_subset_iff.mpr he₂⟩, ?_⟩
        intro f₁ hf₁ f₂ hf₂ hne' x hx₁ hx₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf₁ hf₂
        rcases hf₁ with rfl | rfl <;> rcases hf₂ with rfl | rfl
        · exact hne' rfl
        · exact hno x hx₁ hx₂
        · exact hno x hx₂ hx₁
        · exact hne' rfl
      have hnot_base : ({e₁, e₂} : Finset (Sym2 (Fin n))) ∉ base := by
        intro hmem
        have hcard2 : ({e₁, e₂} : Finset (Sym2 (Fin n))).card = 2 := Finset.card_pair hne
        rcases Finset.mem_insert.mp hmem with h0 | hmem'
        · rw [h0] at hcard2; simp at hcard2
        · rcases Finset.mem_map.mp hmem' with ⟨e, _, h1⟩
          rw [← h1] at hcard2; simp at hcard2
      have hle := Finset.card_le_card (Finset.insert_subset hpair hbase_sub)
      rw [Finset.card_insert_of_notMem hnot_base, hbase_card] at hle
      change n + 1 ≤ hosoyaIndex T at hle
      omega
    obtain ⟨c, hTeq⟩ := eq_starGraph_of_no_disjoint_edges T hT hn4 hno_disj
    exact ⟨c, ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := by intro x y; rw [hTeq]; rfl }⟩⟩
  · rintro ⟨c, ⟨φ⟩⟩
    exact (hosoyaIndex_congr φ).trans
      ((hosoyaIndex_eq_hosoyaMatchingIndex (SimpleGraph.starGraph c)).trans
        (hosoyaMatchingIndex_starGraph n c))

/-- For `n ∈ {1, 2, 3}`, `pathGraph n` is isomorphic to a star graph. -/
private lemma pathGraph_iso_star_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    ∃ c : Fin n, Nonempty (SimpleGraph.pathGraph n ≃g SimpleGraph.starGraph c) := by
  match n with
  | 1 =>
    refine ⟨⟨0, by omega⟩, ⟨{
      toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro a b
        simp only [Equiv.refl_apply, SimpleGraph.starGraph_adj, SimpleGraph.pathGraph_adj]
        omega
    }⟩⟩
  | 2 =>
    refine ⟨⟨0, by omega⟩, ⟨{
      toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro a b
        simp only [Equiv.refl_apply, SimpleGraph.starGraph_adj, SimpleGraph.pathGraph_adj,
          Fin.ext_iff]
        omega
    }⟩⟩
  | 3 =>
    refine ⟨⟨1, by omega⟩, ⟨{
      toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro a b
        simp only [Equiv.refl_apply, SimpleGraph.starGraph_adj, SimpleGraph.pathGraph_adj,
          Fin.ext_iff]
        omega
    }⟩⟩

/-- **Hosoya's $Z$-index tree extremality theorem.** For every tree $T$ on the vertex set
$\{0, \dots, n - 1\}$, so that $n \ge 1$,

$$n \le Z(T) \le F_{n+1},$$

where $Z$ is the Hosoya index, the number of matchings of $T$ with the empty one included, and
$F_{n+1}$ is the Fibonacci number with $F_0 = 0$ and $F_1 = 1$. For $n \ge 4$, equality on the
left holds if and only if $T$ is isomorphic to a star $K_{1,n-1}$, and equality on the right if
and only if $T$ is isomorphic to the path $P_n$ on $0, \dots, n - 1$. For $n \le 3$, $T$ is
isomorphic both to a star $K_{1,n-1}$ and to $P_n$, and both bounds are equalities.

Source: S. Wagner and I. Gutman, *Maxima and minima of the Hosoya index and the Merrifield-Simmons
index: a survey of results and techniques*, Acta Applicandae Mathematicae 112(3) (2010) 323–346,
https://doi.org/10.1007/s10440-010-9575-5; read in the authors' preprint (Section 2.2, Theorem 2,
with the convention stated at the start of Section 2 that the extremal graphs of its theorems
are unique unless stated otherwise), which states that among trees on $n$ vertices the star
minimizes and the path maximizes $Z$, crediting I. Gutman (1977) and I. Gutman and O. E. Polansky
(1986). The source does not state the case $n \le 3$. -/
public theorem extremal_hosoyaMatchingIndex_of_isTree (n : ℕ) (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (hT : T.IsTree) :
    n ≤ hosoyaMatchingIndex T ∧ hosoyaMatchingIndex T ≤ Nat.fib (n + 1) ∧
      (4 ≤ n → (hosoyaMatchingIndex T = n ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (4 ≤ n → (hosoyaMatchingIndex T = Nat.fib (n + 1) ↔
        Nonempty (T ≃g SimpleGraph.pathGraph n))) ∧
      (n ≤ 3 → (∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
        Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
        hosoyaMatchingIndex T = n ∧ hosoyaMatchingIndex T = Nat.fib (n + 1)) := by
  have hn1 : 1 ≤ n := by
    have : Nonempty (Fin n) := hT.connected.nonempty
    exact (Fintype.card_pos_iff.mpr this).trans_eq (Fintype.card_fin n)
  rw [← hosoyaIndex_eq_hosoyaMatchingIndex]
  obtain ⟨hlo, hstar_iff⟩ := hosoyaIndex_ge_card_and_star_iff T hT
  obtain ⟨hhi, hpath_imp⟩ :=
    hosoyaIndex_le_fib_and_eq_iff n T (Fintype.card_fin n) hT.isAcyclic
  refine ⟨hlo, hhi, hstar_iff, fun hn4 ↦ ⟨hpath_imp hn1, ?_⟩, fun hn3 ↦ ?_⟩
  · rintro ⟨φ⟩
    rw [hosoyaIndex_congr φ, hosoyaIndex_eq_hosoyaMatchingIndex, hosoyaMatchingIndex_pathGraph]
  · have hfib_eq : Nat.fib (n + 1) = n := by
      interval_cases n <;> decide
    have heq_n : hosoyaIndex T = n := by omega
    have heq_fib : hosoyaIndex T = Nat.fib (n + 1) := by omega
    obtain ⟨φ⟩ := hpath_imp hn1 heq_fib
    obtain ⟨c, ⟨ψ⟩⟩ := pathGraph_iso_star_of_le_three hn1 hn3
    exact ⟨⟨c, ⟨φ.trans ψ⟩⟩, ⟨φ⟩, heq_n, heq_fib⟩

end TreeExtremality

end WantedExt.Chemistry.ChemicalGraphTheory
