/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ShortestAugmentingPathPhaseBoundComplete

namespace MathlibExt.Combinatorics.Matching.ShortestAugmentingPathPhaseBoundCompleteTest

open MetaMathlibExt SimpleGraph
open scoped symmDiff

/-- Positive test on `K₂` (`Fin 2`, `N = {s(0, 1)}`, nonzero matching number `s = 1`):
`shortest_augmenting_path_phase_bound` applies and yields termination at `t ≤ 2`. -/
example :
    let N : Finset (Sym2 (Fin 2)) := {s(0, 1)}
    let M : ℕ → Finset (Sym2 (Fin 2)) := fun i => if i = 0 then ∅ else {s(0, 1)}
    (∃ t : ℕ, t ≤ Nat.ceil (Real.sqrt (N.card : ℝ)) + Nat.floor (Real.sqrt (N.card : ℝ)) ∧
      (M t).card = N.card ∧ ∀ i, t ≤ i → M i = M t) := by
  intro N M
  let G : SimpleGraph (Fin 2) := ⊤
  have hNG : ∀ e ∈ N, e ∈ G.edgeSet := by
    intro e he
    simp only [N, Finset.mem_singleton] at he
    subst he
    simp [G]
  have hN : ∀ e₁ ∈ N, ∀ e₂ ∈ N, e₁ ≠ e₂ → ∀ v : Fin 2, v ∈ e₁ → v ∉ e₂ := by
    intro e₁ he₁ e₂ he₂ hne
    simp only [N, Finset.mem_singleton] at he₁ he₂
    exact (hne (he₁.trans he₂.symm)).elim
  have hmax : ∀ N' : Finset (Sym2 (Fin 2)), (∀ e ∈ N', e ∈ G.edgeSet) →
      (∀ e₁ ∈ N', ∀ e₂ ∈ N', e₁ ≠ e₂ → ∀ v : Fin 2, v ∈ e₁ → v ∉ e₂) → N'.card ≤ N.card := by
    intro N' hN'G _
    have hsub : N' ⊆ N := by
      intro e he
      have hG := hN'G e he
      induction e using Sym2.ind with
      | _ a b =>
        fin_cases a <;> fin_cases b <;> simp [G, N] at hG ⊢
    exact Finset.card_le_card hsub
  have hMG : ∀ i, ∀ e ∈ M i, e ∈ G.edgeSet := by
    intro i e he
    by_cases hi : i = 0
    · simp [M, hi] at he
    · simp only [M, hi, ↓reduceIte] at he
      exact hNG e he
  have hM : ∀ i, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → ∀ v : Fin 2, v ∈ e₁ → v ∉ e₂ := by
    intro i e₁ he₁ e₂ he₂ hne
    by_cases hi : i = 0
    · simp [M, hi] at he₁
    · simp only [M, hi, ↓reduceIte] at he₁ he₂
      exact hN e₁ he₁ e₂ he₂ hne
  have hphase : ∀ i, IsShortestAugmentingPhase G (M i) (M (i + 1)) := by
    intro i
    cases i with
    | zero =>
      let w : G.Walk (0 : Fin 2) (1 : Fin 2) := Walk.cons (by decide : G.Adj 0 1) Walk.nil
      have hw : IsShortestAugmentingWalk (M 0) w := by
        refine ⟨⟨by decide, by decide, by simp [M], by simp [M], by simp [w], by simp [w]⟩, ?_⟩
        intro a b q hq
        exact hq.2.2.2.2.2
      refine ⟨1, fun _ => ⟨0, 1, w⟩, fun _ => hw, fun i j hij => (hij (Subsingleton.elim i j)).elim,
        ?_, ?_⟩
      · intro u v p hp
        refine ⟨0, ?_⟩
        intro hdisj
        have hu : u ∈ p.support := p.start_mem_support
        have huw : u ∈ w.support := by fin_cases u <;> simp [w]
        exact hdisj hu huw
      · ext e
        simp [M, w, Finset.mem_symmDiff]
    | succ i =>
      refine ⟨0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, ?_, ?_⟩
      · intro u v p hp
        exfalso
        have hu : u ∉ (s((0 : Fin 2), (1 : Fin 2))) := hp.1.2.2.1 _ (by simp [M])
        fin_cases u <;> simp at hu
      · simp only [M, Nat.succ_ne_zero, ↓reduceIte, Finset.univ_eq_empty, Finset.biUnion_empty]
        exact (symmDiff_bot _).symm
  exact (shortest_augmenting_path_phase_bound G N hNG hN hmax M hMG hM rfl hphase).2.1

/-- Negative boundary test: when a phase augments along a non-maximal family of vertex-disjoint
shortest augmenting walks on two disjoint edges `0-1` and `2-3`, strict length increase fails
(`p₁.length = 1` and `p₂.length = 1` while `p₂` remains augmenting for `M₁`). -/
example :
    let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b =>
      (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)
    let M₀ : Finset (Sym2 (Fin 4)) := ∅
    let M₁ : Finset (Sym2 (Fin 4)) := {s(0, 1)}
    let p₁ : G.Walk (0 : Fin 4) (1 : Fin 4) := Walk.cons (by simp [G]) Walk.nil
    let p₂ : G.Walk (2 : Fin 4) (3 : Fin 4) := Walk.cons (by simp [G]) Walk.nil
    IsShortestAugmentingWalk M₀ p₁ ∧ IsAugmentingWalk M₁ p₂ ∧ ¬ (p₁.length < p₂.length) := by
  intro G M₀ M₁ p₁ p₂
  refine ⟨?_, ?_, by simp [p₁, p₂]⟩
  · refine ⟨⟨by decide, by decide, by simp [M₀], by simp [M₀], by simp [p₁], by simp [p₁]⟩, ?_⟩
    intro a b q hq
    exact hq.2.2.2.2.2
  · refine ⟨by decide, by decide, ?_, ?_, by simp [p₂], by simp [p₂]⟩
    · intro e he; simp only [M₁, Finset.mem_singleton] at he; subst he; decide
    · intro e he; simp only [M₁, Finset.mem_singleton] at he; subst he; decide

end MathlibExt.Combinatorics.Matching.ShortestAugmentingPathPhaseBoundCompleteTest
