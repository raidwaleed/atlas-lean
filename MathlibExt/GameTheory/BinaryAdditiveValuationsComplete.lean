/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import MathlibExt.GameTheory.FairDivision.Indivisible

/-!
# Binary additive valuations

Desired-good counts and the bipartite incidence representation in the existing fair-division
model.
-/

namespace MathlibExt.GameTheory.FairDivision.Indivisible

@[expose] public section

/-- An additive valuation profile is binary (dichotomous) if every singleton value is zero
or one. -/
def IsBinary {ι γ : Type*} (v : ι → γ → ℝ) : Prop :=
  ∀ i g, v i g = 0 ∨ v i g = 1

open Classical in
/-- The goods that agent `i` values at one. -/
noncomputable def desiredGoods {ι γ : Type*} [Fintype γ] (v : ι → γ → ℝ)
    (i : ι) : Finset γ :=
  Finset.univ.filter (fun g => v i g = 1)

set_option linter.unusedFintypeInType false in
open Classical in
/-- **Binary additive valuations and their incidence representation.** For finite agents and
goods, binary singleton valuations are nonnegative, and the existing additive `bundleValue`
equals the number of desired goods in a bundle. Under any allocation, the existing `value`
counts the desired goods received. Equivalently, the profile is represented by a unique simple
graph on agents and goods with edges only between the two sides: an agent and a good are
adjacent exactly when the good is desired, and singleton values are the edge indicators.

Sources: D. Halpern, A. D. Procaccia, A. Psomas, and N. Shah, *Fair Division with Binary
Valuations: One Rule to Rule Them All*, WINE 2020, arXiv:2007.06073; A. Darmann and J. Schauer,
*Maximizing Nash product social welfare in allocating indivisible goods*, European Journal of
Operational Research 247(2) (2015). -/
public theorem binaryAdditiveValuations_iff {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq ι] [DecidableEq γ] (v : ι → γ → ℝ) :
    IsBinary v ↔
      (∀ i g, 0 ≤ v i g) ∧
      (∀ (i : ι) (S : Finset γ),
        bundleValue v i S = ((S ∩ desiredGoods v i).card : ℝ)) ∧
      (∀ (A : γ → ι) (i : ι),
        value v A i = (((bundle A i) ∩ desiredGoods v i).card : ℝ)) ∧
      ∃! G : SimpleGraph (ι ⊕ γ),
        G ≤ completeBipartiteGraph ι γ ∧
        ∀ (i : ι) (g : γ),
          (G.Adj (Sum.inl i) (Sum.inr g) ↔ g ∈ desiredGoods v i) ∧
          v i g = if G.Adj (Sum.inl i) (Sum.inr g) then 1 else 0 := by
  constructor
  · intro hbin
    have hnonneg : ∀ i g, 0 ≤ v i g := fun i g => by
      rcases hbin i g with h0 | h1
      · rw [h0]
      · rw [h1]; exact zero_le_one
    have hbundle : ∀ (i : ι) (S : Finset γ),
        bundleValue v i S = ((S ∩ desiredGoods v i).card : ℝ) := by
      intro i S
      unfold bundleValue
      have hEq : S ∩ desiredGoods v i = S.filter (fun g => v i g = 1) := by
        ext g
        simp [desiredGoods]
      rw [hEq]
      have hsum : ∑ g ∈ S, v i g = ∑ g ∈ S.filter (fun g => v i g = 1), (1 : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun g _ => ?_
        rcases hbin i g with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨hnonneg, hbundle, fun A i => hbundle i (bundle A i), ?_⟩
    let G0 : SimpleGraph (ι ⊕ γ) :=
      { Adj := fun x y =>
          match x, y with
          | Sum.inl i, Sum.inr g => g ∈ desiredGoods v i
          | Sum.inr g, Sum.inl i => g ∈ desiredGoods v i
          | Sum.inl _, Sum.inl _ => False
          | Sum.inr _, Sum.inr _ => False
        symm := ⟨fun x y hAdj => by
          rcases x with i | g <;> rcases y with j | h <;> exact hAdj⟩
        loopless := ⟨fun x hAdj => by
          rcases x with i | g <;> exact hAdj⟩ }
    refine ⟨G0, ⟨?_, ?_⟩, ?_⟩
    · rintro (i | g) (j | h) hAdj
      · exact hAdj.elim
      · simp [completeBipartiteGraph]
      · simp [completeBipartiteGraph]
      · exact hAdj.elim
    · intro i g
      refine ⟨Iff.rfl, ?_⟩
      rcases hbin i g with h0 | h1
      · simp [G0, desiredGoods, h0]
      · simp [G0, desiredGoods, h1]
    · intro G ⟨hGle, hGadj⟩
      ext x y
      rcases x with i | g <;> rcases y with j | h
      · exact iff_of_false (fun hAdj => by simpa [completeBipartiteGraph] using hGle hAdj) id
      · exact (hGadj i h).1
      · rw [G.adj_comm, G0.adj_comm]
        exact (hGadj j g).1
      · exact iff_of_false (fun hAdj => by simpa [completeBipartiteGraph] using hGle hAdj) id
  · rintro ⟨_, _, _, G, ⟨_, hGadj⟩, _⟩ i g
    have hval := (hGadj i g).2
    by_cases hAdj : G.Adj (Sum.inl i) (Sum.inr g)
    · right; simpa [hAdj] using hval
    · left; simpa [hAdj] using hval

end

end MathlibExt.GameTheory.FairDivision.Indivisible
