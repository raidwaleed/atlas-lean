/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.TwoLabelTreeEdits

/-!
# **Mixed path trees and shared splits.**

The center traces use one flip for diameters three and four; the odd example realizes both
labels. A pair with a shared internal split exercises the two distinct maximal pieces.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 4, 6–7 and Theorems 1–2) (not read; unverified)][briand2020labeledRF].
-/

namespace DomainsTest.Biology.Phylogenetics.MixedTreeContraction

open WantedExt.Biology.Phylogenetics.LabeledRobinsonFoulds (Tree)
open WantedExt.Biology.Phylogenetics.LabeledRobinsonFoulds.Tree (δ editGraph)
open Domains.Biology.Phylogenetics.MixedTreeContraction (Reduction)
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA (internalClusters)
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy isHierarchy_completion)

private abbrev L : Finset (Fin 4) := Finset.univ
private abbrev A : Finset (Fin 4) := {0, 1}
private abbrev B : Finset (Fin 4) := {0, 1, 2}

private def pathTree (family ones : Finset (Finset (Fin 4)))
    (h₁ : ∀ C ∈ family, C.Nonempty ∧ C ⊆ L)
    (h₂ : ∀ C ∈ family, ∀ D ∈ family, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) : Tree L Bool where
  clusters := insert L (family ∪ L.image ({·}))
  hierarchy := isHierarchy_completion (by decide) h₁ h₂
  label C := if C ∈ insert L (family ∪ L.image ({·})) ∧ 2 ≤ C.card then
    some (decide (C ∈ ones)) else none
  labeled C := by split <;> simp_all

private abbrev evenTree := pathTree {A, B} {B} (by decide) (by decide)
private abbrev evenFlipped := pathTree {A, B} ∅ (by decide) (by decide)
private abbrev midFalse := pathTree {A} ∅ (by decide) (by decide)
private abbrev midTrue := pathTree {A} {A, L} (by decide) (by decide)
private abbrev oddTree := pathTree {A} {L} (by decide) (by decide)
private abbrev starFalse := pathTree ∅ ∅ (by decide) (by decide)
private abbrev starTrue := pathTree ∅ {L} (by decide) (by decide)

private theorem switchEven : evenTree.Flips evenFlipped := by
  refine ⟨rfl, B, by decide, ?_⟩
  decide

private theorem contractMiddle : evenFlipped.Contracts B midFalse := by
  refine ⟨by decide, ⟨L, ⟨by decide, ?_⟩, by decide⟩, by decide, ?_⟩
  · change ∀ D, D ∈ evenFlipped.clusters ∧ B ⊂ D → L ⊆ D
    decide
  · decide

private theorem contractFalse : midFalse.Contracts A starFalse := by
  refine ⟨by decide, ⟨L, ⟨by decide, ?_⟩, by decide⟩, by decide, ?_⟩
  · change ∀ D, D ∈ midFalse.clusters ∧ A ⊂ D → L ⊆ D
    decide
  · decide

private theorem switchLow : oddTree.Flips midTrue := by
  refine ⟨rfl, A, by decide, ?_⟩
  decide

private theorem switchHigh : oddTree.Flips midFalse := by
  refine ⟨rfl, L, by decide, ?_⟩
  decide

private theorem contractTrue : midTrue.Contracts A starTrue := by
  refine ⟨by decide, ⟨L, ⟨by decide, ?_⟩, by decide⟩, by decide, ?_⟩
  · change ∀ D, D ∈ midTrue.clusters ∧ A ⊂ D → L ⊆ D
    decide
  · decide

open Domains.Biology.Phylogenetics.MixedTreeContraction
open scoped ENat

example : Mixed evenTree ∧ diameter evenTree = 4 ∧ centers evenTree = {B} := by
  unfold Mixed
  decide

example : Mixed oddTree ∧ diameter oddTree = 3 ∧ centers oddTree = {A, L} := by
  unfold Mixed
  decide

private theorem even_run : ContractTree evenTree starFalse 1 2 := by
  exact .round (v := B) (k := 2) (by decide) (by decide) switchEven (by decide)
    (.contract contractMiddle (.contract contractFalse (.nil _))) (by decide) (.star (by decide))

private theorem odd_false : ContractTree oddTree starFalse 1 1 := by
  exact .round (v := L) (k := 1) (by decide) (by decide) switchHigh (by decide)
    (.contract contractFalse (.nil _)) (by decide) (.star (by decide))

private theorem odd_true : ContractTree oddTree starTrue 1 1 := by
  exact .round (v := A) (k := 1) (by decide) (by decide) switchLow (by decide)
    (.contract contractTrue (.nil _)) (by decide) (.star (by decide))

example : ContractTree evenTree starFalse ((diameter evenTree + 1) / 2 - 1) 2 := even_run

example : ContractTree oddTree starFalse ((diameter oddTree + 1) / 2 - 1) 1 ∧
    ContractTree oddTree starTrue ((diameter oddTree + 1) / 2 - 1) 1 ∧
    starFalse.label L = some false ∧ starTrue.label L = some true :=
  ⟨odd_false, odd_true, rfl, rfl⟩

private theorem odd_lower : (2 : ℕ∞) ≤ δ oddTree starFalse := by
  apply le_trans _ (disagreement_bound oddTree starFalse)
  have incl : ({A, L} : Finset _) ⊆ disagreements oddTree starFalse := by
    intro C hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    unfold disagreements
    simp only [Finset.mem_filter, Finset.mem_union]
    rcases hc with rfl | rfl <;> decide
  have card := Finset.card_le_card incl
  exact Nat.cast_le.mpr card

example : δ oddTree starFalse = 2 ∧ (2 : ℕ∞) ≤ 2 * δ oddTree starFalse := by
  obtain ⟨w, hw⟩ := reduction_walk (greedy_edits odd_false).1
  have upper := w.edist_le
  rw [hw] at upper
  have exactCost := le_antisymm upper odd_lower
  change δ oddTree starFalse = 2 at exactCost
  rw [exactCost]
  decide

private abbrev incompatible : Finset (Fin 4) := {0, 2}
private abbrev otherTree := pathTree {incompatible} {L} (by decide) (by decide)
private abbrev otherFlipped := pathTree {incompatible} {incompatible, L} (by decide) (by decide)

private theorem other_run : ContractTree otherTree starTrue 1 1 := by
  have flip : otherTree.Flips otherFlipped := ⟨rfl, incompatible, by decide, by decide⟩
  have con : otherFlipped.Contracts incompatible starTrue := by
    refine ⟨by decide, ⟨L, ⟨by decide, ?_⟩, by decide⟩, by decide, by decide⟩
    change ∀ D, D ∈ otherFlipped.clusters ∧ incompatible ⊂ D → L ⊆ D
    decide
  exact .round (v := incompatible) (k := 1) (by decide) (by decide) flip (by decide)
    (.contract con (.nil _)) (by decide) (.star (by decide))

example : ∃ w : (editGraph L Bool).Walk oddTree otherTree,
    w.length = 4 ∧ (w.length : ℕ∞) ≤ 2 * δ oddTree otherTree := by
  obtain ⟨wl, hl⟩ := reduction_walk (greedy_edits odd_true).1
  obtain ⟨wr, hr⟩ := reduction_walk (greedy_edits other_run).1
  have incl : ({A, incompatible} : Finset _) ⊆ disagreements oddTree otherTree := by
    intro C hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    unfold disagreements
    simp only [Finset.mem_filter, Finset.mem_union]
    rcases hc with rfl | rfl <;> decide
  have low : (2 : ℕ∞) ≤ δ oddTree otherTree :=
    (Nat.cast_le.mpr (Finset.card_le_card incl)).trans (disagreement_bound oddTree otherTree)
  have four : (wl.append wr.reverse).length = 4 := by simp [hl, hr]
  refine ⟨_, four, ?_⟩
  rw [four]
  exact mul_le_mul_right low 2


private abbrev sharedTarget := pathTree {incompatible, B} {L, B} (by decide) (by decide)
private abbrev boundaryFan : Finset (Finset (Fin 4)) := {L, B, {3}}
private abbrev leftBlock : Finset (Finset (Fin 4)) := {B, A, {0}, {1}, {2}}
private abbrev rightBlock : Finset (Finset (Fin 4)) := {B, incompatible, {0}, {1}, {2}}

example : δ midFalse otherTree = δ starFalse otherTree + 1 :=
  monochrome_bad_distance (by decide) contractFalse

example : componentPairs evenTree sharedTarget =
    {(boundaryFan, boundaryFan), (leftBlock, rightBlock)} := by decide

example : Maximal (evenTree.BadSubtree sharedTarget) leftBlock ∧
    Maximal (sharedTarget.BadSubtree evenTree) rightBlock ∧
    leftBlock ∩ sharedTarget.clusters = rightBlock ∩ evenTree.clusters :=
  mem_componentPairs_iff.mp (by decide)

example : ∃ (V W : Tree L Bool) (n : ℕ), B ∈ V.clusters ∩ W.clusters ∧
    PairedSchedule V W (componentPairs V W) n ∧
    ∃ w : (editGraph L Bool).Walk evenTree sharedTarget,
      w.length = (monochromeBad evenTree sharedTarget).card +
        (monochromeBad sharedTarget evenTree).card + n ∧
        (w.length : ℕ∞) ≤ 2 * δ evenTree sharedTarget := by
  obtain ⟨V, W, n, _, _, _, _, common, _, _, _, schedule, w, len, bound⟩ :=
    labeled_edit_two_approx evenTree sharedTarget
  exact ⟨V, W, n, common ▸ (by decide : B ∈ evenTree.clusters ∩ sharedTarget.clusters),
    schedule, w, len, bound⟩

open Domains.Biology.Phylogenetics.TwoLabelTreeEdits

private noncomputable def numbered : Bool ≃ Fin 2 := Fintype.equivOfCardEq (by decide)

example : ∃ w : (editGraph L (Fin 2)).Walk
    (recode numbered evenTree) (recode numbered sharedTarget),
    (w.length : ℕ∞) ≤ 2 * δ (recode numbered evenTree) (recode numbered sharedTarget) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, w, _, bound⟩ :=
    two_approximation (by decide) (recode numbered evenTree) (recode numbered sharedTarget)
  exact ⟨w, bound⟩

end DomainsTest.Biology.Phylogenetics.MixedTreeContraction
