/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TaxonDeletionComplete
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Tests for `geneTreeProb_restrictClusters` (Nute et al. 2018, Lemma 2)

Positive nonzero tests on 3-species and 4-species model trees (including branch-length addition
when suppressing a degree-2 internal vertex), plus a negative boundary test showing that
omitting the `restrictTree Y T = some T'` hypothesis (using the un-summed branch length) breaks
the equality.
-/

@[expose] public section

open Finset MeasureTheory

namespace DomainsTest.Biology.PopulationGenetics.TaxonDeletionComplete

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Domains.Biology.PopulationGenetics.TaxonDeletion
open WantedExt.Biology.PopulationGenetics.TaxonDeletionWanted

private theorem integral_randomJoining_ratCast {m : ℕ} (f : RankedHistory m → ℚ) :
    ∫ h, (f h : ℝ) ∂randomJoining m =
      (((∑ h : RankedHistory m, f h) / (∏ k ∈ Icc 2 m, k.choose 2 : ℕ) : ℚ) : ℝ) := by
  rw [integral_fintype (.of_finite)]
  simp only [Measure.real, randomJoining_singleton_eq_inv, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul, Finset.mul_sum]
  push_cast
  rfl

private theorem ite_one_zero_ratCast (P : Prop) [Decidable P] :
    (if P then (1 : ℝ) else 0) = ((if P then (1 : ℚ) else 0 : ℚ) : ℝ) := by
  split_ifs <;> simp

/-- Helper: exact matching-cherry probability `1 - (2/3) e^{-t}` for the 3-taxon subtree on
leaves `{0, 1, 3} ⊆ Fin 4` with internal branch length `t`. -/
private theorem geneTreeProb_cherry013 (t : ℝ) :
    geneTreeProb
      (SpeciesTree.node (.node (.leaf 0) (.leaf 1) t) (.leaf 3) 0 : SpeciesTree 4)
      (· = {{0}, {1}, {3}, {0, 1}, {0, 1, 3}}) =
      1 - 2 / 3 * Real.exp (-t) := by
  simp only [geneTreeProb, exitLaw, branchStep]
  rw [show Icc 1 (1 + 1) = {1, 2} by decide, sum_pair (by decide)]
  simp only [ite_one_zero_ratCast, integral_randomJoining_ratCast]
  have key : ∀ a b : ℚ, a = 1 → b = 1 / 3 →
      tavareProb 2 1 t * (a : ℝ) + tavareProb 2 2 t * (b : ℝ) = 1 - 2 / 3 * Real.exp (-t) := by
    rintro _ _ rfl rfl
    rw [tavareProb_two_one, tavareProb_two_two]
    push_cast
    ring
  exact key _ _ (by decide +kernel) (by decide +kernel)

/-- Positive nonzero test (3 species restricted to 2): deleting taxon `2` from `triple 1` yields
the 2-taxon cherry `(0, 1)`, so restricting any gene tree to `{0, 1}` gives `{{0}, {1}, {0, 1}}`
with probability `1`. -/
example :
    geneTreeProb (triple 1) (fun G => restrictClusters {0, 1} G = {{0}, {1}, {0, 1}}) = 1 := by
  have hT : Admissible (triple 1) :=
    ⟨by decide, ⟨trivial, trivial, by norm_num⟩, trivial⟩
  have hY : restrictTree {0, 1} (triple 1) = some (.node (.leaf 0) (.leaf 1) (1 + 0)) := by
    simp [restrictTree, triple, addRootLength]
  rw [geneTreeProb_restrictClusters hT hY (· = {{0}, {1}, {0, 1}})]
  simp only [geneTreeProb, exitLaw, ite_one_zero_ratCast, integral_randomJoining_ratCast]
  have h : ∀ a : ℚ, a = 1 → (a : ℝ) = 1 := by rintro _ rfl; simp
  exact h _ (by decide +kernel)

/-- Positive nonzero test (4 species restricted to 3, with branch-length addition): restricting
`caterpillar 1 2` to `{0, 1, 3}` suppresses the ancestor of `{0, 1, 2}` and adds its branch
lengths `2 + 1 = 3`, giving matching-cherry probability `1 - (2/3) e^{-3} ∈ (0, 1)`. -/
example :
    geneTreeProb (caterpillar 1 2)
      (fun G => restrictClusters {0, 1, 3} G = {{0}, {1}, {3}, {0, 1}, {0, 1, 3}}) =
      1 - 2 / 3 * Real.exp (-3) := by
  have hT : Admissible (caterpillar 1 2) :=
    ⟨by decide, ⟨⟨trivial, trivial, by norm_num⟩, trivial, by norm_num⟩, trivial⟩
  have hY : restrictTree {0, 1, 3} (caterpillar 1 2) =
      some (.node (.node (.leaf 0) (.leaf 1) (2 + 1)) (.leaf 3) 0) := by
    simp [restrictTree, caterpillar, addRootLength]
  rw [geneTreeProb_restrictClusters hT hY (· = {{0}, {1}, {3}, {0, 1}, {0, 1, 3}}),
    geneTreeProb_cherry013]
  norm_num

/-- Negative boundary test: omitting `hY : restrictTree Y T = some T'` breaks the identity.
On the same `Admissible` tree `caterpillar 1 2` and taxon subset `{0, 1, 3}`, using the
un-summed internal branch length `2` instead of `2 + 1 = 3` gives a strictly different
probability (`1 - (2/3) e^{-3} ≠ 1 - (2/3) e^{-2}`). -/
example :
    geneTreeProb (caterpillar 1 2)
      (fun G => restrictClusters {0, 1, 3} G = {{0}, {1}, {3}, {0, 1}, {0, 1, 3}}) ≠
    geneTreeProb
      (SpeciesTree.node (.node (.leaf 0) (.leaf 1) 2) (.leaf 3) 0 : SpeciesTree 4)
      (· = {{0}, {1}, {3}, {0, 1}, {0, 1, 3}}) := by
  have hT : Admissible (caterpillar 1 2) :=
    ⟨by decide, ⟨⟨trivial, trivial, by norm_num⟩, trivial, by norm_num⟩, trivial⟩
  have hY : restrictTree {0, 1, 3} (caterpillar 1 2) =
      some (.node (.node (.leaf 0) (.leaf 1) (2 + 1)) (.leaf 3) 0) := by
    simp [restrictTree, caterpillar, addRootLength]
  rw [geneTreeProb_restrictClusters hT hY (· = {{0}, {1}, {3}, {0, 1}, {0, 1, 3}}),
    geneTreeProb_cherry013, geneTreeProb_cherry013]
  intro h
  have hexp : Real.exp (-(2 + 1)) = Real.exp (-2) := by
    apply mul_left_cancel₀ (show (2 / 3 : ℝ) ≠ 0 by norm_num)
    linarith
  have hval := Real.exp_injective hexp
  norm_num at hval

end DomainsTest.Biology.PopulationGenetics.TaxonDeletionComplete
