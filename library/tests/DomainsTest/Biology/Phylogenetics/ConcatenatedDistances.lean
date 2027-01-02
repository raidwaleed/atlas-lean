/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.ConcatenatedDistances
import Domains.Biology.Phylogenetics.RootedDecoder
import Domains.Biology.Phylogenetics.QuartetDecoder
import all Domains.Biology.Phylogenetics.AlignmentRecovery
import all Domains.Biology.Phylogenetics.MetalEdgeLengths
import Domains.Biology.Phylogenetics.MarkedPairProjection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import all Domains.Biology.Phylogenetics.CoalescentPairPaths

/-!
**Clock and non-clock pair paths.** The clock triple has three contemporaneous leaves; its
outgroup pairs traverse four coalescent time units, twice the cherry path. The quartet
has different pendant mutation rates although all four leaves have the same age.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorems 1 and 3; concrete parameter choices for these examples.
-/

noncomputable section

open Domains.Biology.Phylogenetics.StochasticFarris (SpeciesPhylogeny)
open Domains.Biology.Phylogenetics.ConcatenatedDistances
open Domains.Biology.Phylogenetics.CoalescentPairPaths
open Domains.Biology.Phylogenetics.MetalAncestralSignal
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (SpeciesTree)
open Real

private def triple : SpeciesPhylogeny 3 where
  tree := .node (.node (.leaf 0) (.leaf 1) 1) (.leaf 2) 0
  terminalTime := ![1, 1, 2]
  mutationRate := fun _ ↦ 3 / 8

private def clockTime := speciesPath triple (fun _ ↦ 1)

-- Equal rates alone do not make a tree with heterochronous tips a clock tree.
private def unequalDates : SpeciesPhylogeny 3 where
  tree := triple.tree
  terminalTime := ![1, 2, 2]
  mutationRate := triple.mutationRate

example : (∀ U, unequalDates.mutationRate U = 3 / 8) ∧
    speciesPath unequalDates (fun _ ↦ 1) 0 2 = 4 ∧
    speciesPath unequalDates (fun _ ↦ 1) 1 2 = 5 := by
  delta speciesPath exclusiveHeight
  norm_num [unequalDates, triple, SpeciesPhylogeny.heights,
    SpeciesPhylogeny.heights.through, SpeciesTree.taxa]

-- Gene-tree concordance is a separate check: it is not the expected mismatch fraction.
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (geneTreeProb tripleTree
  geneTreeProb_triple_matching) in
example : geneTreeProb triple.tree (· = tripleTree {0, 1}) = 1 - 2 / 3 * exp (-1) :=
  geneTreeProb_triple_matching 1

private theorem triple_paths : clockTime 0 1 = 2 ∧ clockTime 0 2 = 4 ∧ clockTime 1 2 = 4 := by
  delta clockTime speciesPath exclusiveHeight
  norm_num [triple, SpeciesPhylogeny.heights,
    SpeciesPhylogeny.heights.through, SpeciesTree.taxa]

private theorem exact_clock_means : clockMatrix (3 / 8) clockTime 0 1 = 3 / 4 - 3 / 8 * exp (-1) ∧
    clockMatrix (3 / 8) clockTime 0 2 = 3 / 4 - 3 / 8 * exp (-2) ∧
    clockMatrix (3 / 8) clockTime 0 2 = clockMatrix (3 / 8) clockTime 1 2 := by
  delta clockMatrix
  norm_num [triple_paths.1, triple_paths.2.1, triple_paths.2.2,
    clockPairMean_eq (by norm_num : (0 : ℝ) < 3 / 8)]

private theorem exact_clock_gap : clockMatrix (3 / 8) clockTime 0 1 + 3 / 16 * exp (-2) <
    clockMatrix (3 / 8) clockTime 0 2 := by
  have h := clockPairMean_gap (μ := 3 / 8) (f := 1) (s := 2) (u := 4)
    (by norm_num) (by norm_num) (by norm_num)
  delta clockMatrix
  norm_num [triple_paths.1, triple_paths.2.1] at h ⊢
  linarith

private def quartet : SpeciesPhylogeny 4 where
  tree := .node (.node (.leaf 0) (.leaf 1) 1) (.node (.leaf 2) (.leaf 3) 1) 0
  terminalTime := fun _ ↦ 1
  mutationRate := fun s ↦ if s = {1} then 3 / 4 else if s = {2} then 9 / 8
    else if s = {3} then 3 / 2 else 3 / 8

private def withinCherry (x y : Fin 4) : Bool := (x.val < 2) == (y.val < 2)

private def pendant (x : Fin 4) : ℝ := ![3 / 8, 3 / 4, 9 / 8, 3 / 2] x

private theorem quartet_path (x y : Fin 4) (h : x ≠ y) :
    speciesPath quartet quartet.mutationRate x y =
      pendant x + pendant y + (if withinCherry x y then 0 else 3 / 4) := by
  delta speciesPath exclusiveHeight
  fin_cases x <;> fin_cases y <;>
    norm_num (config := { decide := true }) [quartet, pendant,
      SpeciesPhylogeny.heights, SpeciesPhylogeny.heights.through, SpeciesTree.taxa,
      withinCherry] at *

private theorem quartet_signal (x y : Fin 4) (h : x ≠ y) : ancestralSignal quartet x y = 1 / 2 := by
  have hedge : branchSignal 1 1 (1 / 2) = 1 / 2 := by
    rw [branchSignal_eq (by norm_num)]
    ring
  fin_cases x <;> fin_cases y <;> first
    | exact (h rfl).elim
    | change (1 / (1 + 8 * (3 / 8) / 3) : ℝ) = _; norm_num
    | change branchSignal (8 * (3 / 8) / 3) 1 (1 / (1 + 8 * (3 / 8) / 3)) = _; norm_num [hedge]

private theorem quartet_additive (x y : Fin 4) (h : x ≠ y) :
    marginalDistance quartet x y = (pendant x + 3 / 8 * log 2) + (pendant y + 3 / 8 * log 2) +
      (if withinCherry x y then 0 else 3 / 4) := by
  rw [marginalDistance_eq quartet h (by rw [quartet_signal x y h]; norm_num),
    quartet_path x y h, quartet_signal x y h, one_div, log_inv]
  ring

private theorem exact_quartet : marginalDistance quartet 0 2 + marginalDistance quartet 1 3 =
      marginalDistance quartet 0 3 + marginalDistance quartet 1 2 ∧
    marginalDistance quartet 0 2 + marginalDistance quartet 1 3 =
      marginalDistance quartet 0 1 + marginalDistance quartet 2 3 + 3 / 2 ∧
    marginalDistance quartet 0 1 + marginalDistance quartet 2 3 +
      3 / 4 * log (1 + (8 / 3) * (3 / 8) * (1 - exp (-1))) <
      marginalDistance quartet 0 2 + marginalDistance quartet 1 3 := by
  have hlog := log_le_sub_one_of_pos (show 0 < 1 + (1 - exp (-1)) by
    linarith [exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)])
  norm_num [quartet_additive _ _ (by decide : (0 : Fin 4) ≠ 2),
    quartet_additive _ _ (by decide : (1 : Fin 4) ≠ 3),
    quartet_additive _ _ (by decide : (0 : Fin 4) ≠ 3),
    quartet_additive _ _ (by decide : (1 : Fin 4) ≠ 2),
    quartet_additive _ _ (by decide : (0 : Fin 4) ≠ 1),
    quartet_additive _ _ (by decide : (2 : Fin 4) ≠ 3), pendant, withinCherry]
  constructor
  · ring
  constructor
  · ring
  · linarith [exp_pos (-1)]

-- The continuing pair accumulates substitutions even if an unmarked merger happens first.
private theorem integral_at_binary_time (n : ℕ) (hn : 0 < n) :
    (∫ s in (0 : ℝ)..log 2, exp (-(n : ℝ) * s)) = (1 - (2 : ℝ)⁻¹ ^ n) / n := by
  have ht : exp (-(n : ℝ) * log 2) = (2 : ℝ)⁻¹ ^ n := by
    rw [neg_mul, exp_neg, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2), inv_pow]
  rw [intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')),
    integral_exp, ht]
  simp only [mul_zero, exp_zero, smul_eq_mul, inv_neg]
  ring

example : branchSignal 1 (log 2) (1 / 2) = 1 / 2 := by
  rw [branchSignal_eq (by norm_num)]
  ring

-- Removing the elapsed-time factor on the continuation yields a different value.
example : (∫ s in (0 : ℝ)..log 2, exp (-3 * s) * (exp (-s) + 1)) +
    exp (-4 * log 2) / 2 = 107 / 192 := by
  have hterm (s : ℝ) : exp (-3 * s) * (exp (-s) + 1) = exp (-4 * s) + exp (-3 * s) := by
    rw [mul_add, ← exp_add, mul_one, show -3 * s + -s = -4 * s by ring]
  have he₄ : exp (-4 * log 2) = (2 : ℝ)⁻¹ ^ 4 := by
    rw [neg_mul, exp_neg, show (4 : ℝ) = (4 : ℕ) by norm_num, exp_nat_mul,
      exp_log (by norm_num : (0 : ℝ) < 2), inv_pow]
  simp_rw [hterm]
  have hi (u : ℝ) : IntervalIntegrable (fun s : ℝ ↦ exp (-u * s)) MeasureTheory.volume 0 (log 2) :=
    (show Continuous (fun s : ℝ ↦ exp (-u * s)) by fun_prop).intervalIntegrable _ _
  have h₃ := integral_at_binary_time 3 (by decide)
  have h₄ := integral_at_binary_time 4 (by decide)
  norm_num only [Nat.cast_ofNat] at h₃ h₄
  rw [intervalIntegral.integral_add (hi 4) (hi 3), h₃, h₄, he₄]
  norm_num

open Finset MeasureTheory
open Domains.Biology.Phylogenetics.AlignmentExpectation (locusLaw)
open Domains.Biology.Phylogenetics.AlignmentRecovery (corrected_mean)
open Domains.Biology.Phylogenetics.MultilocusSignalBounds (alignment_clock_matrix)
open Domains.Biology.Phylogenetics.MetalEdgeLengths (boundedBelow lowerBounds)
open MathlibExt.Biology.Phylogenetics.JukesCantor (jcDistance)
open _root_.Phylogenetics.Metal (distance)

private theorem triple_labels : triple.tree.shape.leaves = univ.val := by decide

private theorem triple_ok : boundedBelow triple 0 0 := by
  refine ⟨?_, ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
  all_goals first | exact (by norm_num : (0 : ℝ) ≤ 3 / 8) | exact zero_le_one | exact zero_le_two

private def clockEmpiricalMean (m k : ℕ) (x y : Fin 3) :=
  ∫ χ, distance (x, y) χ ∂Measure.pi (fun _ : Fin m ↦ (locusLaw triple triple_labels triple_ok k
    ).toMeasure)

example {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    clockEmpiricalMean m k 0 1 = 3 / 4 - 3 / 8 * exp (-1) ∧
    clockEmpiricalMean m k 0 2 = 3 / 4 - 3 / 8 * exp (-2) ∧
    clockEmpiricalMean m k 0 2 = clockEmpiricalMean m k 1 2 ∧
    clockEmpiricalMean m k 0 1 + 3 / 16 * exp (-2) < clockEmpiricalMean m k 0 2 := by
  have he (x y : Fin 3) : clockEmpiricalMean m k x y = clockMatrix (3 / 8) clockTime x y :=
    alignment_clock_matrix (μ := 3 / 8) triple triple_labels triple_ok (by norm_num)
      (fun _ _ ↦ rfl) hk hm x y
  simp only [he]
  exact ⟨exact_clock_means.1, exact_clock_means.2.1, exact_clock_means.2.2, exact_clock_gap⟩

private theorem quartet_labels : quartet.tree.shape.leaves = univ.val := by decide

private theorem quartet_ok : boundedBelow quartet 0 0 := by
  refine ⟨?_, ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals first | exact zero_le_one | norm_num (config := { decide := true }) [quartet,
    SpeciesTree.taxa]

private def nonclockCorrected (m k : ℕ) (x y : Fin 4) := jcDistance (∫ χ, distance (x, y) χ
  ∂Measure.pi (fun _ : Fin m ↦ (locusLaw quartet quartet_labels quartet_ok k).toMeasure))

example {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (∀ x y, x ≠ y → nonclockCorrected m k x y = (pendant x + 3 / 8 * log 2) +
      (pendant y + 3 / 8 * log 2) + (if withinCherry x y then 0 else 3 / 4)) ∧
    nonclockCorrected m k 0 2 + nonclockCorrected m k 1 3 =
      nonclockCorrected m k 0 3 + nonclockCorrected m k 1 2 ∧
    nonclockCorrected m k 0 2 + nonclockCorrected m k 1 3 =
      nonclockCorrected m k 0 1 + nonclockCorrected m k 2 3 + 3 / 2 ∧
    nonclockCorrected m k 0 1 + nonclockCorrected m k 2 3 +
      3 / 4 * log (1 + (8 / 3) * (3 / 8) * (1 - exp (-1))) <
      nonclockCorrected m k 0 2 + nonclockCorrected m k 1 3 := by
  have he (x y : Fin 4) (hxy : x ≠ y) : nonclockCorrected m k x y = marginalDistance quartet x y :=
    corrected_mean quartet quartet_labels quartet_ok hk hm hxy
  refine ⟨fun x y hxy ↦ (he x y hxy).trans (quartet_additive x y hxy), ?_⟩
  rw [he 0 2 (by decide), he 1 3 (by decide), he 0 3 (by decide), he 1 2 (by decide),
    he 0 1 (by decide), he 2 3 (by decide)]
  exact exact_quartet
