/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.GenealogySupport
import all Domains.Biology.Phylogenetics.GenealogyLinearity
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
**The alignment law and its pair marginal.** On a genealogy of fixed shape, each column
likelihood is measurable in all branch lengths and lies in $[0,1]$. Products over the sites
of a locus retain this bound, so the finite sums over observed columns may be taken inside
the expectation over shared genealogies.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal], §2.
-/

public noncomputable section

open Finset Real MeasureTheory ProbabilityTheory
open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)
open MathlibExt.Biology.Phylogenetics.JukesCantor
open Domains.Biology.Phylogenetics.StochasticFarris
open Domains.Biology.Phylogenetics.GenealogyLinearity
open Domains.Biology.Phylogenetics.GenealogyNormalization
open Domains.Biology.Phylogenetics.GenealogySupport
open Domains.Biology.Phylogenetics.MarkedColumn
open Domains.Biology.Phylogenetics.SpeciesPairSignal
open Domains.Biology.Phylogenetics.CoalescentPairPaths

namespace Domains.Biology.Phylogenetics.AlignmentExpectation

private theorem stem {P : Type} [MeasurableSpace P] {n : ℕ} (g : Chart P n) :
    Measurable (fun s ↦ (eval g s).1) ∧ ∀ s, 0 ≤ (eval g s).1 := by
  cases g with
  | leaf t _ => exact ⟨t.measurable, t.nonneg⟩
  | join t _ _ => exact ⟨t.measurable, t.nonneg⟩

private def partialLik {P : Type} [MeasurableSpace P] {n : ℕ} (g : Chart P n) (c : Fin n → Fin 4)
    (i : Fin 4) (z : P) := prune (fun x ↦ Pi.single (c x) (1 : ℝ))
      ((eval g z).2.toTree (jcRateMatrix 1)) i

private def predictable {P : Type} [MeasurableSpace P] (f : P → ℝ) : Prop :=
  Measurable f ∧ ∀ z, f z ∈ Set.Icc 0 1

private theorem rowAverage {P : Type} [MeasurableSpace P] {n : ℕ} (g : Chart P n)
    (c : Fin n → Fin 4) (h : ∀ j, predictable (partialLik g c j)) (i : Fin 4) :
    predictable (fun z ↦ ∑ j,
      jcProb 1 (eval g z).1 i j * partialLik g c j z) := by
  have ht := stem g
  refine ⟨Finset.measurable_fun_sum _ (fun j _ ↦ Measurable.mul ?_ (h j).1), fun z ↦ ?_⟩
  · delta jcProb
    have hm := ht.1
    exact (show Measurable (fun t : ℝ ↦ jcProb 1 t i j) by
      delta jcProb; fun_prop (disch := aesop)).comp hm
  · have hp (j : Fin 4) := jcProb_nonneg (μ := 1) (t := (eval g z).1) (by simpa using ht.2 z) i j
    exact ⟨sum_nonneg (fun j _ ↦ mul_nonneg (hp j) ((h j).2 z).1),
      (sum_le_sum (fun j _ ↦ mul_le_of_le_one_right (hp j) ((h j).2 z).2)).trans_eq (sum_jcProb ..)⟩

private theorem prune_test {P : Type} [MeasurableSpace P] {n : ℕ} (g : Chart P n)
    (c : Fin n → Fin 4) (i : Fin 4) : predictable (partialLik g c i) := by
  induction g generalizing i with
  | leaf t x =>
    refine ⟨measurable_const, fun _ ↦ ?_⟩
    change Pi.single (M := fun _ : Fin 4 ↦ ℝ) (c x) (1 : ℝ) i ∈ Set.Icc 0 1
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  | join t L R hl hr =>
    have hL := rowAverage L c hl i
    have hR := rowAverage R c hr i
    have htrans (u : ℝ) (j : Fin 4) : ctmcTransition (jcRateMatrix 1) u i j = jcProb 1 u i j :=
      (jcProb_eq_exp 1 u i j).symm
    change predictable (fun z ↦ (∑ j, ctmcTransition (jcRateMatrix 1) (eval L z).1 i j *
      partialLik L c j z) * ∑ j, ctmcTransition (jcRateMatrix 1) (eval R z).1 i j *
      partialLik R c j z)
    simp_rw [htrans]
    exact ⟨hL.1.mul hR.1, fun z ↦ ⟨mul_nonneg (hL.2 z).1 (hR.2 z).1,
      (mul_le_mul_of_nonneg_right (hL.2 z).2 (hR.2 z).1).trans (by simpa using (hR.2 z).2)⟩⟩

/-- **Regularity of a column likelihood.** The probability $P(c\mid G)$ of an individual
four-state column is measurable in the nonnegative edge lengths of any fixed gene topology
and belongs to $[0,1]$, including when some of those lengths vanish.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
theorem bounded_siteMass {n : ℕ} (c : Fin n → Fin 4) :
    BoundedMeasurableTest 0 1 (fun G : GeneTree n ↦ G.siteMass c) := by
  intro P _ g
  delta GeneTree.siteMass
  simp only [BranchLengthTree.columnLik, likelihood_eq_sum_prune]
  have hp := prune_test g c
  change predictable (fun z ↦ ∑ i : Fin 4, 1 / 4 * partialLik g c i z)
  refine ⟨Finset.measurable_fun_sum _ (fun i _ ↦ (hp i).1.const_mul _), fun z ↦ ?_⟩
  refine ⟨sum_nonneg (fun i _ ↦ mul_nonneg (by norm_num) ((hp i).2 z).1), ?_⟩
  calc
    _ ≤ ∑ _i : Fin 4, (1 / 4 : ℝ) := sum_le_sum fun i _ ↦ by linarith [((hp i).2 z).2]
    _ = _ := by norm_num

private def locus {n k : ℕ} (s : Fin k → Fin n → Fin 4) (g : GeneTree n) : ℝ :=
  ∏ j, g.siteMass (s j)

private theorem locus_test {n k : ℕ} (s : Fin k → Fin n → Fin 4) :
    BoundedMeasurableTest 0 1 (locus s) := by
  intro P _ C
  refine ⟨Finset.measurable_fun_prod _ (fun i _ ↦ (bounded_siteMass (s i) P C).1), fun z ↦ ?_⟩
  apply prod_induction (p := fun v : ℝ ↦ v ∈ Set.Icc 0 1)
  · intro a b ha hb
    exact ⟨mul_nonneg ha.1 hb.1, (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by simpa using hb.2)⟩
  · norm_num
  · exact fun j _ ↦ (bounded_siteMass (s j) P C).2 z

private theorem weighted_locus {n k : ℕ} (s : Fin k → Fin n → Fin 4) {w : ℝ}
    (hw : w ∈ Set.Icc 0 1) :
    BoundedMeasurableTest 0 1 (fun g ↦ w * locus s g) := by
  intro P _ C
  have h := locus_test s P C
  exact ⟨h.1.const_mul w, fun z ↦ ⟨mul_nonneg hw.1 (h.2 z).1,
    (mul_le_mul_of_nonneg_left (h.2 z).2 hw.1).trans (by simpa using hw.2)⟩⟩

private theorem one_locus_sum {n k : ℕ} (S : SpeciesPhylogeny n)
    (hS : MetalEdgeLengths.boundedBelow S 0 0) (w : (Fin k → Fin n → Fin 4) → ℝ)
    (hw : ∀ s, w s ∈ Set.Icc 0 1) :
    (∑ s, S.geneExpectation (locus s) * w s) =
      S.geneExpectation (fun g ↦ ∑ s, w s * locus s g) := by
  have h := (geneExpectation_sum S hS le_rfl zero_le_one
    (fun s : Fin k → Fin n → Fin 4 ↦ fun g ↦ w s * locus s g) (fun s ↦ weighted_locus s (hw s))).2
  rw [h]
  exact sum_congr rfl fun s _ ↦ (mul_comm _ _).trans (geneExpectation_mul S (w s) (locus s)).symm

private theorem locus_sum_one {n k : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = univ.val) (hS : MetalEdgeLengths.boundedBelow S 0 0) :
    (∑ s : Fin k → Fin n → Fin 4, S.geneExpectation (locus s)) = 1 := by
  have h := one_locus_sum (k := k) S hS (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
  simp only [one_mul, mul_one] at h
  refine h.trans ((geneExpectation_congr S hlab _ (fun _ ↦ 1) ?_).trans
    (geneExpectation_const S hlab 1))
  intro g hg
  change (∑ s : Fin k → Fin n → Fin 4, ∏ j, g.siteMass (s j)) = 1
  rw [← Fintype.prod_sum (κ := fun _ : Fin k ↦ Fin n → Fin 4) (fun _ c ↦ g.siteMass c)]
  simp [AlignmentMarginals.siteMass_sum g hg]

private def mismatch {n : ℕ} (x y : Fin n) (c : Fin n → Fin 4) : ℝ := if c x ≠ c y then 1 else 0

private def columnMean {n : ℕ} (x y : Fin n) (g : GeneTree n) : ℝ :=
  ∑ c, mismatch x y c * g.siteMass c

private theorem column_ext {n : ℕ} (x y : Fin n) (hxy : x ≠ y) (g : GeneTree n)
    (hg : FitchReconstructionAccuracy.leafLabels (g.2.toTree (jcRateMatrix 1)) = univ.val) :
    columnMean x y g = 3 / 4 * (1 - exp (-4 / 3 * ForestPairSignal.pathLength x y [g])) := by
  simpa only [columnMean, mismatch, mul_comm (ite _ (1 : ℝ) 0) _] using
    siteMass_pair_mismatch g hxy hg

private theorem column_bounds {n : ℕ} (x y : Fin n) :
    BoundedMeasurableTest 0 (Fintype.card (Fin n → Fin 4) : ℝ) (columnMean x y) := by
  intro P _ C
  refine ⟨Finset.measurable_fun_sum _ (fun c _ ↦ (bounded_siteMass c P C).1.const_mul _),
    fun z ↦ ?_⟩
  have hbound (c : Fin n → Fin 4) : mismatch x y c * (eval C z).siteMass c ∈ Set.Icc 0 1 := by
    delta mismatch
    split_ifs <;> simp [((bounded_siteMass c P C).2 z)]
  refine ⟨sum_nonneg fun _ _ ↦ (hbound _).1, ?_⟩
  simpa [columnMean] using sum_le_sum (s := univ) fun c _ ↦ (hbound c).2

private theorem affine_expectation {n : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = univ.val) (hS : MetalEdgeLengths.boundedBelow S 0 0)
    (V : GeneTree n → ℝ) {B : ℝ} (hB : 0 ≤ B) (hV : BoundedMeasurableTest 0 B V) :
    S.geneExpectation (fun g ↦ 1 - 4 / 3 * V g) = 1 - 4 / 3 * S.geneExpectation V := by
  have hregular (i : Bool) : BoundedMeasurableTest (-2 * B) (1 + 2 * B)
      (fun g ↦ if i then 4 / 3 * V g else 1 - 4 / 3 * V g) := by
    intro P _ C
    obtain ⟨hm, hbd⟩ := hV P C
    cases i <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact ⟨measurable_const.sub (hm.const_mul _), fun z ↦ ⟨by linarith [(hbd z).2],
        by linarith [(hbd z).1]⟩⟩
    · exact ⟨hm.const_mul _, fun z ↦ ⟨by linarith [(hbd z).1], by linarith [(hbd z).2]⟩⟩
  have he := (geneExpectation_sum S hS (show -2 * B ≤ 0 by linarith)
    (show 0 ≤ 1 + 2 * B by linarith) _ hregular).2
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true] at he
  have hconst := geneExpectation_const S hlab 1
  rw [geneExpectation_mul] at he
  have hp (g : GeneTree n) : 4 / 3 * V g + (1 - 4 / 3 * V g) = 1 := by ring
  simp only [hp] at he
  linarith

private theorem weighted_mismatch {n k : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = univ.val) (hS : MetalEdgeLengths.boundedBelow S 0 0)
    (x y : Fin n) (j : Fin k) :
    (∑ s : Fin k → Fin n → Fin 4, S.geneExpectation (locus s) * mismatch x y (s j)) =
      S.geneExpectation (columnMean x y) := by
  rw [one_locus_sum (k := k) S hS (fun s ↦ mismatch x y (s j)) (fun s ↦ by
    delta mismatch; split_ifs <;> norm_num)]
  apply geneExpectation_congr S hlab
  intro g hg
  have h := AlignmentMarginals.fixed_gene_site_marginal g hg j (mismatch x y)
  simpa only [columnMean, locus, mul_comm (mismatch x y _) _] using h

/-- **Expectation of the observed mismatch.** With $m,k>0$, distinct sampled species $x,y$
and nonnegative physical branch times and rates, the concatenated mismatch fraction under
the full alignment law has mean $\tfrac34(1-e^{-4s_{xy}/3}q_{xy})$. Here $s_{xy}$ is the
species path measured in substitutions and $q_{xy}$ the two-lineage ancestral signal. The
expectation sums over the full alignments, not a separately postulated pair distribution.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorems 1 and 3. -/
theorem alignment_mismatch_mean {n k m : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = univ.val) (hS : MetalEdgeLengths.boundedBelow S 0 0)
    {x y : Fin n} (hxy : x ≠ y) (hk : 0 < k) (hm : 0 < m) :
    (∑ χ : Alignment m k n, S.alignmentMass χ * _root_.Phylogenetics.Metal.distance (x, y) χ) =
      3 / 4 * (1 - exp (-4 / 3 * speciesPath S S.mutationRate x y) * ancestralSignal S x y) := by
  have hcol (i : Fin m) (j : Fin k) :
      (∑ χ : Alignment m k n, S.alignmentMass χ * mismatch x y (χ i j)) =
        S.geneExpectation (columnMean x y) := by
    rw [AlignmentMarginals.alignment_locus_marginal S i (fun s ↦ mismatch x y (s j))]
    change (∑ s, S.geneExpectation (locus s) * mismatch x y (s j)) *
      (∑ s : Fin k → Fin n → Fin 4, S.geneExpectation (locus s)) ^ (m - 1) = _
    rw [locus_sum_one S hlab hS, one_pow, mul_one, weighted_mismatch S hlab hS x y j]
  have hsig := geneExpectation_pair_path S hxy hlab le_rfl le_rfl hS
  have hmatch := geneExpectation_congr S hlab
    (fun G ↦ exp (-4 / 3 * ForestPairSignal.pathLength x y [G]))
    (fun G ↦ 1 - 4 / 3 * columnMean x y G) (fun G hg ↦ by rw [column_ext x y hxy G hg]; ring)
  rw [hmatch, affine_expectation S hlab hS _ (by positivity) (column_bounds x y)] at hsig
  have hmismatch (c : Fin n → Fin 4) : 1 - _root_.Phylogenetics.Metal.agreement (x, y) c =
      mismatch x y c := by
    delta _root_.Phylogenetics.Metal.agreement mismatch
    by_cases h : c x = c y <;> simp [h]
  delta _root_.Phylogenetics.Metal.distance
  simp only [hmismatch, ← mul_div_assoc, mul_sum, sum_div]
  simp_rw [← sum_div]
  rw [sum_comm (s := (univ : Finset (Alignment m k n))) (t := (univ : Finset (Fin m)))]
  simp_rw [sum_comm (s := (univ : Finset (Alignment m k n))) (t := (univ : Finset (Fin k))), hcol]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_assoc (m : ℝ), mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne'),
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
  linarith

private theorem locus_nonneg {n k : ℕ} (S : SpeciesPhylogeny n)
    (hS : MetalEdgeLengths.boundedBelow S 0 0)
    (s : Fin k → Fin n → Fin 4) : 0 ≤ S.geneExpectation (locus s) :=
  ((geneExpectation_sum S hS le_rfl zero_le_one (fun _ : Unit ↦ locus s)
    (fun _ ↦ locus_test s)).1 ()).1

/-- **Single-locus sampling law.** On an array $s$ of $k$ columns the point mass is
$\mathbb E_G[\prod_{j=1}^k P(s_j\mid G)]$, with one shared genealogy. The probabilities sum
to one when each species is sampled once and branch times and mutation rates are nonnegative.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
def locusLaw {n : ℕ} (S : SpeciesPhylogeny n) (hlab : S.tree.shape.leaves = univ.val)
    (hS : MetalEdgeLengths.boundedBelow S 0 0) (k : ℕ) : PMF (Fin k → Fin n → Fin 4) :=
  PMF.ofFintype (fun s ↦ ENNReal.ofReal (S.geneExpectation (locus s))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ locus_nonneg S hS s), locus_sum_one S hlab hS,
      ENNReal.ofReal_one])

/-- **The product law gives the full alignment mass.** Sampling $m$ independent loci
from the single-locus law assigns each full alignment exactly its multispecies coalescent
likelihood, without making the sites at a locus unconditionally independent.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
theorem alignmentLaw_singleton {n k m : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = univ.val) (hS : MetalEdgeLengths.boundedBelow S 0 0)
    (χ : Alignment m k n) : (Measure.pi (fun _ : Fin m ↦ (locusLaw S hlab hS k).toMeasure)).real
      {χ} = S.alignmentMass χ := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  change _ = ∏ i, S.geneExpectation (locus (χ i))
  apply prod_congr rfl
  intro i _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change (ENNReal.ofReal _).toReal = _
  exact ENNReal.toReal_ofReal (locus_nonneg S hS (χ i))

/-- **Population distance under independent-locus sampling.** For distinct leaves the
expectation under the normalized alignment law is $\tfrac34(1-e^{-4s_{xy}/3}q_{xy})$,
where $s_{xy}$ is the finite species substitution path and $q_{xy}$ is the ancestral signal.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
theorem integral_mismatch {n k m : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = univ.val) (hS : MetalEdgeLengths.boundedBelow S 0 0)
    {x y : Fin n} (hxy : x ≠ y) (hk : 0 < k) (hm : 0 < m) :
    (∫ χ, _root_.Phylogenetics.Metal.distance (x, y) χ ∂Measure.pi
      (fun _ : Fin m ↦ (locusLaw S hlab hS k).toMeasure)) =
      3 / 4 * (1 - exp (-4 / 3 * speciesPath S S.mutationRate x y) * ancestralSignal S x y) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [alignmentLaw_singleton, smul_eq_mul]
  exact alignment_mismatch_mean S hlab hS hxy hk hm

end Domains.Biology.Phylogenetics.AlignmentExpectation
