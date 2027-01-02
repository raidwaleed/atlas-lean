/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.ConcatenatedDistances
public import Domains.Biology.PopulationGenetics.Coalescent.MutationPairwise
public import Domains.Biology.Phylogenetics.MultilocusCoalescentJC
public import Domains.Biology.Phylogenetics.MetalCovarianceDecomposition
public import Domains.Biology.Phylogenetics.FitchReconstructionAccuracy
import all Domains.Biology.Phylogenetics.FitchReconstructionAccuracy

/-!
**Marginalizing the alignment likelihood.** The finite sums over the sequence data at other
loci factor out of the expectation of a single-locus statistic. Conditional on a fixed gene
tree, the same calculation applies to sites. This does not assume that sites at a locus have
independent genealogies.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
§2, multilocus observation model.
-/

public section

open Finset
open Domains.Biology.Phylogenetics.StochasticFarris
open _root_.Phylogenetics.Metal (distance agreement)
open Domains.Biology.Phylogenetics.FitchReconstructionAccuracy
open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)
open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open Cslib.Bioinformatics.Phylogenetics.PhyloCSF (leafData)
open MathlibExt.Biology.Phylogenetics.JukesCantor
open ProbabilityTheory (ctmcTransition)

namespace Domains.Biology.Phylogenetics.AlignmentMarginals

private theorem single_coordinate {N : ℕ} {T : Type*} [Fintype T] (M g : T → ℝ)
    (j : Fin N) :
    (∑ z : Fin N → T, (∏ i, M (z i)) * g (z j)) =
      (∑ v, M v * g v) * (∑ v, M v) ^ (N - 1) := by
  classical
  have hpoint (z : Fin N → T) : (∏ i, M (z i)) * g (z j) =
      ∏ i, (if i = j then M (z i) * g (z i) else M (z i)) := by
    rw [← mul_prod_erase univ (fun i ↦ if i = j then M (z i) * g (z i) else M (z i))
      (mem_univ j), ← mul_prod_erase univ (fun i ↦ M (z i)) (mem_univ j)]
    simp only [ite_true]
    rw [prod_congr rfl (fun i hi ↦ ite_eq_right (ne_of_mem_erase hi))]
    ring
  simp_rw [hpoint]
  rw [← Fintype.prod_sum (κ := fun _ : Fin N ↦ T)
      (fun i v ↦ if i = j then M v * g v else M v),
    ← mul_prod_erase univ (fun i ↦ ∑ v, if i = j then M v * g v else M v) (mem_univ j)]
  simp only [ite_true]
  congr 1
  rw [prod_congr rfl (g := fun _ ↦ ∑ v, M v) (fun i hi ↦ by simp [ne_of_mem_erase hi])]
  simp

/-- **A marked locus under the full alignment law.** If a locus has mass $W(s)$ and total
mass $Z=\sum_s W(s)$, summing the $m$-locus likelihood against $g(s_j)$ gives
$Z^{m-1}\sum_s W(s)g(s)$. Retaining the normalizer makes the identity valid without any
implicit assumption that the input parameters define a probability law.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
theorem alignment_locus_marginal {m k n : ℕ} (S : SpeciesPhylogeny n) (j : Fin m)
    (g : (Fin k → Fin n → Fin 4) → ℝ) :
    (∑ z : Alignment m k n, S.alignmentMass z * g (z j)) =
      (∑ s, (S.geneExpectation fun G ↦ ∏ t, G.siteMass (s t)) * g s) *
      (∑ s : Fin k → Fin n → Fin 4, S.geneExpectation fun G ↦ ∏ t, G.siteMass (s t)) ^ (m - 1) :=
  single_coordinate (N := m) (T := Fin k → Fin n → Fin 4)
    (fun s ↦ S.geneExpectation fun G ↦ ∏ t : Fin k, G.siteMass (s t)) g j

private theorem jc_rows {n : ℕ} (T : BranchLengthTree (Fin n)) :
    RowSumOne (T.toTree (jcRateMatrix 1)) := by
  have hrow (t : ℝ) (s : Fin 4) : ∑ b, ctmcTransition (jcRateMatrix 1) t s b = 1 := by
    change ∑ b, NormedSpace.exp (t • jcRateMatrix 1) s b = 1
    simp only [← jcProb_eq_exp, sum_jcProb]
  induction T with
  | leaf _ => trivial
  | node a l b r hl hr => exact ⟨hrow a, hrow b, hl, hr⟩

/-- **Normalization of a column on a gene tree.** If each sampled taxon labels exactly
one leaf, then $\sum_{s:L\to\{0,1,2,3\}} P(s\mid G)=1$. The sum includes the uniform
root state. The identity only uses row sums; nonnegative branch lengths are needed for a
probability interpretation, but not for this normalization.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
theorem siteMass_sum {n : ℕ} (G : GeneTree n)
    (hlab : leafLabels (G.2.toTree (jcRateMatrix 1)) = (univ : Finset (Fin n)).val) :
    ∑ s, G.siteMass s = 1 := by
  have hn : (leafLabels (G.2.toTree (jcRateMatrix 1))).Nodup := hlab ▸ univ.nodup
  have hnorm (a : Fin 4) := sum_prune_leafData_mul (G.2.toTree (jcRateMatrix 1))
    (jc_rows G.2) hn a
  simp only [hlab, card_val, card_univ, Fintype.card_fin, Fintype.card_fun, Nat.cast_pow,
    Nat.cast_ofNat] at hnorm
  have hsingle (a : Fin 4) : (∑ s : Fin n → Fin 4,
      prune (leafData s) (G.2.toTree (jcRateMatrix 1)) a) = 1 := by
    apply mul_right_cancel₀ (by positivity : (4 : ℝ) ^ n ≠ 0)
    simpa only [one_mul] using hnorm a
  have hobs (s : Fin n → Fin 4) : (fun l ↦ Pi.single (s l) (1 : ℝ)) = leafData s := by
    funext l a
    simp only [Pi.single_apply, leafData]
    split_ifs <;> simp_all
  delta GeneTree.siteMass
  simp only [BranchLengthTree.columnLik, likelihood_eq_sum_prune, hobs]
  rw [sum_comm]
  simp only [← mul_sum, hsingle, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- **Marginalizing unobserved sites at a locus.** Conditional on a fixed genealogy $G$
with each species appearing once, summing the product of the $k$ column likelihoods against
any statistic of column $j$ gives its one-column expectation. In particular taking the
statistic $1_{s_x\ne s_y}$ drops the other sites without redrawing the genealogy.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
theorem fixed_gene_site_marginal {n k : ℕ} (G : GeneTree n)
    (hlab : leafLabels (G.2.toTree (jcRateMatrix 1)) = (univ : Finset (Fin n)).val)
    (j : Fin k) (g : (Fin n → Fin 4) → ℝ) :
    (∑ z : Fin k → Fin n → Fin 4, (∏ i, G.siteMass (z i)) * g (z j)) =
      ∑ v, G.siteMass v * g v := by
  rw [single_coordinate (fun v ↦ G.siteMass v) g j, siteMass_sum G hlab, one_pow, mul_one]

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MeasureTheory

/-- **A marked pair among arbitrarily many ancestral lineages.** With $b\ge2$ lineages
in a single ancestral population, integrate the conditional mismatch probability over the
full ranked Kingman history and its holding times, not an independently sampled pair time.
For any marked pair the result is the two-lineage clock mean at total species length $\tau$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 1; marginalization within a common population. -/
theorem ancestral_population_clock_mean {b : ℕ} (hb : 2 ≤ b) {pair : Finset (Fin b)}
    (hp : pair ∈ samplePairs b) (μ τ : ℝ) :
    (∫ g, pDiff μ (τ + 2 * pairCoalTime g.2 pair g.1) 0 ∂kingmanGenealogyMeasure b) =
      ConcatenatedDistances.clockPairMean μ τ := by
  have hm : Measurable (fun t : ℝ ↦ pDiff μ (τ + 2 * t) 0) := by
    simp only [pDiff_eq]
    fun_prop
  exact (hasLaw_pairCoalTime_kingmanGenealogyMeasure hb hp).integral_comp hm.aestronglyMeasurable

end Domains.Biology.Phylogenetics.AlignmentMarginals
