/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.AlignmentMarginals
import all Domains.Biology.Phylogenetics.GenealogyNormalization

/-!
**The two-taxon marginal of the alignment sampler.** When two singleton species enter the
root population, the only choice of merger joins them after one exponential time. Both
gene branches accumulate substitutions during that same time.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 1, two-taxon calculation.
-/

public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open Domains.Biology.Phylogenetics.StochasticFarris
open MathlibExt.Biology.Phylogenetics.JukesCantor
open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)
open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (SpeciesTree)

namespace Domains.Biology.Phylogenetics.TwoTaxonAlignment

private def twoTree (x y : ℝ) : GeneTree 2 := (0, .node x (.leaf 0) y (.leaf 1))

private theorem pair_choices : rootPairs 2 = {((0, 1) : Fin 2 × Fin 2)} := by decide

private theorem root_two (μ : ℝ) (F : List (GeneTree 2) → ℝ) (g h : GeneTree 2) :
    withinPopulation μ F 2 none [g, h] =
      ∫ t, F [(0, BranchLengthTree.node (g.1 + μ * t) g.2 (h.1 + μ * t) h.2)] ∂expMeasure 1 := by
  rw [GenealogyNormalization.within_succ]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLeDiff, ite_false,
    Nat.choose_self, Nat.cast_one]
  apply integral_congr_ae
  refine ae_of_all _ fun t ↦ ?_
  change (∑ p ∈ rootPairs 2, withinPopulation μ F 1 none
    (coalesce [g.elongate (μ * t), h.elongate (μ * t)] p)) / (#(rootPairs 2) : ℝ) = _
  simp only [pair_choices, sum_singleton, card_singleton, Nat.cast_one, div_one]
  rfl

/-- **A single merger in the actual genealogy sampler.** For two species with terminal
substitution lengths $L,R$ and ancestral rate $u$, the expected value of any test $F$ is
$\int F(G(L+ut,R+ut))\,d\mathrm{Exp}(1)(t)$, with no contribution from the fictitious
edge above the species root.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
theorem two_leaf_geneExpectation (S : SpeciesPhylogeny 2) {t : ℝ}
    (ht : S.tree = .node (.leaf 0) (.leaf 1) t) (F : GeneTree 2 → ℝ) :
    S.geneExpectation F = ∫ z, F (0, BranchLengthTree.node
      (S.terminalTime 0 * S.mutationRate {0} + S.mutationRate univ * z) (.leaf 0)
      (S.terminalTime 1 * S.mutationRate {1} + S.mutationRate univ * z) (.leaf 1))
      ∂expMeasure 1 := by
  delta SpeciesPhylogeny.geneExpectation
  rw [ht]
  exact root_two ..

private theorem jc_symm (x : ℝ) (i j : Fin 4) : jcProb 1 x i j = jcProb 1 x j i := by
  delta jcProb
  simp only [eq_comm]

private theorem two_siteMass (x y : ℝ) (s : Fin 2 → Fin 4) :
    (twoTree x y).siteMass s = (1 / 4) * jcProb 1 (x + y) (s 0) (s 1) := by
  change likelihood (fun l ↦ Pi.single (s l) 1)
    ((BranchLengthTree.node x (.leaf 0) y (.leaf 1)).toTree (jcRateMatrix 1)) (fun _ ↦ 1 / 4) = _
  rw [likelihood_eq_sum_prune, ← mul_sum, ← sum_jcProb_mul_jcProb]
  congr 1
  apply sum_congr rfl
  intro a _
  simp only [BranchLengthTree.toTree, prune, Pi.single_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true, ctmcTransition, ← jcProb_eq_exp]
  rw [jc_symm x]

private theorem two_mismatch (x y : ℝ) :
    (∑ s : Fin 2 → Fin 4, (twoTree x y).siteMass s * (if s 0 ≠ s 1 then 1 else 0)) =
      pDiff 1 (x + y) 0 := by
  simp_rw [two_siteMass]
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 4)).symm, Fintype.sum_prod_type]
  change (∑ a : Fin 4, ∑ b : Fin 4, (1 / 4) * jcProb 1 (x + y) a b *
    (if a ≠ b then 1 else 0)) = _
  rw [pDiff_eq]
  delta jcProb
  norm_num [Fin.sum_univ_four]
  ring

private theorem two_mass_integrable (x y u : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    {k : ℕ} (s : Fin k → Fin 2 → Fin 4) : Integrable (fun z ↦
      ∏ j, (twoTree (x + u * z) (y + u * z)).siteMass (s j)) (expMeasure 1) := by
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  simp_rw [two_siteMass]
  apply Integrable.of_mem_Icc 0 1
  · delta jcProb
    fun_prop (disch := aesop)
  · filter_upwards [ae_nonneg_gammaMeasure 1 1] with z hz
    have hp : 0 ≤ 1 * (x + u * z + (y + u * z)) := by positivity
    have hrow (i j : Fin 4) : jcProb 1 (x + u * z + (y + u * z)) i j ≤ 1 := by
      exact (single_le_sum (fun a _ ↦ jcProb_nonneg hp i a) (mem_univ j)).trans_eq
        (sum_jcProb _ _ i)
    have hb (j : Fin k) : 1 / 4 * jcProb 1 (x + u * z + (y + u * z)) (s j 0) (s j 1) ∈
        Set.Icc 0 1 := ⟨mul_nonneg (by norm_num) (jcProb_nonneg hp _ _),
          by linarith [hrow (s j 0) (s j 1)]⟩
    apply Finset.prod_induction (p := fun v : ℝ ↦ v ∈ Set.Icc 0 1)
    · intro a b ha hb'
      exact ⟨mul_nonneg ha.1 hb'.1, (mul_le_mul_of_nonneg_right ha.2 hb'.1).trans
        (by simpa only [one_mul] using hb'.2)⟩
    · norm_num
    · exact fun j _ ↦ hb j

private theorem two_labels (a b : ℝ) :
    FitchReconstructionAccuracy.leafLabels ((twoTree a b).2.toTree (jcRateMatrix 1)) =
      (univ : Finset (Fin 2)).val := by
  change FitchReconstructionAccuracy.leafLabels
    (Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning.Tree.node
      (ctmcTransition (jcRateMatrix 1) a) (Tree.leaf (0 : Fin 2))
      (ctmcTransition (jcRateMatrix 1) b) (Tree.leaf (1 : Fin 2))) = _
  rw [FitchReconstructionAccuracy.leafLabels_node (ctmcTransition (jcRateMatrix 1) a)
    (Tree.leaf (0 : Fin 2)) (ctmcTransition (jcRateMatrix 1) b) (Tree.leaf (1 : Fin 2)),
    FitchReconstructionAccuracy.leafLabels_leaf, FitchReconstructionAccuracy.leafLabels_leaf]
  decide

private theorem two_locus_marginal (x y u : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    {k : ℕ} (j : Fin k) (g : (Fin 2 → Fin 4) → ℝ) :
    (∑ s : Fin k → Fin 2 → Fin 4, (∫ z,
      ∏ i, (twoTree (x + u * z) (y + u * z)).siteMass (s i) ∂expMeasure 1) * g (s j)) =
      ∫ z, ∑ v, (twoTree (x + u * z) (y + u * z)).siteMass v * g v ∂expMeasure 1 := by
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun s _ ↦ (two_mass_integrable x y u hx hy hu s).mul_const (g (s j)))]
  apply integral_congr_ae
  refine ae_of_all _ fun z ↦ ?_
  exact AlignmentMarginals.fixed_gene_site_marginal _ (two_labels _ _) j g

/-- **Mismatch at a specified site of the two-species alignment.** With $m,k>0$ and any
chosen locus and site, summing the full alignment mass times the mismatch indicator gives
$\mathbb E[p_{\rm JC}(1,L+R+2uZ)]$ for $Z\sim\operatorname{Exp}(1)$, where $L,R$ are the
terminal substitution lengths and $u$ is the ancestral rate. The two sequences at a site
share the same waiting time.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 1; two-taxon alignment marginal. -/
theorem alignment_site_mismatch (S : SpeciesPhylogeny 2) {t : ℝ}
    (ht : S.tree = .node (.leaf 0) (.leaf 1) t) {x y u : ℝ}
    (hL : S.terminalTime 0 * S.mutationRate {0} = x)
    (hR : S.terminalTime 1 * S.mutationRate {1} = y)
    (hU : S.mutationRate univ = u) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    {m k : ℕ} (i : Fin m) (j : Fin k) :
    (∑ s : Alignment m k 2, S.alignmentMass s * (if s i j 0 ≠ s i j 1 then 1 else 0)) =
      ∫ z, pDiff 1 (x + y + 2 * u * z) 0 ∂expMeasure 1 := by
  rw [AlignmentMarginals.alignment_locus_marginal S i (fun v ↦ if v j 0 ≠ v j 1 then 1 else 0)]
  simp_rw [two_leaf_geneExpectation S ht, hL, hR, hU]
  change (∑ s : Fin k → Fin 2 → Fin 4, (∫ z,
      ∏ l, (twoTree (x + u * z) (y + u * z)).siteMass (s l) ∂expMeasure 1) *
      (if s j 0 ≠ s j 1 then 1 else 0)) * (∑ s : Fin k → Fin 2 → Fin 4, ∫ z,
      ∏ l, (twoTree (x + u * z) (y + u * z)).siteMass (s l) ∂expMeasure 1) ^ (m - 1) = _
  have hunit := two_locus_marginal x y u hx hy hu j (fun _ ↦ 1)
  have hsum (z : ℝ) : (∑ v, (twoTree (x + u * z) (y + u * z)).siteMass v) = 1 :=
    AlignmentMarginals.siteMass_sum _ (two_labels _ _)
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  simp only [mul_one, hsum, integral_const, probReal_univ, one_smul] at hunit
  rw [hunit, one_pow, mul_one, two_locus_marginal x y u hx hy hu j
      (fun v ↦ if v 0 ≠ v 1 then 1 else 0)]
  apply integral_congr_ae
  refine ae_of_all _ fun z ↦ ?_
  dsimp only
  rw [two_mismatch, show x + u * z + (y + u * z) = x + y + 2 * u * z by ring]

/-- **Two-taxon concatenation under the full alignment law.** With positive numbers of
sites and loci, the mean mismatch fraction agrees with the one-site integral, using the
same gene tree at every site of a locus. For terminal substitution lengths $L,R$ and root
rate $u$, it equals $\mathbb E[p_{\rm JC}(1,L+R+2uZ)]$ with $Z\sim\operatorname{Exp}(1)$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 1; two-taxon alignment calculation. -/
theorem alignment_pair_mean (S : SpeciesPhylogeny 2) {t : ℝ}
    (ht : S.tree = .node (.leaf 0) (.leaf 1) t) {x y u : ℝ}
    (hL : S.terminalTime 0 * S.mutationRate {0} = x)
    (hR : S.terminalTime 1 * S.mutationRate {1} = y)
    (hU : S.mutationRate univ = u) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (∑ s : Alignment m k 2, S.alignmentMass s * _root_.Phylogenetics.Metal.distance (0, 1) s) =
      ∫ z, pDiff 1 (x + y + 2 * u * z) 0 ∂expMeasure 1 := by
  have hsite := alignment_site_mismatch S ht hL hR hU hx hy hu (m := m) (k := k)
  have hdelta (v : Fin 2 → Fin 4) : 1 - _root_.Phylogenetics.Metal.agreement (0, 1) v =
      if v 0 ≠ v 1 then 1 else 0 := by
    delta _root_.Phylogenetics.Metal.agreement
    by_cases h : v 0 = v 1 <;> simp [h]
  delta _root_.Phylogenetics.Metal.distance
  simp only [hdelta, ← mul_div_assoc, mul_sum, sum_div]
  simp_rw [← sum_div]
  rw [sum_comm (s := (univ : Finset (Alignment m k 2))) (t := (univ : Finset (Fin m)))]
  simp_rw [sum_comm (s := (univ : Finset (Alignment m k 2))) (t := (univ : Finset (Fin k))), hsite]
  simp [field]

/-- **Clock expectation from the two-taxon alignment mass.** At constant positive rate
$\mu$, two terminal times $s,t\ge0$ give total path $s+t$. For $m,k>0$ the expected
concatenated mismatch fraction equals $\tfrac34-\tfrac9{4(8\mu+3)}e^{-4\mu(s+t)/3}$.
This equality starts with the full sum over possible alignments.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 1; the two-species base case. -/
theorem alignment_clock_mean (S : SpeciesPhylogeny 2) {t μ : ℝ}
    (ht : S.tree = .node (.leaf 0) (.leaf 1) t) (hμ : 0 < μ) (hr : ∀ U, S.mutationRate U = μ)
    (hs₀ : 0 ≤ S.terminalTime 0) (hs₁ : 0 ≤ S.terminalTime 1) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (∑ s : Alignment m k 2, S.alignmentMass s * _root_.Phylogenetics.Metal.distance (0, 1) s) =
      3 / 4 - 9 / (4 * (8 * μ + 3)) *
        Real.exp (-4 * μ * (S.terminalTime 0 + S.terminalTime 1) / 3) := by
  rw [alignment_pair_mean S ht (congrArg (S.terminalTime 0 * ·) (hr {0}))
    (congrArg (S.terminalTime 1 * ·) (hr {1})) (hr univ) (mul_nonneg hs₀ hμ.le)
    (mul_nonneg hs₁ hμ.le) hμ.le hm hk, ← ConcatenatedDistances.clockPairMean_eq hμ]
  delta ConcatenatedDistances.clockPairMean
  apply integral_congr_ae
  refine ae_of_all _ fun z ↦ ?_
  dsimp only
  simp only [pDiff_eq]
  congr 3
  ring

end Domains.Biology.Phylogenetics.TwoTaxonAlignment
