/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.Phylogenetics.JukesCantor
public import Mathlib.Probability.Distributions.Exponential
import MathlibExt.Probability.Distributions.Gamma

/-!
**Pairwise coalescent expectations for concatenated distances.** For two different species,
$\tau$ denotes the entire path between their leaves, in coalescent units. After entering a
common population, the pair waits a unit exponential time $Z$ to coalesce. Under a clock of
rate $\mu$, the gene path therefore has substitution length $\mu(\tau+2Z)$.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 1.
-/

@[expose] public noncomputable section

open MeasureTheory Real ProbabilityTheory
open Cslib.Bioinformatics.Phylogenetics.Splits (IsUltrametric UpgmaReaches upgma_exact)
open MathlibExt.Biology.Phylogenetics.JukesCantor

namespace Domains.Biology.Phylogenetics.ConcatenatedDistances

/-- **Mean mismatch for a clock pair.** For distinct leaves at species path length $\tau$,
this is $\int_0^\infty e^{-z}p_{\rm JC}(\mu,\tau+2z)\,dz$, where the two ancestral
lineages each accrue substitutions during the waiting time $z$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 1. -/
def clockPairMean (μ τ : ℝ) : ℝ :=
  ∫ z, pDiff μ (τ + 2 * z) 0 ∂expMeasure 1

/-- **Closed form for the mean mismatch.** Under the two-lineage coalescent the unit
exponential waiting time attenuates the clock signal by $3/(8\mu+3)$, giving
$\tfrac34-\tfrac{9}{4(8\mu+3)}e^{-4\mu\tau/3}$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 1. -/
theorem clockPairMean_eq {μ : ℝ} (hμ : 0 < μ) (τ : ℝ) :
    clockPairMean μ τ = 3 / 4 - 9 / (4 * (8 * μ + 3)) * exp (-4 * μ * τ / 3) := by
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have ht : -8 * μ / 3 < 1 := by linarith
  have hint : Integrable (fun z : ℝ ↦ exp ((-8 * μ / 3) * z)) (expMeasure 1) :=
    integrable_exp_mul_gammaMeasure one_pos one_pos ht
  have hmgf := mgf_gammaMeasure_of_lt one_pos one_pos ht
  have hform (z : ℝ) : exp (-4 * μ * (τ + 2 * z) / 3) =
      exp (-4 * μ * τ / 3) * exp ((-8 * μ / 3) * z) := by
    rw [← exp_add]
    congr 1
    ring
  delta clockPairMean
  simp only [pDiff_eq, hform, integral_const_mul]
  rw [integral_sub (integrable_const 1) (hint.const_mul _), integral_const_mul]
  change (∫ z, exp ((-8 * μ / 3) * z) ∂expMeasure 1) = _ at hmgf
  rw [hmgf]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, rpow_one]
  rw [show 1 - -8 * μ / 3 = (8 * μ + 3) / 3 by ring]
  field_simp [show 8 * μ + 3 ≠ 0 by positivity]
  ring

/-- **Gap between the means for a clock triple.** If the total paths to the outgroup are
$u$ and the cherry path is $s$ with $u-s\ge2f>0$, the outgroup mean exceeds the cherry
mean by more than $3e^{-4\mu u/3}\mu f/(8\mu+3)$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 1. -/
theorem clockPairMean_gap {μ f s u : ℝ} (hμ : 0 < μ) (hf : 0 < f) (hpath : 2 * f ≤ u - s) :
    clockPairMean μ s + 3 * exp (-4 * μ * u / 3) * μ / (8 * μ + 3) * f < clockPairMean μ u := by
  have hexp : exp (-4 * μ * s / 3) = exp (-4 * μ * u / 3) * exp (4 * μ * (u - s) / 3) := by
    rw [← exp_add]
    congr 1
    ring
  have hlin : 4 * μ * f / 3 + 1 < exp (4 * μ * (u - s) / 3) := by
    refine lt_of_lt_of_le ?_ (add_one_le_exp _)
    nlinarith [mul_pos hμ hf, mul_le_mul_of_nonneg_left hpath hμ.le]
  have hsignal := mul_lt_mul_of_pos_left hlin (exp_pos (-4 * μ * u / 3))
  rw [clockPairMean_eq hμ, clockPairMean_eq hμ, hexp]
  field_simp [show 0 < 8 * μ + 3 by positivity]
  simp only [neg_mul, neg_div] at hsignal
  nlinarith only [hsignal]

private theorem clockPairMean_strictMono {μ : ℝ} (hμ : 0 < μ) : StrictMono (clockPairMean μ) := by
  intro s u hsu
  simp only [clockPairMean_eq hμ]
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply exp_lt_exp.mpr
  nlinarith [mul_lt_mul_of_pos_left hsu hμ]

private theorem clockPairMean_zero_pos {μ : ℝ} (hμ : 0 < μ) : 0 < clockPairMean μ 0 := by
  rw [clockPairMean_eq hμ]
  simp only [mul_zero, zero_div, exp_zero, mul_one, sub_pos]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

/-- **Clock dissimilarity matrix.** For total species path lengths $\tau_{xy}$, its entries
are $p_{xx}=0$ and $p_{xy}=\mathbb E[p_{\rm JC}(\mu,\tau_{xy}+2Z)]$ for $x\ne y$, where
$Z$ is exponential of rate one. A self-comparison does not sample two lineages.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 1. -/
def clockMatrix {X : Type*} [DecidableEq X] (μ : ℝ) (τ : X → X → ℝ) (x y : X) : ℝ :=
  if x = y then 0 else clockPairMean μ (τ x y)

/-- **Ultrametricity of the clock pair means.** If the species path matrix $\tau$ is
ultrametric and $\mu>0$, then the expected mismatch matrix is ultrametric. The strict
ordering of different positive species distances is retained.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 1. -/
theorem clockMatrix_ultrametric {X : Type} [DecidableEq X] {τ : X → X → ℝ}
    (hτ : IsUltrametric τ) {μ : ℝ} (hμ : 0 < μ) : IsUltrametric (clockMatrix μ τ) := by
  have hpos (x y : X) (hne : x ≠ y) : 0 < clockMatrix μ τ x y := by
    delta clockMatrix
    rw [ite_eq_right hne]
    exact (clockPairMean_zero_pos hμ).trans (clockPairMean_strictMono hμ (hτ.pos x y hne))
  have hself (x : X) : clockMatrix μ τ x x = 0 := by delta clockMatrix; simp
  refine ⟨fun x y ↦ ?_, hself, hpos, fun x y z ↦ ?_⟩
  · delta clockMatrix
    rw [hτ.symm x y]
    exact if_congr eq_comm rfl rfl
  · by_cases hxy : x = y
    · subst y
      exact le_max_right _ _
    by_cases hyz : y = z
    · subst z
      exact le_max_left _ _
    by_cases hxz : x = z
    · subst z
      exact (hself x).le.trans ((hpos x y hxy).le.trans (le_max_left _ _))
    delta clockMatrix
    simp only [ite_eq_right hxy, ite_eq_right hyz, ite_eq_right hxz]
    rw [← (clockPairMean_strictMono hμ).monotone.map_max]
    exact (clockPairMean_strictMono hμ).monotone (hτ.three_point x y z)

/-- **UPGMA on the population clock distances.** In any reachable partition, two taxa in
one block have recorded distance exactly $p_{xy}$. This concerns the population matrix,
not the generally non-ultrametric empirical matrix.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 1; population consequence of exactness on ultrametrics. -/
theorem clockMatrix_upgma {X : Type} [Fintype X] [DecidableEq X] {τ : X → X → ℝ}
    (hτ : IsUltrametric τ) {μ : ℝ} (hμ : 0 < μ) {P : Finset (Finset X)} {c : X → X → ℝ}
    (hrun : UpgmaReaches (clockMatrix μ τ) P c) {B : Finset X} (hB : B ∈ P)
    {x y : X} (hx : x ∈ B) (hy : y ∈ B) : c x y = clockMatrix μ τ x y :=
  upgma_exact (clockMatrix_ultrametric hτ hμ) hrun hB hx hy

end Domains.Biology.Phylogenetics.ConcatenatedDistances
