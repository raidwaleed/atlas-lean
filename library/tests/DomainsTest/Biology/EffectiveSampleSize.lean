/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.EffectiveSampleSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests for the effective sample size of a mixed-model association test: unrelated individuals
have effective sample size `N`; for the pair covariance `!![2, 1; 1, 2]` a shared genotype has
effective sample size `2 / 3` and a discordant one `2`; the null test has level `α` at an explicit
Gaussian phenotype; the mean benchmark multiplier is computed for Gaussian genotypes; and the
spectral form of the multiplier is computed when every eigenvalue is `1`. -/

namespace DomainsTest.Biology.EffectiveSampleSize

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.ProximalContamination (mmChiSq)
open WantedExt.Biology.EffectiveSampleSizeWanted

/-- Unrelated individuals of unit variance have effective sample size `N`. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (w : ι → ℝ) (hw : w ≠ 0) :
    effectiveSampleSize 1 w = Fintype.card ι := by
  obtain ⟨⟨hq, -⟩, -, -, -, -, -, hN, -⟩ :=
    effective_sample_size.{0, 0, 0} 1 Matrix.PosDef.one w hw
  rw [inv_one, one_mulVec] at hq hN
  rw [hN, mul_div_assoc, div_self hq.ne', mul_one]

private theorem pair_posDef : (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      exact hx (by ext i; fin_cases i <;> simp [h.1, h.2])
    have hform : star x ⬝ᵥ (!![2, 1; 1, 2] *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hform]
    rcases hx' with h | h
    · linarith [sq_pos_of_ne_zero h, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · linarith [sq_pos_of_ne_zero h, sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]

private theorem pair_inv : (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
    !![2 / 3, -1 / 3; -1 / 3, 2 / 3] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Two positively correlated individuals who share a genotype count as `2 / 3` of a person. -/
example : effectiveSampleSize (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) ![1, 1] = 2 / 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := effective_sample_size.{0, 0, 0} _ pair_posDef ![1, 1]
    (fun h => by simpa using congrFun h 0)
  rw [(h (by norm_num [dotProduct, Fin.sum_univ_two])).2.2, pair_inv]
  norm_num [dotProduct, mulVec, Fin.sum_univ_two]

/-- With opposite genotypes the same two individuals count as `2`. -/
example : effectiveSampleSize (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) ![1, -1] = 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := effective_sample_size.{0, 0, 0} _ pair_posDef ![1, -1]
    (fun h => by simpa using congrFun h 0)
  rw [(h (by norm_num [dotProduct, Fin.sum_univ_two])).2.2, pair_inv]
  norm_num [dotProduct, mulVec, Fin.sum_univ_two]

/-- Under no effect the test has level `α`, here for the canonical phenotype with law
`N(0, V)`. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (V : Matrix ι ι ℝ) (hV : V.PosDef)
    (w : ι → ℝ) (hw : w ≠ 0) (α c : ℝ) (h0 : 0 < α) (h1 : α < 1)
    (hc : cdf (chiSquareMeasure 1) c = 1 - α) :
    (multivariateGaussian 0 V {y | c < mmChiSq V w y.ofLp}).toReal = α := by
  have hY : HasLaw (fun y : EuclideanSpace ℝ ι => WithLp.toLp 2 y.ofLp)
      (multivariateGaussian (WithLp.toLp 2 ((0 : ℝ) • w)) V) (multivariateGaussian 0 V) := by
    rw [zero_smul]
    exact HasLaw.id
  exact (((effective_sample_size.{0, 0, 0} V hV w hw).2.2.1 _ _ 0 _ hY).2.2.2.2.2 α c h0 h1 hc).2
    rfl

/-- The noncentrality is `β² wᵀV⁻¹w`, and the statistic has that noncentral law. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (V : Matrix ι ι ℝ) (hV : V.PosDef)
    (w : ι → ℝ) (hw : w ≠ 0) (β : ℝ) :
    HasLaw (fun y : EuclideanSpace ℝ ι => mmChiSq V w y.ofLp)
      (noncentralChiSquareOne (β ^ 2 * (w ⬝ᵥ (V⁻¹ *ᵥ w))))
      (multivariateGaussian (WithLp.toLp 2 (β • w)) V) := by
  obtain ⟨-, hlaw, hnc, -⟩ := (effective_sample_size.{0, 0, 0} V hV w hw).2.2.1 _ _ β
    (fun y : EuclideanSpace ℝ ι => y.ofLp) HasLaw.id
  rwa [hnc] at hlaw

/-- For Gaussian genotypes with covariance `S` the mean benchmark multiplier is
`tr(V⁻¹S) / N`. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (V S : Matrix ι ι ℝ)
    (hV : V.PosDef) (hS : S.PosSemidef) :
    ∫ y, benchmarkMultiplier V y.ofLp ∂(multivariateGaussian 0 S) =
      (V⁻¹ * S).trace / Fintype.card ι := by
  have hw : (fun _ : ι => (1 : ℝ)) ≠ 0 := fun h =>
    one_ne_zero (congrFun h (Classical.arbitrary ι))
  have hlaw : ∀ i, HasLaw (fun y : EuclideanSpace ℝ ι => y.ofLp i)
      (gaussianReal 0 (S i i).toNNReal) (multivariateGaussian 0 S) := fun i => by
    simpa using (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)).hasLaw
  have hmem : ∀ i, MemLp (fun y : EuclideanSpace ℝ ι => y.ofLp i) 2
      (multivariateGaussian 0 S) := fun i => by
    have hid : MemLp id 2 (gaussianReal 0 (S i i).toNNReal) := memLp_id_gaussianReal 2
    rw [← (hlaw i).map_eq] at hid
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hlaw i).aemeasurable).1 hid
  have hmean : ∀ i, ∫ y : EuclideanSpace ℝ ι, y.ofLp i ∂(multivariateGaussian 0 S) = 0 :=
    fun i => by rw [(hlaw i).integral_eq, integral_id_gaussianReal]
  have hcov : ∀ i j, cov[fun y : EuclideanSpace ℝ ι => y.ofLp i, fun y => y.ofLp j;
      multivariateGaussian 0 S] = S i j := covariance_eval_multivariateGaussian hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    effective_sample_size.{0, 0, 0} V hV (fun _ => 1) hw
  exact (h (EuclideanSpace ℝ ι) (multivariateGaussian 0 S) (fun y => y.ofLp) S hmem hmean
    hcov).2.2

/-- For identity relatedness and unit variance components the spectral form gives multiplier
`1 / 2`. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (((2 : ℝ) • (1 : Matrix ι ι ℝ))⁻¹ * 1).trace / (Fintype.card ι : ℝ) = 1 / 2 := by
  have hw : (fun _ : ι => (1 : ℝ)) ≠ 0 := fun h =>
    one_ne_zero (congrFun h (Classical.arbitrary ι))
  have heig : ∀ i, (Matrix.PosSemidef.one (n := ι) (R := ℝ)).isHermitian.eigenvalues i = 1 := by
    intro i
    have h := (Matrix.PosSemidef.one (n := ι) (R := ℝ)).isHermitian.eigenvalues_mem_spectrum_real i
    simpa using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩ := effective_sample_size.{0, 0, 0}
    ((2 : ℝ) • (1 : Matrix ι ι ℝ)) (Matrix.PosDef.one.smul two_pos) (fun _ => 1) hw
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [(h 1 Matrix.PosSemidef.one 1 1 (by rw [← add_smul]; norm_num)).1]
  simp only [heig, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  norm_num

end DomainsTest.Biology.EffectiveSampleSize
