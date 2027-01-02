/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Classical.FertilityZygoteLaw
public import Domains.Biology.PopulationGenetics.Selection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two fertility weights at a single autosomal locus

The genotypes of a diploid with alleles `A` and `a` are indexed as `AA`, `Aa`, `aa`.
The identities below are derived here from `FertilitySelection.zygoteLaw` for independent
parental genotypes with a common distribution. Time is measured in generations.
-/

open scoped NNReal
open Domains.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot (freqSimplex)
open Domains.Biology.PopulationGenetics.FertilitySelection (zygoteLaw)
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg (transmit_apply)
open MathlibExt.Biology.PopulationGenetics.Selection (diploidMeanFitness)

namespace Domains.Biology.PopulationGenetics.ParentalWeights

/-- The initial distribution in both sexes: Hardy–Weinberg proportions at allele frequency
`1/2` in genotype order `AA`, `Aa`, `aa`. -/
@[expose] public noncomputable def initial : freqSimplex 3 :=
  ⟨![1 / 4, 1 / 2, 1 / 4], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_three]⟩

/-- Fertility of an ordered pair: `r` for opposite homozygotes and `s` otherwise.
Rows and columns are both indexed by `AA`, `Aa`, `aa`. -/
@[expose] public def rates (r s : ℝ≥0) : Fin 3 → Fin 3 → ℝ≥0 :=
  ![![s, s, r], ![s, s, s], ![r, s, s]]

/-- Mean fertility for independent parents with common genotype frequencies `x`, in the
order `AA`, `Aa`, `aa`, and fertility matrix `rates r s`. -/
@[expose] public noncomputable def mean (r s : ℝ≥0) (x : Fin 3 → ℝ) : ℝ :=
  diploidMeanFitness x (fun i j => rates r s i j)

private theorem mean_initial (r s : ℝ≥0) : mean r s initial.val = (r + 7 * (s : ℝ)) / 8 := by
  norm_num [mean, diploidMeanFitness, Fin.sum_univ_three, rates, initial]
  ring

-- For either homozygote only one ordered pair of gametes contributes.
private theorem outer_mass (r s : ℝ≥0) (g : Fin 3) (hg : g = 0 ∨ g = 2) :
    (∑ i, ∑ j, initial.val i * initial.val j * rates r s i j *
      (zygoteLaw.cross i j g).toReal) = (s : ℝ) / 4 := by
  rcases hg with rfl | rfl <;>
    simp [zygoteLaw.cross, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
      zygoteLaw.genotype, ENNReal.toReal_mul] <;>
    norm_num [Fin.sum_univ_three, initial, rates, zygoteLaw.alleles, transmit_apply,
      ENNReal.inv_two_add_inv_two] <;> ring

private theorem law_coordinates (r s : ℝ≥0) (hm : 0 < mean r s initial.val) :
    let D := (r : ℝ) + 7 * s
    (zygoteLaw initial initial (rates r s) hm).val =
      ![2 * (s : ℝ) / D, ((r : ℝ) + 3 * s) / D, 2 * (s : ℝ) / D] := by
  intro D
  let z := zygoteLaw initial initial (rates r s) hm
  have hD : 0 < D := by
    rw [mean_initial] at hm
    dsimp [D]
    linarith
  have hz (g : Fin 3) (hg : g = 0 ∨ g = 2) : z.val g = 2 * (s : ℝ) / D := by
    change (∑ i, ∑ j, initial.val i * initial.val j * rates r s i j *
      (zygoteLaw.cross i j g).toReal) / mean r s initial.val = _
    rw [outer_mass r s g hg, mean_initial]
    change (s : ℝ) / 4 / (D / 8) = _
    field_simp
    ring
  have hsum := z.property.2
  rw [Fin.sum_univ_three, hz 0 (.inl rfl), hz 2 (.inr rfl)] at hsum
  have hmid : z.val 1 = ((r : ℝ) + 3 * s) / D := by
    field_simp at hsum ⊢
    dsimp [D] at hsum ⊢
    linarith
  funext g
  fin_cases g
  · exact hz 0 (.inl rfl)
  · exact hmid
  · exact hz 2 (.inr rfl)

/-- For distinct nonnegative fertilities `r` on opposite homozygotes and `s` on all other
ordered pairs, the matrix cannot factor into two nonnegative parental weights. Starting
both sexes at Hardy–Weinberg proportions with allele frequency `1/2`, mean fertility is
`D / 8 > 0` for `D = r + 7s`. In order `AA`, `Aa`, `aa` the resulting zygote law is
`(2s, r + 3s, 2s) / D`, not Hardy–Weinberg at any allele frequency in `[0, 1]`.
This includes either rate being zero. Derived here from `FertilitySelection.zygoteLaw`. -/
public theorem weighted_law_not_hw (r s : ℝ≥0) (hrs : r ≠ s) :
    let H := fun p : ℝ => ![p ^ 2, 2 * p * (1 - p), (1 - p) ^ 2]
    let D := (r : ℝ) + 7 * s
    initial.val = H (1 / 2) ∧
      (¬ ∃ a b : Fin 3 → ℝ≥0, ∀ i j, rates r s i j = a i * b j) ∧
      mean r s initial.val = D / 8 ∧ 0 < D / 8 ∧
      ∃ hm : 0 < mean r s initial.val,
        let z := zygoteLaw initial initial (rates r s) hm
        z.val = ![2 * (s : ℝ) / D, ((r : ℝ) + 3 * s) / D, 2 * (s : ℝ) / D] ∧
          ∀ p : Set.Icc (0 : ℝ) 1, z.val ≠ H p := by
  intro H D
  have hne : (r : ℝ) ≠ s := fun h => hrs (NNReal.coe_injective h)
  have hD : 0 < D := by
    unfold D
    rcases hne.lt_or_gt with h | h <;> linarith [r.coe_nonneg, s.coe_nonneg]
  have hpos := div_pos hD (by norm_num : (0 : ℝ) < 8)
  have hm : 0 < mean r s initial.val := (mean_initial r s).symm ▸ hpos
  have hz := law_coordinates r s hm
  refine ⟨by norm_num [initial, H], ?_, mean_initial r s, hpos, hm, hz, ?_⟩
  · rintro ⟨a, b, h⟩
    have hcorner : rates r s 0 2 * rates r s 2 0 = rates r s 0 0 * rates r s 2 2 := by
      simp only [h]
      ring
    exact hrs ((sq_eq_sq₀ zero_le zero_le).mp (by simpa [rates, sq] using hcorner))
  · intro p heq
    have h0 := congrFun (hz.symm.trans heq) 0
    have h2 := congrFun (hz.symm.trans heq) 2
    change 2 * (s : ℝ) / D = (p : ℝ) ^ 2 at h0
    change 2 * (s : ℝ) / D = (1 - (p : ℝ)) ^ 2 at h2
    have hp : (p : ℝ) = 1 / 2 := by linarith [h0.symm.trans h2]
    rw [hp, div_eq_iff hD.ne'] at h0
    unfold D at h0
    exact hne (by linarith)

/-- Start both sexes at `(1/4, 1/2, 1/4)` in order `AA`, `Aa`, `aa` and use the zygote law
as the common adult law one generation later. For distinct nonnegative rates `r` on opposite
homozygotes and `s` otherwise, the mean falls by `(r-s)²(r+15s)/(8(r+7s)²)`.
At `(1, 0)` it falls from `1/8` to zero, precluding normalization. The new law is `(0, 1, 0)`
with heterozygote frequency above the Hardy–Weinberg maximum `1/2`. At `(9, 1)` all rates
are positive, the new law is `(1/8, 3/4, 1/8)` and the mean falls from `2` to `5/4`.
These identities are derived here from `FertilitySelection.zygoteLaw`. -/
public theorem strict_drop_and_examples :
    (∀ r s : ℝ≥0, r ≠ s → ∃ hm : 0 < mean r s initial.val,
      let z := zygoteLaw initial initial (rates r s) hm
      let gap := ((r : ℝ) - s) ^ 2 * ((r : ℝ) + 15 * s) / (8 * ((r : ℝ) + 7 * s) ^ 2)
      mean r s initial.val - mean r s z.val = gap ∧ 0 < gap) ∧
    (∃ hm : 0 < mean 1 0 initial.val,
      let z := zygoteLaw initial initial (rates 1 0) hm
      mean 1 0 initial.val = 1 / 8 ∧ z.val = ![0, 1, 0] ∧ z.val 1 = 1 ∧
      IsGreatest ((fun p : ℝ => 2 * p * (1 - p)) '' Set.Icc 0 1) (1 / 2) ∧
      1 / 2 < z.val 1 ∧ mean 1 0 z.val = 0 ∧ ¬ 0 < mean 1 0 z.val) ∧
    (∃ hm : 0 < mean 9 1 initial.val,
      let z := zygoteLaw initial initial (rates 9 1) hm
      (∀ i j, 0 < rates 9 1 i j) ∧ z.val = ![1 / 8, 3 / 4, 1 / 8] ∧
      mean 9 1 initial.val = 2 ∧ mean 9 1 z.val = 5 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r s hrs
    obtain ⟨-, -, hx, hpos, hm, hz, -⟩ := weighted_law_not_hw r s hrs
    have hD : 0 < (r : ℝ) + 7 * s := by linarith
    refine ⟨hm, ?_, ?_⟩
    · rw [hx, hz]
      norm_num [mean, diploidMeanFitness, rates, Fin.sum_univ_three]
      field_simp
      ring
    · have hne : (r : ℝ) ≠ s := fun h => hrs (NNReal.coe_injective h)
      have hpos' : 0 < (r : ℝ) + 15 * s := by linarith [s.coe_nonneg]
      exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hpos')
        (mul_pos (by norm_num) (sq_pos_of_pos hD))
  · obtain ⟨-, -, hx, -, hm, hz, -⟩ := weighted_law_not_hw 1 0 one_ne_zero
    norm_num at hx hz
    have hzero : mean 1 0 (zygoteLaw initial initial (rates 1 0) hm).val = 0 := by
      rw [hz]
      norm_num [mean, diploidMeanFitness, rates, Fin.sum_univ_three]
    refine ⟨hm, hx, hz, ?_, ?_, ?_, hzero, not_lt.mpr hzero.le⟩
    · rw [hz]; rfl
    · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
      rintro _ ⟨p, -, rfl⟩
      nlinarith [sq_nonneg (2 * p - 1)]
    · norm_num [hz]
  · obtain ⟨-, -, hx, -, hm, hz, -⟩ := weighted_law_not_hw 9 1 (by norm_num)
    norm_num at hx hz
    refine ⟨hm, ?_, hz, hx, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [rates]
    · rw [hz]
      norm_num [mean, diploidMeanFitness, rates, Fin.sum_univ_three]

end Domains.Biology.PopulationGenetics.ParentalWeights
