/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Median
public import MathlibExt.Probability.BernoulliSumPmf
public import MathlibExt.Probability.PoissonWeakConvergence
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.PoissonWeakConvergence (binomialProbMeasure)
open scoped ProbabilityTheory

namespace WantedExt.Probability.ExactTwoSidedSignTestWanted

/-- Number of sample differences strictly above the hypothesized median. -/
noncomputable def positiveCount {n : ℕ} (x : Fin n → ℝ) (m₀ : ℝ) : ℕ :=
  (Finset.univ.filter fun i => m₀ < x i).card

/-- For natural numbers $n$ and $s$, let $B$ have the binomial distribution with $n$ trials and
success probability $1/2$. The exact two-sided sign-test p-value is $\Pr(|2B-n|\ge |2s-n|)$. -/
noncomputable def twoSidedPValue (n s : ℕ) : ℝ :=
  (binomialProbMeasure n ⟨1 / 2, by norm_num⟩ : Measure ℝ).real
    {x | |2 * x - (n : ℝ)| ≥ |2 * (s : ℝ) - (n : ℝ)|}

private lemma probReal_Ioi_and_Iic_of_isMedian_noAtoms
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν]
    {m₀ : ℝ} (hMedian : IsMedian ν m₀) :
    ν.real (Set.Ioi m₀) = 1 / 2 ∧ ν.real (Set.Iic m₀) = 1 / 2 := by
  have hsingle : ν {m₀} = 0 := by
    by_contra h
    exact NoAtoms.not_isAtom {m₀} (Measure.isAtom_singleton_iff.mpr (pos_iff_ne_zero.mpr h))
  have hIci_union : Set.Ici m₀ = {m₀} ∪ Set.Ioi m₀ := by
    ext x
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
    exact le_iff_eq_or_lt.trans (by rw [eq_comm])
  have hIci_eq : ν.real (Set.Ici m₀) = ν.real (Set.Ioi m₀) := by
    rw [hIci_union, measureReal_union (Set.disjoint_singleton_left.mpr (lt_irrefl m₀))
      measurableSet_Ioi, measureReal_def, hsingle, ENNReal.toReal_zero, zero_add]
  have hcompl : Set.Iic m₀ ∪ Set.Ioi m₀ = Set.univ := by
    ext x
    simp
  have hsum : ν.real (Set.Iic m₀) + ν.real (Set.Ioi m₀) = 1 := by
    rw [← measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, hcompl,
      probReal_univ]
  have hle1 : 1 / 2 ≤ ν.real (Set.Iic m₀) := hMedian.1
  have hle2 : 1 / 2 ≤ ν.real (Set.Ioi m₀) := hIci_eq ▸ hMedian.2
  constructor <;> linarith

private lemma measurable_indicatorNat (m₀ : ℝ) :
    Measurable (fun x : ℝ => if m₀ < x then (1 : ℕ) else 0) :=
  Measurable.ite (measurableSet_Ioi) measurable_const measurable_const

private lemma isBernoulliRV_indicator_of_median
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D : Ω → ℝ} (hMeas : Measurable D)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NoAtoms ν]
    (hLaw : HasLaw D ν μ) {m₀ : ℝ} (hMedian : IsMedian ν m₀) :
    IsBernoulliRV (fun ω => if m₀ < D ω then (1 : ℕ) else 0) μ (1 / 2) := by
  have hhalf := probReal_Ioi_and_Iic_of_isMedian_noAtoms ν hMedian
  have hp : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  refine ⟨hp, ?_⟩
  let f : ℝ → ℕ := fun x => if m₀ < x then 1 else 0
  have hf : Measurable f := measurable_indicatorNat m₀
  have hXmeas : Measurable (f ∘ D) := hf.comp hMeas
  refine ⟨hXmeas.aemeasurable, ?_⟩
  refine Measure.ext_of_measureReal_singleton fun k => ?_
  change (Measure.map (f ∘ D) μ).real {k} = _
  rw [map_measureReal_apply hXmeas (measurableSet_singleton k)]
  match k with
  | 0 =>
    have hpre : (f ∘ D) ⁻¹' {0} = D ⁻¹' Set.Iic m₀ := by
      ext ω
      simp [f, not_lt]
    rw [hpre, ← map_measureReal_apply hMeas measurableSet_Iic, hLaw.map_eq, hhalf.2]
    simp
    norm_num
  | 1 =>
    have hpre : (f ∘ D) ⁻¹' {1} = D ⁻¹' Set.Ioi m₀ := by
      ext ω
      simp [f]
    rw [hpre, ← map_measureReal_apply hMeas measurableSet_Ioi, hLaw.map_eq, hhalf.1]
    simp
  | k + 2 =>
    have hpre : (f ∘ D) ⁻¹' {k + 2} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, f]
      intro h
      split_ifs at h
      omega
    rw [hpre, measureReal_empty]
    simp [bernoulliMeasure, measureReal_def]

private lemma twoSidedPValue_eq_sum (n s : ℕ) :
    twoSidedPValue n s = (2 : ℝ)⁻¹ ^ n *
      ∑ j ∈ (Finset.range (n + 1)).filter
        (fun j : ℕ => |2 * (j : ℝ) - (n : ℝ)| ≥ |2 * (s : ℝ) - (n : ℝ)|),
        (n.choose j : ℝ) := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let E : Set ℝ := {x | |2 * x - (n : ℝ)| ≥ |2 * (s : ℝ) - (n : ℝ)|}
  change Bin(ℝ, n, p).real E = _
  have hsum_apply : ∀ (s : Finset ℕ) (m : ℕ → Measure ℝ) (A : Set ℝ),
      (∑ k ∈ s, m k) A = ∑ k ∈ s, m k A := by
    intro s m A
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp
  rw [measureReal_def, map_cast_binomial_eq_sum_dirac, hsum_apply]
  have hfin : ∀ j ∈ Finset.Iic n,
      (ENNReal.ofReal ((n.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j)) •
        Measure.dirac (j : ℝ)) E ≠ ⊤ := by
    intro j _
    simp only [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_sum hfin]
  have hIic : Finset.Iic n = Finset.range (n + 1) := by
    ext j
    simp
  rw [hIic, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j) = (2 : ℝ)⁻¹ ^ n := by
    have hp1 : (p : ℝ) = (2 : ℝ)⁻¹ := by norm_num [p]
    have hp2 : 1 - (p : ℝ) = (2 : ℝ)⁻¹ := by norm_num [p]
    rw [hp2, hp1, ← pow_add, Nat.add_sub_of_le hjle]
  have hnn : 0 ≤ (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j) :=
    binomial_nonneg
  have hE : MeasurableSet E := by
    have hcont : Continuous fun x : ℝ => |2 * x - (n : ℝ)| := by fun_prop
    exact (isClosed_le continuous_const hcont).measurableSet
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn,
    Measure.dirac_apply' (j : ℝ) hE]
  by_cases hmem : (j : ℝ) ∈ E
  · have hmem' : |2 * (j : ℝ) - (n : ℝ)| ≥ |2 * (s : ℝ) - (n : ℝ)| := hmem
    simp only [Set.indicator_of_mem hmem, Pi.one_apply, ENNReal.toReal_one, mul_one,
      hmem', ↓reduceIte, mul_assoc, hpow]
    ring
  · have hmem' : ¬(|2 * (j : ℝ) - (n : ℝ)| ≥ |2 * (s : ℝ) - (n : ℝ)|) := hmem
    simp only [Set.indicator_of_notMem hmem, ENNReal.toReal_zero, mul_zero,
      hmem', ↓reduceIte]

/-- **Exact two-sided sign test for a median.** Let `D₁, …, Dₙ` be independent,
identically distributed measurable real differences on a probability space, with `n ≥ 1`
and continuous common law `ν`. Continuity is expressed by `NoAtoms ν`, so ties at the
hypothesized population median `m₀` have probability zero. If `IsMedian ν m₀`, the positive
count `S = #{i : Dᵢ > m₀}`, cast to `ℝ`, has the binomial law `Bin(n, 1/2)`.
For every observed count `0 ≤ s ≤ n`, its exact two-sided p-value is the probability
of `|2S - n| ≥ |2s - n|`, equivalently
`2⁻ⁿ ∑_{0 ≤ j ≤ n, |2j - n| ≥ |2s - n|} binom(n, j)`.
Measurability is explicit so these counts and events define random variables and probabilities.
The Bernoulli-sum ingredient is `ProbabilityTheory.bernoulli_sum_pmf_iid`.

Sources: C. Geyer, *Nonparametric Tests and Confidence Intervals*, §§1.1–1.2,
https://www.stat.umn.edu/geyer/old03/5102/notes/rank.pdf;
Penn State STAT 500, Lesson 11, “The Sign Test”,
https://online.stat.psu.edu/stat500/Lesson11. -/
theorem hasLaw_positiveCount_and_twoSidedPValue
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) (D : Fin n → Ω → ℝ)
    (hMeas : ∀ i, Measurable (D i)) (hIndep : iIndepFun D μ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν]
    (hLaw : ∀ i, HasLaw (D i) ν μ) (m₀ : ℝ) (hMedian : IsMedian ν m₀) :
    HasLaw (fun ω => (positiveCount (fun i => D i ω) m₀ : ℝ))
      (binomialProbMeasure n ⟨1 / 2, by norm_num⟩ : Measure ℝ) μ ∧
    ∀ s : ℕ, s ≤ n →
      μ.real {ω | |2 * (positiveCount (fun i => D i ω) m₀ : ℝ) - (n : ℝ)| ≥
        |2 * (s : ℝ) - (n : ℝ)|} = twoSidedPValue n s ∧
      twoSidedPValue n s = (2 : ℝ)⁻¹ ^ n *
        ∑ j ∈ (Finset.range (n + 1)).filter
          (fun j : ℕ => |2 * (j : ℝ) - (n : ℝ)| ≥ |2 * (s : ℝ) - (n : ℝ)|),
          (n.choose j : ℝ) := by
  have _ : 1 ≤ n := hn
  let f : ℝ → ℕ := fun x => if m₀ < x then 1 else 0
  let X : Fin n → Ω → ℕ := fun i ω => f (D i ω)
  have hf : Measurable f := measurable_indicatorNat m₀
  have hXmeas : ∀ i, Measurable (X i) := fun i => hf.comp (hMeas i)
  have hXindep : iIndepFun X μ := hIndep.comp (fun _ => f) (fun _ => hf)
  have hXbern : ∀ i, IsBernoulliRV (X i) μ (1 / 2) := fun i =>
    isBernoulliRV_indicator_of_median μ (hMeas i) (hLaw i) hMedian
  have hS_eq : (fun ω => positiveCount (fun i => D i ω) m₀) = fun ω => ∑ i : Fin n, X i ω := by
    ext ω
    simp [positiveCount, X, f, Finset.sum_boole]
  have hSmeas : Measurable (fun ω => positiveCount (fun i => D i ω) m₀) := by
    rw [hS_eq]
    exact Finset.measurable_sum Finset.univ fun i _ => hXmeas i
  have hLawNat : HasLaw (fun ω => positiveCount (fun i => D i ω) m₀)
      Bin(n, ⟨1 / 2, by norm_num⟩) μ := by
    refine ⟨hSmeas.aemeasurable, ?_⟩
    refine Measure.ext_of_measureReal_singleton fun j => ?_
    rw [map_measureReal_apply hSmeas (measurableSet_singleton j), measureReal_def, hS_eq]
    have hpmf := bernoulli_sum_pmf_iid hXbern hXindep hXmeas j
    rw [hpmf, binomial_real_singleton]
  have hLawReal : HasLaw (fun ω => (positiveCount (fun i => D i ω) m₀ : ℝ))
      (binomialProbMeasure n ⟨1 / 2, by norm_num⟩ : Measure ℝ) μ := by
    have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
    refine ⟨(hcast.comp hSmeas).aemeasurable, ?_⟩
    change Measure.map ((Nat.cast : ℕ → ℝ) ∘ fun ω => positiveCount (fun i => D i ω) m₀) μ =
      Bin(ℝ, n, ⟨1 / 2, by norm_num⟩)
    rw [← Measure.map_map hcast hSmeas, hLawNat.map_eq]
  refine ⟨hLawReal, fun s _ => ⟨?_, twoSidedPValue_eq_sum n s⟩⟩
  let E : Set ℝ := {x | |2 * x - (n : ℝ)| ≥ |2 * (s : ℝ) - (n : ℝ)|}
  have hE : MeasurableSet E := by
    have hcont : Continuous fun x : ℝ => |2 * x - (n : ℝ)| := by fun_prop
    exact (isClosed_le continuous_const hcont).measurableSet
  have hpre :
      {ω | |2 * (positiveCount (fun i => D i ω) m₀ : ℝ) - (n : ℝ)| ≥ |2 * (s : ℝ) - (n : ℝ)|} =
        (fun ω => (positiveCount (fun i => D i ω) m₀ : ℝ)) ⁻¹' E := rfl
  have hSreal_meas : Measurable (fun ω => (positiveCount (fun i => D i ω) m₀ : ℝ)) :=
    measurable_from_top.comp hSmeas
  rw [hpre, ← map_measureReal_apply hSreal_meas hE, hLawReal.map_eq]
  rfl

end WantedExt.Probability.ExactTwoSidedSignTestWanted
