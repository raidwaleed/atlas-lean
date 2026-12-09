/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Poisson thinning with a position-dependent retention probability
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat

namespace MathlibExt.Probability.PoissonPointProcess

/-- For a finite intensity `μ₀` with total mass `m = μ₀(E)` and a retention function
`ρ : E → [0, 1]`, the measure on counting measures that is the sum over `n` of `exp(-m) / n!`
times `Measure.bind` of `μ₀ⁿ` with the following pointwise assignment of measures: given points
`x 1, …, x n`, draw independent Bernoulli marks with keep probabilities `ρ (x i)`, and return
the counting measure of the points whose mark is `true`, with multiplicity. For measurable `ρ`,
this is the law of the points of the mixed-binomial Poisson construction retained independently
given their locations, with keep probability `ρ(x)` (Last and Penrose, Definition 5.7). -/
noncomputable def thinnedPoissonPointProcess {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) [IsFiniteMeasure μ₀] (ρ : E → unitInterval) : Measure (Measure E) :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (Real.exp (-μ₀.real univ) / n !) •
    (Measure.pi fun _ : Fin n => μ₀).bind fun x =>
      (Measure.pi fun i : Fin n => bernoulliMeasure true false (ρ (x i))).map fun b =>
        ((countingMeasure fun i => (x i, b i)).restrict {z | z.2 = true}).map Prod.fst

section Helpers

private noncomputable def bernoulliWeight (p : unitInterval) (b : Bool) : ℝ≥0∞ :=
  if b then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))

private lemma bernoulliMeasure_singleton_eq (p : unitInterval) (b : Bool) :
    bernoulliMeasure true false p {b} = bernoulliWeight p b := by
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton _) (by decide) rfl]
    simp only [bernoulliWeight, Bool.false_eq_true, ↓reduceIte]
    rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.property.2)]
    rfl
  · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl (by decide)]
    simp only [bernoulliWeight, ↓reduceIte]
    rw [ENNReal.ofReal_eq_coe_nnreal p.property.1]
    rfl

private lemma lintegral_pi_bernoulli {n : ℕ} (p : Fin n → unitInterval)
    (f : (Fin n → Bool) → ℝ≥0∞) :
    (∫⁻ b, f b ∂(Measure.pi fun i => bernoulliMeasure true false (p i))) =
      ∑ b : Fin n → Bool, (∏ i, bernoulliWeight (p i) (b i)) * f b := by
  have hmeas : ∀ b : Fin n → Bool,
      (Measure.pi fun i => bernoulliMeasure true false (p i)) {b} =
        ∏ i, bernoulliWeight (p i) (b i) := by
    intro b
    have hsing : ({b} : Set (Fin n → Bool)) = Set.univ.pi (fun i => {b i}) := by
      ext c
      simp [funext_iff]
    rw [hsing, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => bernoulliMeasure_singleton_eq (p i) (b i)
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hmeas b, mul_comm]

private lemma finset_sum_measure_apply {ι E : Type*} [MeasurableSpace E]
    (s : Finset ι) (m : ι → Measure E) (A : Set E) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

private lemma kept_countingMeasure_eq {E : Type*} [MeasurableSpace E] {n : ℕ}
    (x : Fin n → E) (b : Fin n → Bool) :
    ((countingMeasure fun i => (x i, b i)).restrict {z | z.2 = true}).map Prod.fst =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => b i = true), Measure.dirac (x i) := by
  ext s hs
  have hset : MeasurableSet ({z : E × Bool | z.2 = true}) :=
    measurableSet_eq_fun measurable_snd measurable_const
  rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
    countingMeasure_apply _ ((measurable_fst hs).inter hset),
    finset_sum_measure_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hbi : b i = true
  · by_cases hxi : x i ∈ s <;>
      simp [Measure.dirac_apply' _ hs, Set.indicator, Set.mem_inter_iff, Set.mem_preimage, hbi, hxi]
  · simp [Set.indicator, Set.mem_inter_iff, hbi]

private lemma measurable_kept_sum {E : Type*} [MeasurableSpace E] {n : ℕ}
    (b : Fin n → Bool) :
    Measurable fun x : Fin n → E =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => b i = true), Measure.dirac (x i) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [finset_sum_measure_apply, Measure.dirac_apply' _ hs]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_one.indicator hs).comp (measurable_pi_apply i)

private lemma lintegral_fin_prod_ennreal {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) [IsFiniteMeasure μ₀] :
    ∀ {n : ℕ} (f : Fin n → E → ℝ≥0∞), (∀ i, Measurable (f i)) →
      (∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ : Fin n => μ₀)) =
        ∏ i, ∫⁻ y, f i y ∂μ₀ := by
  intro n
  induction n with
  | zero =>
    intro f _
    simp
  | succ n ih =>
    intro f hf
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₀) 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hcomp : (fun p : E × (Fin n → E) =>
        ∏ i : Fin (n + 1), f i (((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (n + 1) => E) 0).symm p) i)) =
        fun p => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
      funext ⟨x₀, y⟩
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ]
    have hmul := lintegral_prod_mul (μ := μ₀) (ν := Measure.pi fun _ : Fin n => μ₀)
      (f := f 0) (g := fun y : Fin n → E => ∏ j : Fin n, f j.succ (y j))
      (hf 0).aemeasurable
      (Finset.measurable_prod _ fun j _ =>
        (hf j.succ).comp (measurable_pi_apply j)).aemeasurable
    rw [hcomp, hmul, ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

private lemma pi_withDensity_eq {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) [IsFiniteMeasure μ₀] {n : ℕ}
    (g : Fin n → E → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) (hle : ∀ i x, g i x ≤ 1) :
    letI : ∀ i, IsFiniteMeasure (μ₀.withDensity (g i)) := fun i =>
      isFiniteMeasure_of_le μ₀ (by
        have h : μ₀.withDensity (g i) ≤ μ₀.withDensity (1 : E → ℝ≥0∞) :=
          withDensity_mono (Filter.Eventually.of_forall fun x => hle i x)
        simpa only [withDensity_one] using h)
    Measure.pi (fun i => μ₀.withDensity (g i)) =
      (Measure.pi fun _ : Fin n => μ₀).withDensity (fun x => ∏ i, g i (x i)) := by
  have : ∀ i, IsFiniteMeasure (μ₀.withDensity (g i)) := fun i =>
    isFiniteMeasure_of_le μ₀ (by
      have h : μ₀.withDensity (g i) ≤ μ₀.withDensity (1 : E → ℝ≥0∞) :=
        withDensity_mono (Filter.Eventually.of_forall fun x => hle i x)
      simpa only [withDensity_one] using h)
  refine (Measure.pi_eq (μ := fun i => μ₀.withDensity (g i)) fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : (∫⁻ x in Set.univ.pi s, ∏ i, g i (x i) ∂(Measure.pi fun _ : Fin n => μ₀)) =
      ∫⁻ x, ∏ i, (s i).indicator (g i) (x i) ∂(Measure.pi fun _ : Fin n => μ₀) := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    congr 1
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i, hi⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  rw [hind, lintegral_fin_prod_ennreal μ₀ (fun i => (s i).indicator (g i))
    (fun i => (hg i).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

private lemma lintegral_pi_kept_eq {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∀ {n : ℕ} (b : Fin n → Bool) (f : Measure E → ℝ≥0∞), Measurable f →
      (∫⁻ x, f (∑ i ∈ Finset.univ.filter (fun i : Fin n => b i = true), Measure.dirac (x i))
          ∂(Measure.pi fun i => if b i then μ else ν)) =
        ν univ ^ (n - (Finset.univ.filter (fun i : Fin n => b i = true)).card) *
          ∫⁻ y, f (countingMeasure y)
            ∂(Measure.pi fun _ :
              Fin (Finset.univ.filter (fun i : Fin n => b i = true)).card => μ) := by
  intro n
  induction n with
  | zero =>
    intro b f _
    simp [countingMeasure]
  | succ n ih =>
    intro b f hf
    have : ∀ (m : ℕ) (c : Fin m → Bool) (i : Fin m),
        IsFiniteMeasure (if c i = true then μ else ν) := fun _ c i => by
      cases c i
      · simp only [Bool.false_eq_true, ↓reduceIte]; infer_instance
      · simp only [↓reduceIte]; infer_instance
    let b' : Fin n → Bool := fun j => b j.succ
    let k' : ℕ := (Finset.univ.filter (fun j : Fin n => b' j = true)).card
    have hmp := (measurePreserving_piFinSuccAbove
      (fun i : Fin (n + 1) => if b i then μ else ν) 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hsum_split : ∀ (x₀ : E) (y : Fin n → E),
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => b i = true),
            Measure.dirac (Fin.insertNth 0 x₀ y i)) =
          (if b 0 = true then Measure.dirac x₀ else 0) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => b' j = true), Measure.dirac (y j) := by
      intro x₀ y
      rw [Finset.sum_filter, Fin.sum_univ_succ, Fin.insertNth_zero]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [b']
    have hcard_split :
        (Finset.univ.filter (fun i : Fin (n + 1) => b i = true)).card =
          (if b 0 = true then 1 else 0) + k' := by
      rw [Finset.card_filter, Fin.sum_univ_succ]
      congr 1
      exact (Finset.card_filter _ _).symm
    have hmeas_sum : Measurable fun p : E × (Fin n → E) =>
        f (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => b i = true),
          Measure.dirac (Fin.insertNth (α := fun _ => E) 0 p.1 p.2 i)) := by
      have hcomp : (fun p : E × (Fin n → E) =>
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => b i = true),
            Measure.dirac (Fin.insertNth (α := fun _ => E) 0 p.1 p.2 i)) =
          (fun x : Fin (n + 1) → E =>
            ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => b i = true),
              Measure.dirac (x i)) ∘
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm := by
        funext ⟨x₀, y⟩
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      exact hf.comp (hcomp ▸ (measurable_kept_sum b).comp (MeasurableEquiv.measurable _))
    simp only [Equiv.coe_fn_mk]
    rw [lintegral_prod _ hmeas_sum.aemeasurable]
    cases hb0 : b 0
    · -- b 0 = false
      simp only [hb0, Bool.false_eq_true, ↓reduceIte, zero_add] at hcard_split ⊢
      have hinner : ∀ x₀ : E,
          (∫⁻ y, f (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => b i = true),
              Measure.dirac (Fin.insertNth (α := fun _ => E) 0 x₀ y i))
            ∂(Measure.pi fun j : Fin n => if b' j then μ else ν)) =
          ν univ ^ (n - k') *
            ∫⁻ y, f (countingMeasure y) ∂(Measure.pi fun _ : Fin k' => μ) := by
        intro x₀
        simp only [hsum_split x₀, hb0, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ih b' f hf
      have hmeas_eq : (Measure.pi fun j : Fin n =>
          if b (Fin.succAbove 0 j) = true then μ else ν) =
          Measure.pi fun j : Fin n => if b' j = true then μ else ν := rfl
      rw [hmeas_eq]
      simp_rw [hinner]
      rw [lintegral_const, hcard_split]
      have hk'_le : k' ≤ n := by
        simpa [k'] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
      have hexp : n + 1 - k' = (n - k') + 1 := by omega
      rw [hexp, pow_succ]
      ring
    · -- b 0 = true
      simp only [hb0, ↓reduceIte] at hcard_split ⊢
      have hmeas_add : ∀ x₀ : E, Measurable (fun η : Measure E => f (Measure.dirac x₀ + η)) := by
        intro x₀
        refine hf.comp (Measure.measurable_of_measurable_coe _ fun s hs => ?_)
        simp only [FunLike.coe_add, Pi.add_apply]
        exact measurable_const.add (Measure.measurable_coe hs)
      have hinner : ∀ x₀ : E,
          (∫⁻ y, f (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => b i = true),
              Measure.dirac (Fin.insertNth (α := fun _ => E) 0 x₀ y i))
            ∂(Measure.pi fun j : Fin n => if b' j then μ else ν)) =
          ν univ ^ (n - k') *
            ∫⁻ y, f (Measure.dirac x₀ + countingMeasure y) ∂(Measure.pi fun _ : Fin k' => μ) := by
        intro x₀
        simp only [hsum_split x₀, hb0, ↓reduceIte]
        exact ih b' (fun η => f (Measure.dirac x₀ + η)) (hmeas_add x₀)
      have hmeas_eq : (Measure.pi fun j : Fin n =>
          if b (Fin.succAbove 0 j) = true then μ else ν) =
          Measure.pi fun j : Fin n => if b' j = true then μ else ν := rfl
      rw [hmeas_eq]
      simp_rw [hinner]
      rw [lintegral_const_mul _ (by
        have hm : Measurable (fun p : E × (Fin k' → E) =>
            f (Measure.dirac p.1 + countingMeasure p.2)) := by
          have heq : (fun p : E × (Fin k' → E) => Measure.dirac p.1 + countingMeasure p.2) =
              countingMeasure ∘
                (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) => E) 0).symm := by
            funext ⟨x₀, y⟩
            simp [countingMeasure, Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply,
              Fin.insertNthEquiv]
          exact hf.comp (heq ▸ (measurable_countingMeasure (k' + 1)).comp
            (MeasurableEquiv.measurable _))
        exact hm.lintegral_prod_right')]
      have hmp' := (measurePreserving_piFinSuccAbove (fun _ : Fin (k' + 1) => μ) 0).symm
      have hprod_eq : (∫⁻ x₀, ∫⁻ y, f (Measure.dirac x₀ + countingMeasure y)
          ∂(Measure.pi fun _ : Fin k' => μ) ∂μ) =
          ∫⁻ z, f (countingMeasure z) ∂(Measure.pi fun _ : Fin (k' + 1) => μ) := by
        rw [← hmp'.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
        have hcomp : (fun p : E × (Fin k' → E) =>
            f (countingMeasure ((MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin (k' + 1) => E) 0).symm p))) =
            fun p : E × (Fin k' → E) => f (Measure.dirac p.1 + countingMeasure p.2) := by
          funext ⟨x₀, y⟩
          simp [countingMeasure, Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv]
        rw [hcomp, lintegral_prod]
        have hm : Measurable (fun p : E × (Fin k' → E) =>
            f (Measure.dirac p.1 + countingMeasure p.2)) := by
          rw [← hcomp]
          exact hf.comp ((measurable_countingMeasure (k' + 1)).comp
            (MeasurableEquiv.measurable _))
        exact hm.aemeasurable
      rw [hprod_eq]
      have hsub : n + 1 - (1 + k') = n - k' := by omega
      have hcard' : (Finset.univ.filter (fun i : Fin (n + 1) => b i = true)).card = k' + 1 := by
        omega
      rw [hcard_split, hsub]
      have hcast : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂),
          (∫⁻ z, f (countingMeasure z) ∂(Measure.pi fun _ : Fin m₁ => μ)) =
          ∫⁻ z, f (countingMeasure z) ∂(Measure.pi fun _ : Fin m₂ => μ) := by
        intro m₁ m₂ h; subst h; rfl
      rw [hcast (k' + 1) (1 + k') (by omega)]

private lemma card_bool_filter_eq (n k : ℕ) :
    (Finset.univ.filter (fun b : Fin n → Bool =>
      (Finset.univ.filter (fun i : Fin n => b i = true)).card = k)).card = n.choose k := by
  have heq : (Finset.univ.filter (fun b : Fin n → Bool =>
      (Finset.univ.filter (fun i : Fin n => b i = true)).card = k)).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun b _ => Finset.univ.filter (fun i : Fin n => b i = true)) ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hb).2⟩
    · intro b₁ _ b₂ _ heq
      funext i
      have hiff : b₁ i = true ↔ b₂ i = true := by
        simpa [Finset.ext_iff] using congrArg (fun s => i ∈ s) heq
      cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        convert hs.2 using 2
        ext i
        simp
      · ext i
        simp
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma lintegral_finset_sum_ennreal {ι α : Type*} [MeasurableSpace α]
    (m : Measure α) (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂m) = ∑ i ∈ s, ∫⁻ x, f i x ∂m := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    rw [lintegral_add_left (hf a (Finset.mem_cons_self a s)),
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

end Helpers

/-- **Position-dependent thinning.** For an arbitrary measurable space and finite intensity
`μ₀`, independently retaining each point with measurable probability `ρ` yields the Poisson
point process with intensity `μ(A) = ∫⁻ x in A, ρ(x) ∂μ₀`. The input law is the explicit
mixed-binomial construction with a conditional product of Bernoulli marks. The joint count
law on every finite family of pairwise disjoint measurable sets is the product of Poisson
laws with means `μ(A i)`. No positivity of the total intensity is required, and retention
probabilities zero and one are allowed.

Source: G. Last and M. Penrose, *Lectures on the Poisson Process* (2017), authors' version
of 21 August 2017, Definition 3.1, Proposition 3.5, Definition 5.3, Proposition 5.5, Theorem 5.6,
Definition 5.7 and Corollary 5.9:
https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf. -/
theorem poissonPointProcess_thinning {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) [IsFiniteMeasure μ₀] (ρ : E → unitInterval) (hρ : Measurable ρ) :
    let μ := μ₀.withDensity (fun x => ENNReal.ofReal (ρ x : ℝ))
    letI : IsFiniteMeasure μ := isFiniteMeasure_of_le μ₀ (by
      have hle : μ ≤ μ₀.withDensity (1 : E → ℝ≥0∞) :=
        withDensity_mono (Filter.Eventually.of_forall fun x =>
          by simpa using ENNReal.ofReal_le_ofReal (ρ x).property.2)
      simpa only [withDensity_one] using hle)
    thinnedPoissonPointProcess μ₀ ρ = poissonPointProcess μ ∧
      ∀ (ι : Type*) [Fintype ι] (A : ι → Set E),
        (∀ i, MeasurableSet (A i)) → Pairwise (Disjoint on A) →
          (thinnedPoissonPointProcess μ₀ ρ).map (fun η i => η (A i)) =
            Measure.pi fun i =>
              (poissonMeasure (μ (A i)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞) := by
  dsimp only
  let μ := μ₀.withDensity (fun x => ENNReal.ofReal (ρ x : ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le μ₀ (by
    have hle : μ ≤ μ₀.withDensity (1 : E → ℝ≥0∞) :=
      withDensity_mono (Filter.Eventually.of_forall fun x =>
        by simpa using ENNReal.ofReal_le_ofReal (ρ x).property.2)
    simpa only [withDensity_one] using hle)
  let ν := μ₀.withDensity (fun x => ENNReal.ofReal (1 - (ρ x : ℝ)))
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ₀ (by
    have hle : ν ≤ μ₀.withDensity (1 : E → ℝ≥0∞) :=
      withDensity_mono (Filter.Eventually.of_forall fun x => by
        have h1 : 1 - (ρ x : ℝ) ≤ 1 := by linarith [(ρ x).property.1]
        simpa using ENNReal.ofReal_le_ofReal h1)
    simpa only [withDensity_one] using hle)
  have hρ_val : Measurable (fun x : E => (ρ x : ℝ)) := continuous_subtype_val.measurable.comp hρ
  have hρ_enn : Measurable (fun x : E => ENNReal.ofReal (ρ x : ℝ)) :=
    ENNReal.measurable_ofReal.comp hρ_val
  have h1ρ_enn : Measurable (fun x : E => ENNReal.ofReal (1 - (ρ x : ℝ))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hρ_val)
  have hμν : μ + ν = μ₀ := by
    have hadd : μ + ν = μ₀.withDensity (fun x =>
        ENNReal.ofReal (ρ x : ℝ) + ENNReal.ofReal (1 - (ρ x : ℝ))) :=
      (withDensity_add_left hρ_enn _).symm
    rw [hadd]
    have h1 : (fun x => ENNReal.ofReal (ρ x : ℝ) + ENNReal.ofReal (1 - (ρ x : ℝ))) = 1 := by
      funext x
      rw [← ENNReal.ofReal_add (ρ x).property.1 (sub_nonneg.mpr (ρ x).property.2)]
      simp
    rw [h1, withDensity_one]
  have hreal_sum : μ₀.real univ = μ.real univ + ν.real univ := by
    have h1 : μ₀ univ = μ univ + ν univ := by rw [← hμν]; rfl
    simp only [measureReal_def, h1,
      ENNReal.toReal_add (measure_ne_top μ univ) (measure_ne_top ν univ)]
  have hmain : thinnedPoissonPointProcess μ₀ ρ = poissonPointProcess μ := by
    ext S hS
    simp only [thinnedPoissonPointProcess, poissonPointProcess, Measure.sum_apply _ hS,
      smul_apply, smul_eq_mul]
    have hterm : ∀ n : ℕ,
        ((Measure.pi fun _ : Fin n => μ₀).bind fun x =>
          (Measure.pi fun i : Fin n => bernoulliMeasure true false (ρ (x i))).map fun b =>
            ((countingMeasure fun i => (x i, b i)).restrict {z | z.2 = true}).map Prod.fst) S =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℕ) : ℝ≥0∞) * ν univ ^ (n - k) *
            ((Measure.pi fun _ : Fin k => μ).map countingMeasure) S := by
      intro n
      have hmeas_inner : ∀ x : Fin n → E,
          ((Measure.pi fun i : Fin n => bernoulliMeasure true false (ρ (x i))).map fun b =>
            ((countingMeasure fun i => (x i, b i)).restrict {z | z.2 = true}).map Prod.fst) S =
          ∑ b : Fin n → Bool, (∏ i, bernoulliWeight (ρ (x i)) (b i)) *
            S.indicator 1
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => b i = true), Measure.dirac (x i)) := by
        intro x
        rw [Measure.map_apply (measurable_of_countable _) hS,
          ← lintegral_indicator_one (measurable_of_countable _ hS)]
        have hind : (fun b : Fin n → Bool =>
            (((fun b => ((countingMeasure fun i => (x i, b i)).restrict
              {z | z.2 = true}).map Prod.fst) ⁻¹' S).indicator (1 : (Fin n → Bool) → ℝ≥0∞) b)) =
            fun b : Fin n → Bool => S.indicator 1
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => b i = true), Measure.dirac (x i)) := by
          funext b
          rw [← kept_countingMeasure_eq x b]
          by_cases hmem : ((countingMeasure fun i => (x i, b i)).restrict
              {z | z.2 = true}).map Prod.fst ∈ S
          · simp [Set.indicator, hmem]
          · simp [Set.indicator, hmem]
        rw [hind]
        exact lintegral_pi_bernoulli (fun i => ρ (x i)) _
      have hmeas_bind : Measurable fun x : Fin n → E =>
          (Measure.pi fun i : Fin n => bernoulliMeasure true false (ρ (x i))).map fun b =>
            ((countingMeasure fun i => (x i, b i)).restrict {z | z.2 = true}).map Prod.fst := by
        refine Measure.measurable_of_measurable_coe _ fun T hT => ?_
        have hrew : (fun x : Fin n → E =>
            ((Measure.pi fun i : Fin n => bernoulliMeasure true false (ρ (x i))).map fun b =>
              ((countingMeasure fun i => (x i, b i)).restrict {z | z.2 = true}).map Prod.fst) T) =
            fun x => ∑ b : Fin n → Bool, (∏ i, bernoulliWeight (ρ (x i)) (b i)) *
              T.indicator 1
                (∑ i ∈ Finset.univ.filter (fun i : Fin n => b i = true), Measure.dirac (x i)) := by
          funext x
          rw [Measure.map_apply (measurable_of_countable _) hT,
            ← lintegral_indicator_one (measurable_of_countable _ hT)]
          have hind : (fun b : Fin n → Bool =>
              (((fun b => ((countingMeasure fun i => (x i, b i)).restrict
                {z | z.2 = true}).map Prod.fst) ⁻¹' T).indicator (1 : (Fin n → Bool) → ℝ≥0∞) b)) =
              fun b : Fin n → Bool => T.indicator 1
                (∑ i ∈ Finset.univ.filter (fun i : Fin n => b i = true), Measure.dirac (x i)) := by
            funext b
            rw [← kept_countingMeasure_eq x b]
            by_cases hmem : ((countingMeasure fun i => (x i, b i)).restrict
                {z | z.2 = true}).map Prod.fst ∈ T
            · simp [Set.indicator, hmem]
            · simp [Set.indicator, hmem]
          rw [hind]
          exact lintegral_pi_bernoulli (fun i => ρ (x i)) _
        rw [hrew]
        refine Finset.measurable_sum _ fun b _ => Measurable.mul ?_ ?_
        · refine Finset.measurable_prod _ fun i _ => ?_
          cases hbi : b i
          · exact h1ρ_enn.comp (measurable_pi_apply i)
          · exact hρ_enn.comp (measurable_pi_apply i)
        · exact (measurable_one.indicator hT).comp (measurable_kept_sum b)
      rw [Measure.bind_apply hS hmeas_bind.aemeasurable]
      simp_rw [hmeas_inner]
      rw [lintegral_finset_sum_ennreal (Measure.pi fun _ : Fin n => μ₀) Finset.univ
        (fun b x => (∏ i, bernoulliWeight (ρ (x i)) (b i)) *
          S.indicator 1
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => b i = true), Measure.dirac (x i)))
        fun b _ => Measurable.mul
          (Finset.measurable_prod _ fun i _ => by
            dsimp only [bernoulliWeight]
            cases hbi : b i
            · exact h1ρ_enn.comp (measurable_pi_apply i)
            · exact hρ_enn.comp (measurable_pi_apply i))
          ((measurable_one.indicator hS).comp (measurable_kept_sum b))]
      have hterm_b : ∀ b : Fin n → Bool,
          (∫⁻ x, (∏ i, bernoulliWeight (ρ (x i)) (b i)) *
              S.indicator 1
                (∑ i ∈ Finset.univ.filter (fun i : Fin n => b i = true), Measure.dirac (x i))
              ∂(Measure.pi fun _ : Fin n => μ₀)) =
            ν univ ^ (n - (Finset.univ.filter (fun i : Fin n => b i = true)).card) *
              ((Measure.pi fun _ : Fin (Finset.univ.filter (fun i : Fin n => b i = true)).card =>
                μ).map countingMeasure) S := by
        intro b
        let g : Fin n → E → ℝ≥0∞ := fun i x => bernoulliWeight (ρ x) (b i)
        have hg_meas : ∀ i, Measurable (g i) := fun i => by
          dsimp only [g, bernoulliWeight]
          cases b i <;> [exact h1ρ_enn; exact hρ_enn]
        have hg_le : ∀ i x, g i x ≤ 1 := fun i x => by
          dsimp only [g, bernoulliWeight]
          cases b i
          · have h1 : 1 - (ρ x : ℝ) ≤ 1 := by linarith [(ρ x).property.1]
            simpa using ENNReal.ofReal_le_ofReal h1
          · simpa using ENNReal.ofReal_le_ofReal (ρ x).property.2
        have hwd := pi_withDensity_eq μ₀ g hg_meas hg_le
        have hmeas_g : ∀ i, μ₀.withDensity (g i) = if b i then μ else ν := fun i => by
          dsimp only [g, bernoulliWeight, μ, ν]
          cases b i <;> rfl
        have hprod_meas : Measurable fun x : Fin n → E => ∏ i, g i (x i) :=
          Finset.measurable_prod _ fun i _ => (hg_meas i).comp (measurable_pi_apply i)
        have hlhs : (∫⁻ x, (∏ i, g i (x i)) *
            S.indicator 1
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => b i = true), Measure.dirac (x i))
            ∂(Measure.pi fun _ : Fin n => μ₀)) =
          ∫⁻ x, S.indicator 1
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => b i = true), Measure.dirac (x i))
            ∂(Measure.pi fun i => if b i then μ else ν) := by
          simp_rw [← hmeas_g]
          rw [hwd]
          symm
          exact lintegral_withDensity_eq_lintegral_mul _ hprod_meas
            ((measurable_one.indicator hS).comp (measurable_kept_sum b))
        rw [hlhs, lintegral_pi_kept_eq μ ν b (S.indicator 1) (measurable_one.indicator hS),
          Measure.map_apply (measurable_countingMeasure _) hS,
          ← lintegral_indicator_one (measurable_countingMeasure _ hS)]
        congr 1
      simp_rw [hterm_b]
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun b : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => b i = true)).card)
        (t := Finset.range (n + 1)) (fun b _ => by
          rw [Finset.mem_range]
          have hle : (Finset.univ.filter (fun i : Fin n => b i = true)).card ≤ n := by
            simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
          exact Nat.lt_succ_of_le hle)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hconst : ∀ b ∈ Finset.univ.filter (fun b : Fin n → Bool =>
          (Finset.univ.filter (fun i : Fin n => b i = true)).card = k),
          ν univ ^ (n - (Finset.univ.filter (fun i : Fin n => b i = true)).card) *
            ((Measure.pi fun _ : Fin (Finset.univ.filter (fun i : Fin n => b i = true)).card =>
              μ).map countingMeasure) S =
          ν univ ^ (n - k) * ((Measure.pi fun _ : Fin k => μ).map countingMeasure) S := by
        intro b hb
        have hk := (Finset.mem_filter.mp hb).2
        subst hk
        rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_bool_filter_eq,
        mul_assoc]
    simp_rw [hterm, Finset.mul_sum]
    -- Reindex ∑' n, ∑ k ≤ n as ∑' k, ∑' m (with n = k + m)
    have hreindex :
        (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
          ENNReal.ofReal (Real.exp (-μ₀.real univ) / n !) *
            (((n.choose k : ℕ) : ℝ≥0∞) * ν univ ^ (n - k) *
              ((Measure.pi fun _ : Fin k => μ).map countingMeasure) S)) =
        ∑' p : ℕ × ℕ,
          ENNReal.ofReal (Real.exp (-μ.real univ) / p.1 !) *
            ((Measure.pi fun _ : Fin p.1 => μ).map countingMeasure) S *
            (ENNReal.ofReal (Real.exp (-ν.real univ) / p.2 !) * ν univ ^ p.2) := by
      let f : ℕ × ℕ → ℝ≥0∞ := fun p =>
        ENNReal.ofReal (Real.exp (-μ₀.real univ) / ((p.1 + p.2) ! : ℝ)) *
          ((((p.1 + p.2).choose p.1 : ℕ) : ℝ≥0∞) * ν univ ^ p.2 *
            ((Measure.pi fun _ : Fin p.1 => μ).map countingMeasure) S)
      have hfeq : ∀ p : ℕ × ℕ, f p =
          ENNReal.ofReal (Real.exp (-μ.real univ) / (p.1 ! : ℝ)) *
            ((Measure.pi fun _ : Fin p.1 => μ).map countingMeasure) S *
            (ENNReal.ofReal (Real.exp (-ν.real univ) / (p.2 ! : ℝ)) * ν univ ^ p.2) := by
        intro ⟨k, m⟩
        dsimp only [f]
        have hcoef : ENNReal.ofReal (Real.exp (-μ₀.real univ) / ((k + m) ! : ℝ)) *
            (((k + m).choose k : ℕ) : ℝ≥0∞) =
            ENNReal.ofReal (Real.exp (-μ.real univ) / (k ! : ℝ)) *
              ENNReal.ofReal (Real.exp (-ν.real univ) / (m ! : ℝ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hch : (((k + m).choose k : ℕ) : ℝ) * (k ! : ℝ) * (m ! : ℝ) = ((k + m) ! : ℝ) := by
            have h0 : (k + m).choose k * k ! * m ! = (k + m) ! := by
              rw [Nat.choose_symm_add]
              exact Nat.add_choose_mul_factorial_mul_factorial k m
            have h : (((k + m).choose k * k ! * m ! : ℕ) : ℝ) = ((k + m) ! : ℝ) :=
              congrArg Nat.cast h0
            simpa only [Nat.cast_mul] using h
          have hk! : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hm! : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have hkm! : ((k + m) ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + m))
          rw [hreal_sum, neg_add, Real.exp_add]
          field_simp [hk!, hm!, hkm!]
          nlinarith [hch]
        calc
          ENNReal.ofReal (Real.exp (-μ₀.real univ) / ((k + m) ! : ℝ)) *
              ((((k + m).choose k : ℕ) : ℝ≥0∞) * ν univ ^ m *
                ((Measure.pi fun _ : Fin k => μ).map countingMeasure) S)
              = (ENNReal.ofReal (Real.exp (-μ₀.real univ) / ((k + m) ! : ℝ)) *
                  (((k + m).choose k : ℕ) : ℝ≥0∞)) * ν univ ^ m *
                  ((Measure.pi fun _ : Fin k => μ).map countingMeasure) S := by ring
          _ = ENNReal.ofReal (Real.exp (-μ.real univ) / (k ! : ℝ)) *
                ENNReal.ofReal (Real.exp (-ν.real univ) / (m ! : ℝ)) * ν univ ^ m *
                ((Measure.pi fun _ : Fin k => μ).map countingMeasure) S := by rw [hcoef]
          _ = _ := by ring
      simp_rw [← hfeq]
      rw [← tsum_fiberwise f (fun p => p.1 + p.2)]
      refine tsum_congr fun n => ?_
      let e : Fin (n + 1) ≃ ↑((fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' {n}) :=
        { toFun := fun k => ⟨(k.val, n - k.val), by change k.val + (n - k.val) = n; omega⟩
          invFun := fun p => ⟨p.1.1, by have hp : p.1.1 + p.1.2 = n := p.2; omega⟩
          left_inv := fun k => Fin.ext rfl
          right_inv := fun ⟨⟨k, m⟩, h⟩ =>
            Subtype.ext (Prod.ext rfl (by dsimp only; have hp : k + m = n := h; omega)) }
      symm
      rw [← Equiv.tsum_eq e, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hadd : k.val + (n - k.val) = n := by omega
      simp only [e, Equiv.coe_fn_mk, f, hadd]
    rw [hreindex, tsum_prod']
    refine tsum_congr fun k => ?_
    exact (ENNReal.tsum_mul_left
      (a := ENNReal.ofReal (Real.exp (-μ.real univ) / (k ! : ℝ)) *
        ((Measure.pi fun _ : Fin k => μ).map countingMeasure) S)
      (f := fun b : ℕ =>
        ENNReal.ofReal (Real.exp (-ν.real univ) / (b ! : ℝ)) * ν univ ^ b)).trans
      (by rw [tsum_coeff_mul_pow ν, mul_one])
  refine ⟨hmain, fun ι _ A hA hd => ?_⟩
  rw [hmain]
  exact map_apply_pi μ A hA hd

end MathlibExt.Probability.PoissonPointProcess
