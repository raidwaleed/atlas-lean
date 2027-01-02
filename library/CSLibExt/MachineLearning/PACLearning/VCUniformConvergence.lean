/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.UniformConvergenceERM
public import CSLibExt.MachineLearning.PACLearning.VCClassCovering
public import CSLibExt.MachineLearning.RademacherGeneralization
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Classes of finite VC dimension have uniform convergence

Let $\mathcal H$ be a class of binary classifiers on a measurable space $X$ of finite VC dimension
$d$, with measurable misclassification sets $\{(x, y) \mid h(x) \ne y\}$ and pointwise separable
0-1 losses (a countable subclass approximates every loss pointwise along a sequence), and let $D$
be a probability law on $X \times \{0, 1\}$.

* For every sample size $m \ge 1$ and $\delta \in (0, 1]$, with probability at least $1 - \delta$
  over $m$ independent draws $S$ from $D$, every $h \in \mathcal H$ satisfies
  $|L_S(h) - L_D(h)| \le (28 + 72\sqrt d)/\sqrt m + \sqrt{\log(2/\delta)/(2m)}$
  (`measureReal_isRepresentative_zeroOneLoss_ge`).
* Hence $\mathcal H$ has the uniform convergence property with sample size
  $m^{UC}(\varepsilon, \delta) \le \lceil 50000\,(d + \log(2/\delta))/\varepsilon^2 \rceil$ for all
  $\varepsilon, \delta \in (0, 1)$, including $d = 0$
  (`isUniformConvergenceBound_of_hasFiniteVCDim`).
* Consequently empirical risk minimization learns $\mathcal H$ over all laws with sample complexity
  at most $\max(1, \lceil 200000\,(d + \log(2/\delta))/\varepsilon^2 \rceil)$
  (`sampleComplexity_le_of_hasFiniteVCDim`).

The proof combines the concentration of the two one-sided uniform deviations around their means,
the symmetrization bound of each mean by twice the Rademacher complexity, and the chaining bound
$(14 + 36\sqrt d)/\sqrt m$ on the empirical Rademacher complexity of the 0-1 losses.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014).
-/

@[expose] public section

open MeasureTheory Real
open Cslib.MachineLearning.Rademacher
open MathlibExt.Probability.UniformLawsWanted (PointwiseSeparable integrable_of_abs_le)
open CSLibExt.MachineLearning.GeneralizationBounds (empiricalRisk risk)
open scoped NNReal Pointwise

namespace Cslib.MachineLearning.PACLearning

variable {X : Type*} [MeasurableSpace X]

/-! ### Auxiliary facts on the 0-1 losses of a class -/

omit [MeasurableSpace X] in
-- The negated losses have the negated value vectors.
private theorem sampleValues_neg {ι : Type*} (F : ι → X × Bool → ℝ) {m : ℕ}
    (S : Fin m → X × Bool) :
    sampleValues (Set.range fun j z ↦ -F j z) S = (-1 : ℝ) • sampleValues (Set.range F) S := by
  ext v
  constructor
  · rintro ⟨f, ⟨j, rfl⟩, rfl⟩
    exact Set.mem_smul_set.2 ⟨fun k ↦ F j (S k), ⟨F j, ⟨j, rfl⟩, rfl⟩, by funext k; simp⟩
  · intro hv
    obtain ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩ := Set.mem_smul_set.1 hv
    exact ⟨fun z ↦ -F j z, ⟨j, rfl⟩, by funext k; simp⟩

omit [MeasurableSpace X] in
-- Negating the losses keeps pointwise separability.
private theorem pointwiseSeparable_neg {ι : Type*} {F : ι → X × Bool → ℝ}
    (hsep : PointwiseSeparable F) : PointwiseSeparable fun j z ↦ -F j z := by
  obtain ⟨s, hs, hdense⟩ := hsep
  refine ⟨s, hs, fun j ↦ ?_⟩
  obtain ⟨seq, hmem, hconv⟩ := hdense j
  exact ⟨seq, hmem, fun z ↦ (hconv z).neg⟩

-- The one-sided gap of the negated losses is the deviation of the empirical risks above the
-- risks.
private theorem supOneSidedGap_neg {ι : Type*} (D : Measure (X × Bool)) (F : ι → X × Bool → ℝ)
    {m : ℕ} (S : Fin m → X × Bool) :
    supOneSidedGap D (fun j z ↦ -F j z) S = ⨆ j, ((m : ℝ)⁻¹ * ∑ k, F j (S k) - ∫ z, F j z ∂D) := by
  unfold supOneSidedGap
  congr 1
  funext j
  rw [integral_neg, Finset.sum_neg_distrib, mul_neg]
  ring

-- The population Rademacher complexity of the 0-1 losses of a VC class is at most
-- `(14 + 36 √d) / √m`, and so is that of the negated losses.
private theorem populationRademacher_le {H : ConceptClass X Bool} (hH : HasFiniteVCDim H)
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    populationRademacher D (fun (h : H) z ↦ s * zeroOneLoss (h : X → Bool) z) m ≤
      (14 + 36 * √(vcDim H)) / √m := by
  set B := (14 + 36 * √(vcDim H : ℝ)) / √m
  have hR : ∀ S : Fin m → X × Bool,
      rademacherComplexity (sampleValues (Set.range fun (h : H) z ↦
        s * zeroOneLoss (h : X → Bool) z) S) ≤ B := fun S ↦ by
    have hset : sampleValues (Set.range fun (h : H) z ↦ s * zeroOneLoss (h : X → Bool) z) S =
        s • sampleValues ((fun h ↦ zeroOneLoss h) '' H) S := by
      ext v
      constructor
      · rintro ⟨f, ⟨h, rfl⟩, rfl⟩
        exact Set.mem_smul_set.2 ⟨fun k ↦ zeroOneLoss (h : X → Bool) (S k),
          ⟨zeroOneLoss (h : X → Bool), ⟨h, h.2, rfl⟩, rfl⟩, by funext k; simp⟩
      · intro hv
        obtain ⟨_, ⟨_, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩ := Set.mem_smul_set.1 hv
        exact ⟨fun z ↦ s * zeroOneLoss h z, ⟨⟨h, hh⟩, rfl⟩, by funext k; simp⟩
    rw [hset, rademacherComplexity_smul]
    have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [habs, one_mul]
    exact rademacherComplexity_zeroOneLoss_le hH hm S
  have hB : 0 ≤ B := by positivity
  unfold populationRademacher
  by_cases hint : Integrable (fun S : Fin m → X × Bool ↦ rademacherComplexity (sampleValues
      (Set.range fun (h : H) z ↦ s * zeroOneLoss (h : X → Bool) z) S))
      (Measure.pi fun _ : Fin m ↦ D)
  · calc _ ≤ ∫ _S, B ∂(Measure.pi fun _ : Fin m ↦ D) :=
          integral_mono hint (integrable_const B) hR
      _ = B := by simp
  · rw [integral_undef hint]
    exact hB

/-! ### Uniform convergence -/

/-- **Uniform convergence of the 0-1 loss of a VC class, high-probability form: let $\mathcal H$
be a class of binary classifiers on $X$ of finite VC dimension $d$ with measurable
misclassification sets and pointwise separable 0-1 losses, let $D$ be a probability law on
$X \times \{0, 1\}$, $m \ge 1$ and $\delta \in (0, 1]$. Then with probability at least $1 - \delta$
over $m$ independent draws $S$ from $D$, every $h \in \mathcal H$ has integrable loss and
$|L_S(h) - L_D(h)| \le (28 + 72\sqrt d)/\sqrt m + \sqrt{\log(2/\delta)/(2m)}$.** Here $L_S$ is the
empirical risk and $L_D$ the risk; the probability of a possibly nonmeasurable event is its outer
measure.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
theorem measureReal_isRepresentative_zeroOneLoss_ge {H : ConceptClass X Bool}
    (hH : HasFiniteVCDim H) (hmeas : ∀ h ∈ H, MeasurableSet {p : X × Bool | h p.1 ≠ p.2})
    (hsep : PointwiseSeparable fun (h : H) ↦ zeroOneLoss (h : X → Bool))
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] {m : ℕ} [NeZero m] {δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real {S | IsRepresentative
      (fun (h : H) ↦ zeroOneLoss (h : X → Bool)) D S
      ((28 + 72 * √(vcDim H)) / √m + √(log (2 / δ) / (2 * m)))} := by
  set F : H → X × Bool → ℝ := fun h ↦ zeroOneLoss (h : X → Bool) with hFdef
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hF : ∀ h, Measurable (F h) := fun h ↦ measurable_const.indicator (hmeas h h.2)
  have hFb : ∀ h z, F h z ∈ Set.Icc 0 1 := fun h z ↦
    ⟨Set.indicator_apply_nonneg fun _ ↦ zero_le_one,
      Set.indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ zero_le_one⟩
  have hFn : ∀ h, Measurable fun z ↦ -F h z := fun h ↦ (hF h).neg
  have hFnb : ∀ h z, -F h z ∈ Set.Icc (-1) 0 := fun h z ↦ by
    have := hFb h z
    rw [Set.mem_Icc] at this ⊢
    constructor <;> linarith [this.1, this.2]
  set B := (14 + 36 * √(vcDim H : ℝ)) / √m
  have hP1 : populationRademacher D F m ≤ B := by
    have := populationRademacher_le hH D hm 1 (Or.inl rfl)
    simpa only [one_mul] using this
  have hP2 : populationRademacher D (fun h z ↦ -F h z) m ≤ B := by
    have := populationRademacher_le hH D hm (-1) (Or.inr rfl)
    simpa only [neg_one_mul] using this
  have hE1 := integral_supOneSidedGap_le_two_mul_populationRademacher D hF hFb hsep
    (Nat.pos_of_ne_zero (NeZero.ne m))
  have hE2 := integral_supOneSidedGap_le_two_mul_populationRademacher D hFn hFnb
    (pointwiseSeparable_neg hsep) (Nat.pos_of_ne_zero (NeZero.ne m))
  have hmeas1 := measurable_supOneSidedGap_of_pointwiseSeparable D hF hFb hsep (n := m)
  have hmeas2 : Measurable fun S : Fin m → X × Bool ↦
      ⨆ h, ((m : ℝ)⁻¹ * ∑ k, F h (S k) - ∫ z, F h z ∂D) := by
    have := measurable_supOneSidedGap_of_pointwiseSeparable D hFn hFnb
      (pointwiseSeparable_neg hsep) (n := m)
    have heq : (fun S : Fin m → X × Bool ↦
        ⨆ h, ((m : ℝ)⁻¹ * ∑ k, F h (S k) - ∫ z, F h z ∂D)) =
        supOneSidedGap D (fun h z ↦ -F h z) := funext fun S ↦ (supOneSidedGap_neg D F S).symm
    rw [heq]
    exact this
  have hmain := supOneSidedGap_two_sided_highProb D one_pos hF hFb
    (Nat.pos_of_ne_zero (NeZero.ne m)) hmeas1 hmeas2 hδ
  refine hmain.trans (measureReal_mono (fun S hS ↦ ?_) (measure_ne_top _ _))
  obtain ⟨h1, h2⟩ := hS
  have hI2 : ∫ S', (⨆ h, ((m : ℝ)⁻¹ * ∑ k, F h (S' k) - ∫ z, F h z ∂D))
      ∂(Measure.pi fun _ : Fin m ↦ D) =
      ∫ S', supOneSidedGap D (fun h z ↦ -F h z) S' ∂(Measure.pi fun _ : Fin m ↦ D) := by
    congr 1
    funext S'
    exact (supOneSidedGap_neg D F S').symm
  -- Bounds on the risks and the empirical risks.
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hI : ∀ h, 0 ≤ ∫ z, F h z ∂D ∧ ∫ z, F h z ∂D ≤ 1 := fun h ↦
    ⟨integral_nonneg fun z ↦ (hFb h z).1, by
      calc ∫ z, F h z ∂D ≤ ∫ _z, (1 : ℝ) ∂D :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun z ↦ (hFb h z).1)
              (integrable_const 1) (Filter.Eventually.of_forall fun z ↦ (hFb h z).2)
        _ = 1 := by simp⟩
  have hS : ∀ h, 0 ≤ (m : ℝ)⁻¹ * ∑ k, F h (S k) ∧ (m : ℝ)⁻¹ * ∑ k, F h (S k) ≤ 1 := fun h ↦
    ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ (hFb h (S k)).1), by
      rw [inv_mul_le_iff₀ hmR, mul_one]
      calc ∑ k, F h (S k) ≤ ∑ _k : Fin m, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ (hFb h (S k)).2
        _ = m := by simp⟩
  have hbdd1 : BddAbove (Set.range fun h ↦ (∫ z, F h z ∂D) - (m : ℝ)⁻¹ * ∑ k, F h (S k)) :=
    ⟨1, by rintro _ ⟨h, rfl⟩; linarith [hI h, hS h]⟩
  have hbdd2 : BddAbove (Set.range fun h ↦ (m : ℝ)⁻¹ * ∑ k, F h (S k) - ∫ z, F h z ∂D) :=
    ⟨1, by rintro _ ⟨h, rfl⟩; linarith [hI h, hS h]⟩
  intro h
  refine ⟨integrable_of_abs_le (hF h) (B := 1) fun z ↦ ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith [(hFb h z).1, (hFb h z).2]
  have hg1 := le_ciSup hbdd1 h
  have hg2 := le_ciSup hbdd2 h
  have e1 : supOneSidedGap D F S =
      ⨆ h, (∫ z, F h z ∂D) - (m : ℝ)⁻¹ * ∑ k, F h (S k) := rfl
  rw [← e1] at hg1
  rw [hI2] at h2
  rw [one_mul] at h1 h2
  have hB2 : (28 + 72 * √(vcDim H : ℝ)) / √m = 2 * B := by simp only [B]; ring
  simp only [empiricalRisk, risk, one_div, hB2]
  rw [abs_le]
  constructor <;> linarith

/-- **Measurability of the representative samples: for a class $\mathcal H$ of binary
classifiers with measurable misclassification sets and pointwise separable 0-1 losses, a
probability law $D$, $m \ge 1$ and $\varepsilon \in \mathbb{R}$, the set of samples of size $m$
that are $\varepsilon$-representative for the 0-1 loss is measurable.**

Source: derived here. -/
theorem measurableSet_isRepresentative_zeroOneLoss {H : ConceptClass X Bool}
    (hmeas : ∀ h ∈ H, MeasurableSet {p : X × Bool | h p.1 ≠ p.2})
    (hsep : PointwiseSeparable fun (h : H) ↦ zeroOneLoss (h : X → Bool))
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] (m : ℕ) [NeZero m] (ε : ℝ) :
    MeasurableSet {S : Fin m → X × Bool |
      IsRepresentative (fun (h : H) ↦ zeroOneLoss (h : X → Bool)) D S ε} := by
  set F : H → X × Bool → ℝ := fun h ↦ zeroOneLoss (h : X → Bool) with hFdef
  have hF : ∀ h, Measurable (F h) := fun h ↦ measurable_const.indicator (hmeas h h.2)
  have hFb : ∀ h z, F h z ∈ Set.Icc 0 1 := fun h z ↦
    ⟨Set.indicator_apply_nonneg fun _ ↦ zero_le_one,
      Set.indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ zero_le_one⟩
  rcases isEmpty_or_nonempty H with hH0 | hH0
  · have : {S : Fin m → X × Bool | IsRepresentative F D S ε} = Set.univ :=
      Set.eq_univ_of_forall fun S h ↦ (IsEmpty.false h).elim
    rw [this]
    exact MeasurableSet.univ
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hI : ∀ h, 0 ≤ ∫ z, F h z ∂D ∧ ∫ z, F h z ∂D ≤ 1 := fun h ↦
    ⟨integral_nonneg fun z ↦ (hFb h z).1, by
      calc ∫ z, F h z ∂D ≤ ∫ _z, (1 : ℝ) ∂D :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun z ↦ (hFb h z).1)
              (integrable_const 1) (Filter.Eventually.of_forall fun z ↦ (hFb h z).2)
        _ = 1 := by simp⟩
  have hS : ∀ (S : Fin m → X × Bool) h, 0 ≤ (m : ℝ)⁻¹ * ∑ k, F h (S k) ∧
      (m : ℝ)⁻¹ * ∑ k, F h (S k) ≤ 1 := fun S h ↦
    ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ (hFb h (S k)).1), by
      rw [inv_mul_le_iff₀ hmR, mul_one]
      calc ∑ k, F h (S k) ≤ ∑ _k : Fin m, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ (hFb h (S k)).2
        _ = m := by simp⟩
  have hset : {S : Fin m → X × Bool | IsRepresentative F D S ε} =
      {S | supOneSidedGap D F S ≤ ε} ∩ {S | supOneSidedGap D (fun h z ↦ -F h z) S ≤ ε} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, supOneSidedGap_neg]
    unfold supOneSidedGap
    rw [ciSup_le_iff ⟨1, by rintro _ ⟨h, rfl⟩; linarith [hI h, hS S h]⟩,
      ciSup_le_iff ⟨1, by rintro _ ⟨h, rfl⟩; linarith [hI h, hS S h]⟩]
    constructor
    · intro hrep
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      · have := (hrep h).2
        simp only [empiricalRisk, risk, one_div, abs_le] at this
        linarith [this.1, this.2]
    · rintro ⟨h1, h2⟩ h
      refine ⟨integrable_of_abs_le (hF h) (B := 1) fun z ↦ ?_, ?_⟩
      · rw [abs_le]
        constructor <;> linarith [(hFb h z).1, (hFb h z).2]
      · simp only [empiricalRisk, risk, one_div, abs_le]
        constructor <;> linarith [h1 h, h2 h]
  have hFnb : ∀ h z, -F h z ∈ Set.Icc (-1) 0 := fun h z ↦ by
    have := hFb h z
    rw [Set.mem_Icc] at this ⊢
    constructor <;> linarith [this.1, this.2]
  rw [hset]
  exact (measurableSet_le (measurable_supOneSidedGap_of_pointwiseSeparable D hF hFb hsep)
    measurable_const).inter (measurableSet_le (measurable_supOneSidedGap_of_pointwiseSeparable D
      (fun h ↦ (hF h).neg) hFnb (pointwiseSeparable_neg hsep)) measurable_const)

-- The deviation bound is at most `ε` from the sample size `⌈50000 (d + log (2 / δ)) / ε²⌉` on.
private theorem deviation_le (d : ℕ) {ε δ : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hm : ⌈50000 * (d + log (2 / δ)) / ε ^ 2⌉₊ ≤ m) :
    (28 + 72 * √(d : ℝ)) / √m + √(log (2 / δ) / (2 * m)) ≤ ε := by
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  set ℓ := log (2 / δ) with hℓ
  have hl2 : (0.69 : ℝ) < ℓ := by
    have : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by
      rw [le_div_iff₀ hδ0]; linarith)
    linarith [Real.log_two_gt_d9]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hmm : 50000 * (d + ℓ) ≤ ε ^ 2 * m := by
    have h := (Nat.le_ceil (50000 * (d + ℓ) / ε ^ 2)).trans (Nat.cast_le.2 hm)
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  set s := √(m : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hmR
  have hss : s ^ 2 = m := Real.sq_sqrt hmR.le
  have hsd : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hd0
  have hsd0 : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  -- The first term.
  have h1 : (28 + 72 * √(d : ℝ)) / s ≤ ε / 2 := by
    rw [div_le_iff₀ hs0]
    have hsq : (28 + 72 * √(d : ℝ)) ^ 2 ≤ (ε / 2 * s) ^ 2 := by
      have : 2 * √(d : ℝ) ≤ 1 + d := by nlinarith [sq_nonneg (√(d : ℝ) - 1)]
      nlinarith
    nlinarith [sq_nonneg (28 + 72 * √(d : ℝ) - ε / 2 * s), sq_nonneg (28 + 72 * √(d : ℝ) +
      ε / 2 * s), mul_pos hε0 hs0]
  -- The second term.
  have h2 : √(ℓ / (2 * m)) ≤ ε / 2 := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Classes of finite VC dimension have uniform convergence: let $\mathcal H$ be a class of
binary classifiers on $X$ of finite VC dimension $d$ with measurable misclassification sets and
pointwise separable 0-1 losses. Then $\mathcal H$ has the uniform convergence property for the
0-1 loss with sample size
$m^{UC}(\varepsilon, \delta) \le \lceil 50000\,(d + \log(2/\delta))/\varepsilon^2 \rceil$ for all
$\varepsilon, \delta \in (0, 1)$, including $d = 0$.** For every
probability law, every sample size above this threshold gives an $\varepsilon$-representative
sample with probability at least $1 - \delta$, and the set of such samples is measurable.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
theorem isUniformConvergenceBound_of_hasFiniteVCDim {H : ConceptClass X Bool}
    (hH : HasFiniteVCDim H) (hmeas : ∀ h ∈ H, MeasurableSet {p : X × Bool | h p.1 ≠ p.2})
    (hsep : PointwiseSeparable fun (h : H) ↦ zeroOneLoss (h : X → Bool)) :
    IsUniformConvergenceBound (fun (h : H) ↦ zeroOneLoss (h : X → Bool))
      (fun ε δ ↦ ⌈50000 * (vcDim H + log (2 / δ)) / ε ^ 2⌉₊) := by
  intro ε δ hε hδ D _ m _ hm
  refine ⟨measurableSet_isRepresentative_zeroOneLoss hmeas hsep D m ε, ?_⟩
  have hdev := deviation_le (vcDim H) hε hδ (Nat.one_le_iff_ne_zero.2 (NeZero.ne m)) hm
  refine (measureReal_isRepresentative_zeroOneLoss_ge hH hmeas hsep D
    ⟨hδ.1, hδ.2.le⟩).trans (measureReal_mono (fun S hS h ↦ ?_) (measure_ne_top _ _))
  exact ⟨(hS h).1, (hS h).2.trans hdev⟩

/-- **Agnostic sample complexity of a class of finite VC dimension: let $\mathcal H$ be a class of
binary classifiers on $X$ of finite VC dimension $d$ with measurable misclassification sets and
pointwise separable 0-1 losses. Then for $\varepsilon, \delta \in (0, 1)$ the sample complexity of
PAC learning $\mathcal H$ over all laws on $X \times \{0, 1\}$ is at most
$\max(1, \lceil 200000\,(d + \log(2/\delta))/\varepsilon^2 \rceil)$.** Empirical risk minimization
achieves it.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
theorem sampleComplexity_le_of_hasFiniteVCDim {H : ConceptClass X Bool}
    (hH : HasFiniteVCDim H) (hmeas : ∀ h ∈ H, MeasurableSet {p : X × Bool | h p.1 ≠ p.2})
    (hsep : PointwiseSeparable fun (h : H) ↦ zeroOneLoss (h : X → Bool))
    (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor H ε δ Set.univ ≤
      max 1 ⌈200000 * (vcDim H + log (2 / (δ : ℝ))) / (ε : ℝ) ^ 2⌉₊ := by
  have h := sampleComplexity_le_max_one_of_isUniformConvergenceBound H ε δ _
    (isUniformConvergenceBound_of_hasFiniteVCDim hH hmeas hsep)
  refine h.trans (le_of_eq ?_)
  congr 2
  have hε : (ε : ℝ) ≠ 0 := by exact_mod_cast ε.2.1.ne'
  field_simp
  ring

end Cslib.MachineLearning.PACLearning
