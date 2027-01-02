/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.Growth
public import CSLibExt.MachineLearning.PACLearning.RiskBridge
public import CSLibExt.MachineLearning.PACLearning.SampleEpsilonNet
public import MathlibExt.Probability.UniformLawsSeparable
public import Mathlib.Probability.Moments.Variance

/-!
# Consistent hypotheses of a VC class on a sample: the ε-net bound

Let $\mathcal H$ be a class of binary classifiers on a measurable space $X$ of finite VC dimension
$d$, with measurable misclassification sets and pointwise separable 0-1 losses, let $D$ be a
probability law on $X \times \{0, 1\}$, and let $S$ be a sample of $m$ independent draws from
$D$. Write $L_D(h)$ for the probability of the error region $\{(x, y) \mid h(x) \ne y\}$.

For $\varepsilon > 0$ with $\varepsilon m \ge 8$, the outer probability that some
$h \in \mathcal H$ makes no error on $S$ and has $L_D(h) \ge \varepsilon$ is at most
$2 \sum_{j \le d} \binom{2m}{j} 2^{-\varepsilon m/2}$ (`measure_exists_consistent_le`): outside
this event the sample is an $\varepsilon$-net for the error regions of $\mathcal H$.

The proof doubles the sample. If a heavy error region misses $S$, then with probability at least
$1/2$ it contains at least $\varepsilon m/2$ points of an independent ghost sample $S'$
(Chebyshev's inequality for the number of hits). Swapping the two samples coordinatewise by random
signs preserves their joint law; for a fixed pattern on the $2m$ points, at most a fraction
$2^{-\varepsilon m/2}$ of the swaps put every hit in $S'$, and Sauer–Shelah bounds the number of
patterns by $\sum_{j \le d} \binom{2m}{j}$.

## References

* A. Blumer, A. Ehrenfeucht, D. Haussler and M. K. Warmuth, Learnability and the
  Vapnik-Chervonenkis dimension, *Journal of the ACM* 36 (1989).
* D. Haussler and E. Welzl, Epsilon-nets and simplex range queries, *Discrete & Computational
  Geometry* 2 (1987).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability.UniformLawsWanted (PointwiseSeparable)
open scoped ENNReal

namespace Cslib.MachineLearning.PACLearning

/-! ### Chebyshev's inequality for the number of hits -/

-- A set of probability at least `ε` receives fewer than `εm/2` of `m` independent draws with
-- probability at most `1/2`, when `εm ≥ 8`.
private theorem measure_count_lt_le {Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    [IsProbabilityMeasure D] {E : Set Z} (hE : MeasurableSet E) {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hpε : ε ≤ D.real E) (hmε : 8 ≤ ε * m) :
    (Measure.pi fun _ : Fin m ↦ D) {S | ∑ k, E.indicator (1 : Z → ℝ) (S k) < ε * m / 2} ≤
      1 / 2 := by
  set μ := Measure.pi fun _ : Fin m ↦ D
  set p := D.real E with hp
  set Y : Fin m → (Fin m → Z) → ℝ := fun k S ↦ E.indicator (1 : Z → ℝ) (S k) with hY
  have hYm : ∀ k, Measurable (Y k) := fun k ↦
    (measurable_const.indicator hE).comp (measurable_pi_apply k)
  have hYb : ∀ k S, Y k S ∈ Set.Icc (0 : ℝ) 1 := fun k S ↦ by
    by_cases h : S k ∈ E <;> simp [Y, h]
  have hYL : ∀ k, MemLp (Y k) 2 μ := fun k ↦
    memLp_of_bounded (a := 0) (b := 1) (Filter.Eventually.of_forall (hYb k))
      (hYm k).aestronglyMeasurable 2
  -- The mean of each indicator is `p`.
  have hEY : ∀ k, ∫ S, Y k S ∂μ = p := fun k ↦ by
    rw [hp, ← integral_indicator_one hE]
    exact integral_comp_eval (μ := fun _ : Fin m ↦ D)
      (measurable_const.indicator hE).aestronglyMeasurable
  -- The variance of each indicator is at most `p`.
  have hVY : ∀ k, variance (Y k) μ ≤ p := fun k ↦ by
    refine (variance_le_expectation_sq (hYm k).aestronglyMeasurable).trans (le_of_eq ?_)
    have hsq : (Y k) ^ 2 = Y k := funext fun S ↦ by
      by_cases h : S k ∈ E <;> simp [Y, h]
    rw [hsq]
    exact hEY k
  -- The number of hits: mean `mp`, variance at most `mp`.
  set X := ∑ k, Y k with hX
  have hXS : ∀ S, X S = ∑ k, E.indicator (1 : Z → ℝ) (S k) := fun S ↦ by
    simp [hX, Y, Finset.sum_apply]
  have hXL : MemLp X 2 μ := memLp_finsetSum' _ fun k _ ↦ hYL k
  have hEX : ∫ S, X S ∂μ = m * p := by
    simp only [hX, Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ ↦ (hYL k).integrable one_le_two]
    simp [hEY]
  have hind : iIndepFun Y μ :=
    iIndepFun_pi (X := fun _ : Fin m ↦ E.indicator (1 : Z → ℝ))
      fun _ ↦ (measurable_const.indicator hE).aemeasurable
  have hVX : variance X μ ≤ m * p := by
    rw [hX, IndepFun.variance_sum (fun k _ ↦ hYL k)
      (fun k _ l _ hkl ↦ hind.indepFun hkl)]
    calc ∑ k, variance (Y k) μ ≤ ∑ _k : Fin m, p := Finset.sum_le_sum fun k _ ↦ hVY k
      _ = m * p := by simp
  have hm0 : (0 : ℝ) < m := by
    have : (0 : ℝ) < ε * m := by linarith
    exact (pos_of_mul_pos_right this hε.le)
  have hp0 : 0 < p := lt_of_lt_of_le hε hpε
  have hc : 0 < m * p / 2 := by positivity
  -- Chebyshev's inequality.
  have hcheb := meas_ge_le_variance_div_sq hXL hc
  have hsub : {S | ∑ k, E.indicator (1 : Z → ℝ) (S k) < ε * m / 2} ⊆
      {S | m * p / 2 ≤ |X S - μ[X]|} := by
    intro S hS
    simp only [Set.mem_ofPred_eq] at hS ⊢
    rw [hEX, hXS, abs_sub_comm, abs_of_pos (by nlinarith)]
    nlinarith
  refine (measure_mono hsub).trans (hcheb.trans ?_)
  have hval : variance X μ / (m * p / 2) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 8 ≤ m * p := by nlinarith
    nlinarith
  calc ENNReal.ofReal (variance X μ / (m * p / 2) ^ 2) ≤ ENNReal.ofReal (1 / 2) :=
        ENNReal.ofReal_le_ofReal hval
    _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

/-! ### The double sample -/

variable {X : Type*}

-- The double samples where the hypothesis `c` makes no error on the first sample and at least
-- `εm/2` errors on the second.
private abbrev badPair (c : X → Bool) (ε : ℝ) {m : ℕ}
    (p : (Fin m → X × Bool) × (Fin m → X × Bool)) : Prop :=
  ∑ k, zeroOneLoss c (p.1 k) = 0 ∧ ε * m / 2 ≤ ∑ k, zeroOneLoss c (p.2 k)

-- Two hypotheses that agree on the points of a double sample are bad on it together.
private theorem badPair_congr {c c' : X → Bool} {ε : ℝ} {m : ℕ}
    {p : (Fin m → X × Bool) × (Fin m → X × Bool)}
    (h1 : ∀ k, c (p.1 k).1 = c' (p.1 k).1) (h2 : ∀ k, c (p.2 k).1 = c' (p.2 k).1) :
    badPair c ε p ↔ badPair c' ε p := by
  have e1 : ∀ k, zeroOneLoss c (p.1 k) = zeroOneLoss c' (p.1 k) := fun k ↦ by
    simp [zeroOneLoss, Set.indicator_apply, h1 k]
  have e2 : ∀ k, zeroOneLoss c (p.2 k) = zeroOneLoss c' (p.2 k) := fun k ↦ by
    simp [zeroOneLoss, Set.indicator_apply, h2 k]
  simp only [badPair, e1, e2]

-- The set of bad double samples is measurable for a pointwise separable class.
private theorem measurableSet_badPairs [MeasurableSpace X] {H : ConceptClass X Bool}
    (hmeas : ∀ h ∈ H, MeasurableSet {p : X × Bool | h p.1 ≠ p.2})
    (hsep : PointwiseSeparable fun (h : H) ↦ zeroOneLoss (h : X → Bool)) (ε : ℝ) (m : ℕ) :
    MeasurableSet {p : (Fin m → X × Bool) × (Fin m → X × Bool) |
      ∃ h ∈ H, badPair h ε p} := by
  obtain ⟨s, hs, hdense⟩ := hsep
  have heq : {p : (Fin m → X × Bool) × (Fin m → X × Bool) | ∃ h ∈ H, badPair h ε p} =
      ⋃ j ∈ s, {p | badPair (j : X → Bool) ε p} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨h, hh, hbad⟩
      obtain ⟨seq, hmem, hconv⟩ := hdense ⟨h, hh⟩
      -- The losses along the sequence are eventually those of `h` at every sample point.
      have hev : ∀ z : X × Bool, ∀ᶠ n in Filter.atTop,
          zeroOneLoss ((seq n : H) : X → Bool) z = zeroOneLoss h z := fun z ↦ by
        filter_upwards [(hconv z).eventually (Metric.ball_mem_nhds _ one_half_pos)] with n hn
        rw [Real.dist_eq] at hn
        rcases Set.indicator_eq_zero_or_self {p : X × Bool | ((seq n : H) : X → Bool) p.1 ≠ p.2}
            (fun _ ↦ (1 : ℝ)) z with h1 | h1 <;>
          rcases Set.indicator_eq_zero_or_self {p : X × Bool | (h : X → Bool) p.1 ≠ p.2}
            (fun _ ↦ (1 : ℝ)) z with h2 | h2 <;>
          rw [zeroOneLoss, zeroOneLoss, h1, h2] at hn ⊢ <;> norm_num at hn
      have hall : ∀ᶠ n in Filter.atTop, (∀ k, zeroOneLoss ((seq n : H) : X → Bool) (p.1 k) =
          zeroOneLoss h (p.1 k)) ∧ ∀ k, zeroOneLoss ((seq n : H) : X → Bool) (p.2 k) =
          zeroOneLoss h (p.2 k) :=
        (Filter.eventually_all.2 fun k ↦ hev (p.1 k)).and
          (Filter.eventually_all.2 fun k ↦ hev (p.2 k))
      obtain ⟨n, hn1, hn2⟩ := hall.exists
      refine ⟨seq n, hmem n, ?_⟩
      simp only [badPair, hn1, hn2]
      exact hbad
    · rintro ⟨j, -, hj⟩
      exact ⟨j, j.2, hj⟩
  rw [heq]
  refine MeasurableSet.biUnion hs fun j _ ↦ ?_
  have hjm : Measurable (zeroOneLoss (j : X → Bool)) := measurable_const.indicator (hmeas j j.2)
  change MeasurableSet ({p : (Fin m → X × Bool) × (Fin m → X × Bool) |
    ∑ k, zeroOneLoss (j : X → Bool) (p.1 k) = 0} ∩
    {p | ε * m / 2 ≤ ∑ k, zeroOneLoss (j : X → Bool) (p.2 k)})
  refine (measurableSet_eq_fun ?_ measurable_const).inter (measurableSet_le measurable_const ?_)
  · exact Finset.measurable_sum _ fun k _ ↦ hjm.comp ((measurable_pi_apply k).comp measurable_fst)
  · exact Finset.measurable_sum _ fun k _ ↦ hjm.comp ((measurable_pi_apply k).comp measurable_snd)

/-! ### Swapping the two samples -/

-- Exchange the coordinates of the two samples where the sign is `false`.
private def swap {Z : Type*} {m : ℕ} (s : Fin m → Bool) (p : (Fin m → Z) × (Fin m → Z)) :
    (Fin m → Z) × (Fin m → Z) :=
  ((fun k ↦ if s k then p.1 k else p.2 k), fun k ↦ if s k then p.2 k else p.1 k)

-- For one hypothesis, at most a fraction `2 ^ (-εm/2)` of the swaps make a double sample bad.
private theorem card_swaps_badPair_le (c : X → Bool) (ε : ℝ) {m : ℕ}
    (p : (Fin m → X × Bool) × (Fin m → X × Bool)) :
    ((Finset.univ.filter fun s : Fin m → Bool ↦ badPair c ε (swap s p)).card : ℝ) ≤
      2 ^ m * (2 : ℝ) ^ (-(ε * m / 2)) := by
  set a : Fin m → Bool := fun k ↦ decide (c (p.1 k).1 ≠ (p.1 k).2) with ha
  set b : Fin m → Bool := fun k ↦ decide (c (p.2 k).1 ≠ (p.2 k).2) with hb
  set R := Finset.univ.filter fun k ↦ a k = true ∨ b k = true with hR
  have hloss : ∀ z : X × Bool, zeroOneLoss c z = if c z.1 ≠ z.2 then 1 else 0 := fun z ↦ by
    simp [zeroOneLoss, Set.indicator_apply]
  -- A bad swap is determined on `R`.
  have key1 : ∀ s, badPair c ε (swap s p) → ∀ k ∈ R, s k = b k := by
    intro s hs k hk
    have hnn : ∀ z, 0 ≤ zeroOneLoss c z := fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn _).1 hs.1 k (Finset.mem_univ k)
    simp only [swap, hloss] at h0
    simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and, ha, hb,
      decide_eq_true_eq] at hk
    by_cases hsk : s k <;>
      by_cases h1 : c (p.1 k).1 ≠ (p.1 k).2 <;> by_cases h2 : c (p.2 k).1 ≠ (p.2 k).2 <;>
      simp_all
  -- A bad swap has at least `εm/2` points in `R`.
  have key2 : ∀ s, badPair c ε (swap s p) → ε * m / 2 ≤ R.card := by
    intro s hs
    refine hs.2.trans ?_
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [swap, hloss, ha, hb, decide_eq_true_eq]
    by_cases hsk : s k <;> by_cases h1 : c (p.1 k).1 ≠ (p.1 k).2 <;>
      by_cases h2 : c (p.2 k).1 ≠ (p.2 k).2 <;> simp_all
  rcases (Finset.univ.filter fun s : Fin m → Bool ↦ badPair c ε (swap s p)).eq_empty_or_nonempty
    with h0 | ⟨s₀, hs₀⟩
  · rw [h0, Finset.card_empty, Nat.cast_zero]
    positivity
  have hRc := key2 s₀ (Finset.mem_filter.1 hs₀).2
  -- The bad swaps lie in a box with `2 ^ (m - |R|)` points.
  have hsub : (Finset.univ.filter fun s : Fin m → Bool ↦ badPair c ε (swap s p)) ⊆
      Fintype.piFinset fun k ↦ if k ∈ R then {b k} else Finset.univ := by
    intro s hs
    rw [Fintype.mem_piFinset]
    intro k
    by_cases hk : k ∈ R
    · simp only [hk, ↓reduceIte, Finset.mem_singleton]
      exact key1 s (Finset.mem_filter.1 hs).2 k hk
    · simp only [hk, ↓reduceIte, Finset.mem_univ]
  have hbox : (Fintype.piFinset fun k ↦ if k ∈ R then {b k} else Finset.univ).card =
      2 ^ (m - R.card) := by
    rw [Fintype.card_piFinset]
    have : ∀ k, (if k ∈ R then ({b k} : Finset Bool) else Finset.univ).card =
        if k ∈ R then 1 else 2 := fun k ↦ by split_ifs <;> simp
    rw [Finset.prod_congr rfl fun k _ ↦ this k, Finset.prod_ite, Finset.prod_const_one, one_mul,
      Finset.prod_const]
    congr 1
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
  have hRm : R.card ≤ m := (Finset.card_filter_le _ _).trans (by simp)
  calc ((Finset.univ.filter fun s : Fin m → Bool ↦ badPair c ε (swap s p)).card : ℝ)
      ≤ (2 : ℝ) ^ (m - R.card) := by
        have := Finset.card_le_card hsub
        rw [hbox] at this
        exact_mod_cast this
    _ = 2 ^ m * (2 : ℝ) ^ (-(R.card : ℝ)) := by
        rw [pow_sub₀ _ (by norm_num) hRm, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    _ ≤ 2 ^ m * (2 : ℝ) ^ (-(ε * m / 2)) := by
        gcongr
        norm_num

-- For a class of VC dimension `d`, at most a fraction `∑_{j ≤ d} C(2m, j) 2 ^ (-εm/2)` of the
-- swaps make a double sample bad.
private theorem card_swaps_le {H : ConceptClass X Bool} (hH : HasFiniteVCDim H) (ε : ℝ) {m : ℕ}
    (p : (Fin m → X × Bool) × (Fin m → X × Bool)) :
    (({s : Fin m → Bool | ∃ h ∈ H, badPair h ε (swap s p)}.ncard : ℕ) : ℝ) ≤
      (∑ j ∈ Finset.range (vcDim H + 1), ((2 * m).choose j : ℝ)) *
        (2 ^ m * (2 : ℝ) ^ (-(ε * m / 2))) := by
  have : DecidableEq X := Classical.decEq X
  set t := (Finset.univ.image fun k ↦ (p.1 k).1) ∪ (Finset.univ.image fun k ↦ (p.2 k).1) with ht
  have htc : t.card ≤ 2 * m := (Finset.card_union_le _ _).trans (by
    have h1 := Finset.card_image_le (s := Finset.univ) (f := fun k ↦ (p.1 k).1)
    have h2 := Finset.card_image_le (s := Finset.univ) (f := fun k ↦ (p.2 k).1)
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    omega)
  have h1t : ∀ k, (p.1 k).1 ∈ t := fun k ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have h2t : ∀ k, (p.2 k).1 ∈ t := fun k ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  -- The hypothesis given by a trace on `t`.
  set c : Finset t → X → Bool := fun τ z ↦ if hz : z ∈ t then decide (⟨z, hz⟩ ∈ τ) else false
    with hc
  have hsub : {s : Fin m → Bool | ∃ h ∈ H, badPair h ε (swap s p)} ⊆
      ↑((traceFamily H t).biUnion fun τ ↦
        Finset.univ.filter fun s : Fin m → Bool ↦ badPair (c τ) ε (swap s p)) := by
    intro s hs
    obtain ⟨h, hh, hbad⟩ := hs
    set τ := Finset.univ.filter fun z : t ↦ h z = true
    have hτ : τ ∈ traceFamily H t := mem_traceFamily.2 ⟨h, hh, fun z ↦ by simp [τ]⟩
    have hagree : ∀ z ∈ t, h z = c τ z := fun z hz ↦ by simp [hc, hz, τ]
    refine Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    refine (badPair_congr (fun k ↦ ?_) (fun k ↦ ?_)).1 hbad <;>
      simp only [swap] <;> split_ifs <;> exact hagree _ (by first | exact h1t k | exact h2t k)
  have hcard : ((traceFamily H t).card : ℝ) ≤
      ∑ j ∈ Finset.range (vcDim H + 1), ((2 * m).choose j : ℝ) := by
    have h := card_traceFamily_le_sum_vcDim hH t
    rw [← Nat.range_succ_eq_Iic] at h
    calc ((traceFamily H t).card : ℝ) ≤
          ∑ j ∈ Finset.range (vcDim H + 1), (t.card.choose j : ℝ) := by exact_mod_cast h
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by exact_mod_cast Nat.choose_le_choose j htc
  calc (({s : Fin m → Bool | ∃ h ∈ H, badPair h ε (swap s p)}.ncard : ℕ) : ℝ)
      ≤ ∑ τ ∈ traceFamily H t,
          ((Finset.univ.filter fun s : Fin m → Bool ↦ badPair (c τ) ε (swap s p)).card : ℝ) := by
        have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        rw [Set.ncard_coe_finset] at h1
        exact_mod_cast h1.trans Finset.card_biUnion_le
    _ ≤ ∑ _τ ∈ traceFamily H t, 2 ^ m * (2 : ℝ) ^ (-(ε * m / 2)) :=
        Finset.sum_le_sum fun τ _ ↦ card_swaps_badPair_le (c τ) ε p
    _ = (traceFamily H t).card * (2 ^ m * (2 : ℝ) ^ (-(ε * m / 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

-- The bad double samples have probability at most `∑_{j ≤ d} C(2m, j) 2 ^ (-εm/2)`.
private theorem measure_badPairs_le [MeasurableSpace X] {H : ConceptClass X Bool}
    (hH : HasFiniteVCDim H) (hmeas : ∀ h ∈ H, MeasurableSet {p : X × Bool | h p.1 ≠ p.2})
    (hsep : PointwiseSeparable fun (h : H) ↦ zeroOneLoss (h : X → Bool))
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] (ε : ℝ) (m : ℕ) :
    ((Measure.pi fun _ : Fin m ↦ D).prod (Measure.pi fun _ : Fin m ↦ D))
        {p | ∃ h ∈ H, badPair h ε p} ≤
      ENNReal.ofReal ((∑ j ∈ Finset.range (vcDim H + 1), ((2 * m).choose j : ℝ)) *
        (2 : ℝ) ^ (-(ε * m / 2))) := by
  set μ := Measure.pi fun _ : Fin m ↦ D
  set ν := μ.prod μ
  set B := {p : (Fin m → X × Bool) × (Fin m → X × Bool) | ∃ h ∈ H, badPair h ε p} with hBdef
  set K := (∑ j ∈ Finset.range (vcDim H + 1), ((2 * m).choose j : ℝ)) *
    (2 : ℝ) ^ (-(ε * m / 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hB : MeasurableSet B := measurableSet_badPairs hmeas hsep ε m
  have hT : ∀ s : Fin m → Bool, MeasurePreserving (swap s) ν ν := fun s ↦
    MathlibExt.Probability.UniformLawsWanted.measurePreserving_signSwap D s
  -- Average over the swaps.
  have hsum : (2 : ℝ≥0∞) ^ m * ν B = ∑ s : Fin m → Bool, ν (swap s ⁻¹' B) := by
    rw [Finset.sum_congr rfl fun s _ ↦ (hT s).measure_preimage hB.nullMeasurableSet,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rfl
  have hint : ∑ s : Fin m → Bool, ν (swap s ⁻¹' B) =
      ∫⁻ p, ∑ s : Fin m → Bool, (swap s ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂ν := by
    rw [lintegral_finsetSum _ fun s _ ↦ (measurable_const.indicator
      (hB.preimage (hT s).measurable))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [lintegral_indicator_const (hB.preimage (hT s).measurable), one_mul]
  have hpt : ∀ p, ∑ s : Fin m → Bool, (swap s ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ≤
      ENNReal.ofReal (2 ^ m * K) := fun p ↦ by
    have : DecidablePred fun s : Fin m → Bool ↦ swap s p ∈ B := Classical.decPred _
    have hcount : ∑ s : Fin m → Bool, (swap s ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) p =
        ((Finset.univ.filter fun s : Fin m → Bool ↦ swap s p ∈ B).card : ℝ≥0∞) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases h : swap s p ∈ B
      · rw [Set.indicator_of_mem (Set.mem_preimage.2 h)]
        simp [h]
      · rw [Set.indicator_of_notMem (fun h' ↦ h (Set.mem_preimage.1 h'))]
        simp [h]
    rw [hcount, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have hset : ((Finset.univ.filter fun s : Fin m → Bool ↦ swap s p ∈ B).card : ℝ) =
        (({s : Fin m → Bool | ∃ h ∈ H, badPair h ε (swap s p)}.ncard : ℕ) : ℝ) := by
      congr 1
      rw [← Set.ncard_coe_finset]
      congr 1
      ext s
      simp [hBdef]
    rw [hset]
    refine (card_swaps_le hH ε p).trans (le_of_eq ?_)
    rw [hK]
    ring
  have hle : (2 : ℝ≥0∞) ^ m * ν B ≤ (2 : ℝ≥0∞) ^ m * ENNReal.ofReal K := by
    rw [hsum, hint]
    calc ∫⁻ p, ∑ s : Fin m → Bool, (swap s ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂ν
        ≤ ∫⁻ _p, ENNReal.ofReal (2 ^ m * K) ∂ν := lintegral_mono hpt
      _ = ENNReal.ofReal (2 ^ m * K) := by simp
      _ = (2 : ℝ≥0∞) ^ m * ENNReal.ofReal K := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
          norm_num
  exact (ENNReal.mul_le_mul_iff_right (by positivity) (by simp)).1 hle

/-! ### The ε-net bound -/

/-- **Consistent hypotheses of a VC class have small error: let $\mathcal H$ be a class of binary
classifiers on a measurable space $X$ of finite VC dimension $d$, with measurable
misclassification sets and pointwise separable 0-1 losses, let $D$ be a probability law on
$X \times \{0, 1\}$, and let $\varepsilon > 0$ and $m$ with $\varepsilon m \ge 8$. Then the outer
probability, over $m$ independent draws $S$ from $D$, that some $h \in \mathcal H$ makes no error
on $S$ and has error probability $L_D(h) \ge \varepsilon$ is at most
$2 \sum_{j \le d} \binom{2m}{j} 2^{-\varepsilon m/2}$.**

Source: in substance, A. Blumer, A. Ehrenfeucht, D. Haussler and M. K. Warmuth, Learnability and
the Vapnik-Chervonenkis dimension, *Journal of the ACM* 36 (1989). -/
theorem measure_exists_consistent_le [MeasurableSpace X] {H : ConceptClass X Bool}
    (hH : HasFiniteVCDim H) (hmeas : ∀ h ∈ H, MeasurableSet {p : X × Bool | h p.1 ≠ p.2})
    (hsep : PointwiseSeparable fun (h : H) ↦ zeroOneLoss (h : X → Bool))
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hmε : 8 ≤ ε * m) :
    (Measure.pi fun _ : Fin m ↦ D) {S | ∃ h ∈ H, (∀ k, h (S k).1 = (S k).2) ∧
        ε ≤ D.real {z | h z.1 ≠ z.2}} ≤
      ENNReal.ofReal (2 * (∑ j ∈ Finset.range (vcDim H + 1), ((2 * m).choose j : ℝ)) *
        (2 : ℝ) ^ (-(ε * m / 2))) := by
  set μ := Measure.pi fun _ : Fin m ↦ D
  set B := {p : (Fin m → X × Bool) × (Fin m → X × Bool) | ∃ h ∈ H, badPair h ε p} with hBdef
  have hB : MeasurableSet B := measurableSet_badPairs hmeas hsep ε m
  set f : (Fin m → X × Bool) → ℝ≥0∞ := fun S ↦ μ (Prod.mk S ⁻¹' B) with hf
  have hfm : Measurable f := measurable_measure_prodMk_left hB
  -- If a heavy hypothesis is consistent with `S`, half of the ghost samples make `(S, S')` bad.
  have hhalf : {S | ∃ h ∈ H, (∀ k, h (S k).1 = (S k).2) ∧ ε ≤ D.real {z | h z.1 ≠ z.2}} ⊆
      {S | 1 / 2 ≤ f S} := by
    rintro S ⟨h, hh, hcons, hheavy⟩
    set E := {z : X × Bool | h z.1 ≠ z.2}
    set L := {S' : Fin m → X × Bool | ∑ k, E.indicator (1 : X × Bool → ℝ) (S' k) < ε * m / 2}
    have hE : MeasurableSet E := hmeas h hh
    have hzero : ∑ k, zeroOneLoss h (S k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [zeroOneLoss, hcons k]
    have hmS : MeasurableSet L := measurableSet_lt (Finset.measurable_sum _ fun k _ ↦
      (measurable_const.indicator hE).comp (measurable_pi_apply k)) measurable_const
    calc (1 / 2 : ℝ≥0∞) = 1 - 1 / 2 := by rw [one_div, ENNReal.one_sub_inv_two]
      _ ≤ 1 - μ L := tsub_le_tsub_left (measure_count_lt_le D hE hε hheavy hmε) 1
      _ = μ Lᶜ := (prob_compl_eq_one_sub hmS).symm
      _ ≤ f S := measure_mono fun S' hS' ↦ ⟨h, hh, hzero, not_lt.1 hS'⟩
  -- Markov's inequality for the measurable section function.
  calc μ {S | ∃ h ∈ H, (∀ k, h (S k).1 = (S k).2) ∧ ε ≤ D.real {z | h z.1 ≠ z.2}}
      ≤ μ {S | 1 / 2 ≤ f S} := measure_mono hhalf
    _ ≤ (∫⁻ S, f S ∂μ) / (1 / 2) :=
        meas_ge_le_lintegral_div hfm.aemeasurable (by norm_num) (by norm_num)
    _ = 2 * (μ.prod μ) B := by
        rw [Measure.prod_apply hB, ENNReal.div_eq_inv_mul, one_div, inv_inv]
    _ ≤ 2 * ENNReal.ofReal ((∑ j ∈ Finset.range (vcDim H + 1), ((2 * m).choose j : ℝ)) *
          (2 : ℝ) ^ (-(ε * m / 2))) := by
        gcongr
        exact measure_badPairs_le hH hmeas hsep D ε m
    _ = _ := by
        rw [mul_assoc (2 : ℝ), ENNReal.ofReal_mul (p := (2 : ℝ)) (by norm_num),
          ENNReal.ofReal_ofNat]

end Cslib.MachineLearning.PACLearning
