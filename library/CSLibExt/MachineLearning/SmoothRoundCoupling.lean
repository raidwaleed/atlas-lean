/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.SmoothedAdversary
public import CSLibExt.MachineLearning.PACLearning.NearestNeighborBound
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# One round of the coupling of a smooth law with independent samples

Let $\mu$ be a probability measure on a measurable space $X$, $0 < \sigma \le 1$, and $\eta$ a
Markov kernel to $X \times \{0, 1\}$ whose marginals $D_a$ on $X$ are $\sigma$-smooth with respect
to $\mu$. Then `exists_roundCoupling` gives, for every $k$, a Markov kernel $\rho$ to
$(X \times \{0, 1\}) \times X^k$ whose first marginal is $\eta$, whose second marginal is the law of
$k$ independent samples from $\mu$, and under which the point of the pair differs from every sample
with probability at most $(1 - \sigma)^k$. That event is measurable (`measurableSet_forall_ne`),
since the diagonal of $X \times X$ is assumed to be measurable.

The construction needs no density: $\sigma D_a \le \mu$, so $\mu = \sigma D_a + (1 - \sigma) R_a$
with $R_a = (\mu - \sigma D_a)/(1 - \sigma)$. With independent coins $b_j$ true with probability
$\sigma$, pairs $w_j$ of law $\eta(a)$, points $v_j$ of law $R_a$ and a spare pair $f$ of law
$\eta(a)$, the samples are $z_j = (w_j)_1$ if $b_j$ and $v_j$ otherwise, and the pair is $w_J$ for
the first $J$ with $b_J$, or $f$ if there is none.

## References

* A. Block, Y. Dagan, N. Golowich and A. Rakhlin, Smoothed online learning is as easy as
  statistical learning, *COLT* (2022), Lemma 14.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.SmoothedAdversary

variable {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]

-- `k` independent draws from a Markov kernel.
private noncomputable def iidKernel {β : Type*} [MeasurableSpace β] (η : Kernel α β)
    [IsMarkovKernel η] (k : ℕ) : Kernel α (Fin k → β) where
  toFun a := Measure.pi fun _ ↦ η a
  measurable' := (PACLearning.measurable_conditionalPi η).comp
    (measurable_pi_iff.2 fun (_ : Fin k) ↦ measurable_id)

-- The draws of `iidKernel` form a probability measure.
private instance {β : Type*} [MeasurableSpace β] (η : Kernel α β) [IsMarkovKernel η] (k : ℕ) :
    IsMarkovKernel (iidKernel η k) where
  isProbabilityMeasure a := by
    change IsProbabilityMeasure (Measure.pi fun _ ↦ η a)
    infer_instance

-- A smooth measure times `σ` is below the base measure.
private theorem smul_le_of_isSmooth {μ D : Measure X} {σ : ℝ≥0} (hσ0 : 0 < σ)
    (h : IsSmooth μ σ D) : (σ : ℝ≥0∞) • D ≤ μ :=
  Measure.le_iff.2 fun E hE ↦ by
    rw [smul_apply, smul_eq_mul]
    calc (σ : ℝ≥0∞) * D E ≤ σ * (μ E / σ) := by gcongr; exact h E hE
      _ = μ E := ENNReal.mul_div_cancel (by simpa using hσ0.ne') ENNReal.coe_ne_top

-- The residual measure `(μ - σ D) / (1 - σ)` on a measurable set, for `σ D ≤ μ`.
private theorem residual_apply {μ D : Measure X} [IsFiniteMeasure D] {σ : ℝ≥0}
    (hle : (σ : ℝ≥0∞) • D ≤ μ) {E : Set X} (hE : MeasurableSet E) :
    (((1 - σ : ℝ≥0) : ℝ≥0∞)⁻¹ • (μ - (σ : ℝ≥0∞) • D)) E =
      ((1 - σ : ℝ≥0) : ℝ≥0∞)⁻¹ * (μ E - σ * D E) := by
  have : IsFiniteMeasure ((σ : ℝ≥0∞) • D) := D.smul_finite ENNReal.coe_ne_top
  rw [smul_apply, Measure.sub_apply hE hle, smul_apply, smul_eq_mul, smul_eq_mul]

-- The residual laws of a round: `(μ - σ D_a) / (1 - σ)` for `σ < 1`, and `μ` for `σ = 1`.
private noncomputable def residualKernel (μ : Measure X) {σ : ℝ≥0} (hσ0 : 0 < σ)
    (η : Kernel α (X × Bool)) [IsMarkovKernel η] (hη : ∀ a, IsSmooth μ σ (η a).fst) :
    Kernel α X where
  toFun a := if σ < 1 then ((1 - σ : ℝ≥0) : ℝ≥0∞)⁻¹ • (μ - (σ : ℝ≥0∞) • (η a).fst) else μ
  measurable' := by
    by_cases hσ : σ < 1
    · simp only [hσ, ↓reduceIte]
      refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
      simp_rw [residual_apply (smul_le_of_isSmooth hσ0 (hη _)) hE, Measure.fst_apply hE]
      exact (measurable_const.sub ((η.measurable_coe (measurable_fst hE)).const_mul _)).const_mul _
    · simp only [hσ, ↓reduceIte]
      exact measurable_const

-- The residual laws are probability measures.
private instance {μ : Measure X} [IsProbabilityMeasure μ] {σ : ℝ≥0} {hσ0 : 0 < σ}
    {η : Kernel α (X × Bool)} [IsMarkovKernel η] {hη : ∀ a, IsSmooth μ σ (η a).fst} :
    IsMarkovKernel (residualKernel μ hσ0 η hη) where
  isProbabilityMeasure a := by
    change IsProbabilityMeasure (if σ < 1 then _ else μ)
    split_ifs with hσ
    · constructor
      rw [residual_apply (smul_le_of_isSmooth hσ0 (hη a)) MeasurableSet.univ, measure_univ,
        measure_univ, mul_one]
      have h1 : ((1 - σ : ℝ≥0) : ℝ≥0∞) = 1 - σ := by rw [ENNReal.coe_sub, ENNReal.coe_one]
      rw [← h1]
      exact ENNReal.inv_mul_cancel (by simpa [tsub_eq_zero_iff_le] using hσ) ENNReal.coe_ne_top
    · infer_instance

-- The base measure is the mixture `σ D_a + (1 - σ) R_a` of the smooth law and the residual law.
private theorem mul_add_mul_residualKernel (μ : Measure X) [IsProbabilityMeasure μ] {σ : ℝ≥0}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (η : Kernel α (X × Bool)) [IsMarkovKernel η]
    (hη : ∀ a, IsSmooth μ σ (η a).fst) (a : α) {E : Set X} (hE : MeasurableSet E) :
    (σ : ℝ≥0∞) * (η a).fst E + (1 - σ) * residualKernel μ hσ0 η hη a E = μ E := by
  have hle := smul_le_of_isSmooth hσ0 (hη a)
  change _ + _ * (if σ < 1 then _ else μ) E = _
  split_ifs with hσ
  · have hE' : (σ : ℝ≥0∞) * (η a).fst E ≤ μ E := by simpa using hle E
    rw [residual_apply hle hE, ENNReal.coe_sub, ENNReal.coe_one, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simpa [tsub_eq_zero_iff_le] using hσ)
        (tsub_le_self.trans_lt ENNReal.one_lt_top).ne, one_mul, add_tsub_cancel_of_le hE']
  · -- For `σ = 1` the smooth law is the base measure.
    have h1 : σ = 1 := le_antisymm hσ1 (not_lt.1 hσ)
    subst h1
    have hle' : (η a).fst ≤ μ := by simpa using hle
    rw [Measure.eq_of_le_of_measure_univ_eq hle' (by simp)]
    simp

-- The coin of acceptance, true with probability `σ`.
private noncomputable def coin (σ : ℝ≥0) (hσ1 : σ ≤ 1) : Measure Bool :=
  bernoulliMeasure true false ⟨σ, σ.2, by exact_mod_cast hσ1⟩

-- The coin's probabilities.
private theorem coin_singleton (σ : ℝ≥0) (hσ1 : σ ≤ 1) (c : Bool) :
    coin σ hσ1 {c} = if c then (σ : ℝ≥0∞) else 1 - σ := by
  cases c
  · rw [coin, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp)
      (by simp)]
    simp only [Bool.false_eq_true, ↓reduceIte, ← ENNReal.coe_one, ← ENNReal.coe_sub]
    congr 1
    ext
    simp [unitInterval.toNNReal, unitInterval.symm, NNReal.coe_sub hσ1]
    rfl
  · rw [coin, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp)
      (by simp)]
    simp only [↓reduceIte]
    congr 1

-- The outcome of a round from the coins `b`, the adversary's pairs `w`, the residual points `v`
-- and a spare pair `f`: the pair of the first accepted proposal (or `f`), and the proposals.
private def roundMap (k : ℕ)
    (ω : (Fin k → Bool) × ((Fin k → X × Bool) × ((Fin k → X) × (X × Bool)))) :
    (X × Bool) × (Fin k → X) :=
  (((List.finRange k).find? ω.1).elim ω.2.2.2 ω.2.1,
    fun j ↦ if ω.1 j then (ω.2.1 j).1 else ω.2.2.1 j)

-- The outcome of a round is measurable.
private theorem measurable_roundMap (k : ℕ) : Measurable (roundMap (X := X) k) := by
  refine measurable_from_prod_countable_right fun b ↦ ?_
  refine Measurable.prodMk ?_ (measurable_pi_iff.2 fun j ↦ ?_)
  · rcases h : (List.finRange k).find? b with _ | j
    · simp only [h, Option.elim]
      exact measurable_snd.snd
    · simp only [h, Option.elim]
      exact (measurable_pi_apply j).comp measurable_fst
  · by_cases hb : b j
    · simp only [hb, ↓reduceIte]
      exact measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact (measurable_pi_apply j).comp measurable_snd.fst

/-- **The failure event of a round is measurable: for a measurable space $X$ whose diagonal in
$X \times X$ is measurable and every $k \in \mathbb{N}$, the set of the pairs
$((x, y), (z_j)_{j < k})$ in $(X \times \{0, 1\}) \times X^k$ with $x \ne z_j$ for every $j$ is
measurable.**

Source: derived here. -/
theorem measurableSet_forall_ne [MeasurableEq X] {k : ℕ} :
    MeasurableSet {p : (X × Bool) × (Fin k → X) | ∀ j, p.1.1 ≠ p.2 j} := by
  simp_rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j ↦ ?_
  change MeasurableSet {p : (X × Bool) × (Fin k → X) | p.1.1 = p.2 j}ᶜ
  exact (measurableSet_eq_fun measurable_fst.fst
    ((measurable_pi_apply (X := fun _ : Fin k ↦ X) j).comp measurable_snd)).compl

/-- **One round of the coupling: for a probability measure $\mu$ on a measurable space $X$ whose
diagonal in $X \times X$ is measurable, $0 < \sigma \le 1$, a Markov kernel $\eta$ from a measurable
space $A$ to $X \times \{0, 1\}$ whose marginals on $X$ are $\sigma$-smooth with respect to $\mu$,
and every $k \in \mathbb{N}$, there is a Markov kernel $\rho$ from $A$ to
$(X \times \{0, 1\}) \times X^k$ such that, for every $a \in A$, the first marginal of $\rho(a)$ is
$\eta(a)$, the second is the law of $k$ independent samples from $\mu$, and the point of the pair
differs from every sample with probability at most $(1 - \sigma)^k$.** A measure $D$ on $X$ is
$\sigma$-smooth with respect to $\mu$ when $D(E) \le \mu(E)/\sigma$ for every measurable set $E$.
The diagonal is measurable in standard Borel spaces and in countable spaces with measurable
singletons. For $k = 0$ the bound is $1$.

Source: in substance, A. Block, Y. Dagan, N. Golowich and A. Rakhlin, Smoothed online learning is
as easy as statistical learning, *COLT* (2022), Lemma 14; derived here: the construction through
the mixture $\mu = \sigma D + (1 - \sigma) R$, without densities. -/
theorem exists_roundCoupling [MeasurableEq X] {μ : Measure X} [IsProbabilityMeasure μ] {σ : ℝ≥0}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (η : Kernel α (X × Bool)) [IsMarkovKernel η]
    (hη : ∀ a, IsSmooth μ σ (η a).fst) (k : ℕ) :
    ∃ ρ : Kernel α ((X × Bool) × (Fin k → X)), IsMarkovKernel ρ ∧
      (∀ a, (ρ a).map Prod.fst = η a) ∧ (∀ a, (ρ a).map Prod.snd = Measure.pi fun _ ↦ μ) ∧
      ∀ a, ρ a {p | ∀ j, p.1.1 ≠ p.2 j} ≤ (1 - σ) ^ k := by
  set R := residualKernel μ hσ0 η hη
  have : IsProbabilityMeasure (coin σ hσ1) := by unfold coin; infer_instance
  set P := Kernel.const α (Measure.pi fun _ : Fin k ↦ coin σ hσ1) ×ₖ
    (iidKernel η k ×ₖ (iidKernel R k ×ₖ η))
  have hg := measurable_roundMap (X := X) k
  have hP : ∀ a, P a = (Measure.pi fun _ : Fin k ↦ coin σ hσ1).prod
      ((Measure.pi fun _ : Fin k ↦ η a).prod ((Measure.pi fun _ : Fin k ↦ R a).prod (η a))) :=
    fun a ↦ by simp only [P, Kernel.prod_apply, Kernel.const_apply]; rfl
  refine ⟨P.map (roundMap k), Kernel.IsMarkovKernel.map _ hg, fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · -- The selected pair has the adversary's law, whatever the coins.
    rw [Kernel.map_apply _ hg, Measure.map_map measurable_fst hg]
    ext A hA
    have hm := (measurable_fst.comp hg) hA
    rw [Measure.map_apply (measurable_fst.comp hg) hA, hP, Measure.prod_apply hm]
    have hslice : ∀ b, ((Measure.pi fun _ : Fin k ↦ η a).prod ((Measure.pi fun _ : Fin k ↦ R a).prod
        (η a))) (Prod.mk b ⁻¹' ((Prod.fst ∘ roundMap k) ⁻¹' A)) = η a A := fun b ↦ by
      rcases h : (List.finRange k).find? b with _ | j
      · have : Prod.mk b ⁻¹' ((Prod.fst ∘ roundMap k) ⁻¹' A) = Set.univ ×ˢ (Set.univ ×ˢ A) := by
          ext y
          simp [roundMap, h]
        rw [this, Measure.prod_prod, Measure.prod_prod]
        simp
      · have : Prod.mk b ⁻¹' ((Prod.fst ∘ roundMap k) ⁻¹' A) =
            (Function.eval j ⁻¹' A) ×ˢ Set.univ := by
          ext y
          simp [roundMap, h]
        rw [this, Measure.prod_prod,
          (measurePreserving_eval (fun _ : Fin k ↦ η a) j).measure_preimage hA.nullMeasurableSet]
        simp
    simp_rw [hslice]
    rw [lintegral_const, measure_univ, mul_one]
  · -- The proposals are independent, each with the law `σ D + (1 - σ) R = μ`.
    rw [Kernel.map_apply _ hg, Measure.map_map measurable_snd hg]
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    have hm := (measurable_snd.comp hg) (MeasurableSet.univ_pi hs)
    rw [Measure.map_apply (measurable_snd.comp hg) (MeasurableSet.univ_pi hs), hP,
      Measure.prod_apply hm, lintegral_fintype]
    have hslice : ∀ b, ((Measure.pi fun _ : Fin k ↦ η a).prod ((Measure.pi fun _ : Fin k ↦ R a).prod
        (η a))) (Prod.mk b ⁻¹' ((Prod.snd ∘ roundMap k) ⁻¹' Set.univ.pi s)) =
        ∏ j, (if b j then (η a).fst (s j) else R a (s j)) := fun b ↦ by
      have : Prod.mk b ⁻¹' ((Prod.snd ∘ roundMap k) ⁻¹' Set.univ.pi s) =
          (Set.univ.pi fun j ↦ if b j then Prod.fst ⁻¹' s j else Set.univ) ×ˢ
            ((Set.univ.pi fun j ↦ if b j then Set.univ else s j) ×ˢ Set.univ) := by
        ext y
        simp only [Set.mem_preimage, Function.comp_apply, roundMap, Set.mem_pi, Set.mem_univ,
          true_implies, Set.mem_prod, and_true]
        refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun h j ↦ ?_⟩
        · have := h j
          by_cases hb : b j <;> simp_all
        · have := h j
          by_cases hb : b j <;> simp_all
        · have h1 := h.1 j
          have h2 := h.2 j
          by_cases hb : b j <;> simp_all
      rw [this, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, measure_univ,
        mul_one, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      cases b j <;> simp [Measure.fst_apply (hs j)]
    simp_rw [hslice]
    have hsing : ∀ b : Fin k → Bool, (Measure.pi fun _ : Fin k ↦ coin σ hσ1) {b} =
        ∏ j, coin σ hσ1 {b j} := fun b ↦ by
      rw [← Set.univ_pi_singleton, Measure.pi_pi]
    simp_rw [hsing, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j (c : Bool) ↦
      (if c then (η a).fst (s j) else R a (s j)) * coin σ hσ1 {c})]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_bool, coin_singleton, coin_singleton]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [mul_comm, mul_comm (R a (s j))]
    exact mul_add_mul_residualKernel μ hσ0 hσ1 η hη a (hs j)
  · -- The pair's point is a proposal unless every coin is false.
    rw [Kernel.map_apply' _ hg a measurableSet_forall_ne, hP]
    calc _ ≤ (Measure.pi fun _ : Fin k ↦ coin σ hσ1).prod
          ((Measure.pi fun _ : Fin k ↦ η a).prod ((Measure.pi fun _ : Fin k ↦ R a).prod (η a)))
          ((Set.univ.pi fun _ ↦ {false}) ×ˢ Set.univ) := measure_mono ?_
      _ = (1 - σ) ^ k := by
        rw [Measure.prod_prod, Measure.pi_pi, measure_univ, mul_one]
        simp [coin_singleton]
    rintro ⟨b, y⟩ hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, roundMap] at hω
    simp only [Set.mem_prod, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff, true_implies,
      and_true]
    intro j
    by_contra hj
    rcases h : (List.finRange k).find? b with _ | j0
    · rw [List.find?_eq_none] at h
      exact h j (List.mem_finRange j) (by simpa using hj)
    · have hb : b j0 = true := List.find?_some h
      have := hω j0
      simp [h, hb] at this

end Cslib.MachineLearning.SmoothedAdversary
