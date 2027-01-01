/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.FunProp

@[expose] public section

section
open MeasureTheory Set

namespace MathlibExt.Probability.DeFinettiWanted

/-!
# Binary de Finetti representation theorem

The binary de Finetti representation of exchangeable
`ℕ → Bool` laws as mixtures of i.i.d. Bernoulli laws.
-/

variable {ι : Type*}

/-- Cylinder set: `ω (p s) = β s` for all `s`. -/
private def dfbCyl (p : ι → ℕ) (β : ι → Bool) : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | ∀ s, ω (p s) = β s}

private theorem measurableSet_dfbCyl [inst : Finite ι] (p : ι → ℕ) (β : ι → Bool) :
    MeasurableSet (dfbCyl p β) := by
  simp only [dfbCyl, ofPred_forall]
  exact .iInter fun s => (measurable_pi_apply (p s) :
    Measurable fun ω : ℕ → Bool => ω (p s)) (measurableSet_singleton (β s))

/-- Frequency of ones among the first `N` coordinates of `ω`, taken to be zero for `N = 0`. -/
private noncomputable def dfbFreq (N : ℕ) (ω : ℕ → Bool) : ℝ :=
  (∑ i : Fin N, if ω i = true then 1 else 0) / N

private theorem dfbFreq_mem (N : ℕ) (ω : ℕ → Bool) : dfbFreq N ω ∈ Icc (0 : ℝ) 1 := by
  have h : ∑ i : Fin N, (if ω i = true then (1 : ℝ) else 0) ≤ N := by
    simpa using Finset.sum_le_card_nsmul Finset.univ
      (fun i : Fin N => if ω i = true then (1 : ℝ) else 0) 1 (fun i _ => by split_ifs <;> simp)
  exact ⟨div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> simp) N.cast_nonneg,
    div_le_one_of_le₀ h N.cast_nonneg⟩

private theorem measurable_dfbFreq (N : ℕ) : Measurable (dfbFreq N) :=
  (Finset.measurable_sum Finset.univ fun (i : Fin N) _ => (Measurable.of_discrete
    (f := fun b : Bool => if b = true then (1 : ℝ) else 0)).comp
      (measurable_pi_apply (i : ℕ))).div_const _

/-- If `μ` is invariant under finitely supported coordinate permutations, the cylinders of a
fixed pattern `β` along any two injections of a finite type `ι` into `ℕ` have equal measure. -/
private theorem measure_dfbCyl_eq [inst : Finite ι] {μ : Measure (ℕ → Bool)}
    (hμ : ∀ σ : Equiv.Perm ℕ, {n : ℕ | σ n ≠ n}.Finite → μ.map (fun ω => ω ∘ ⇑σ) = μ)
    {f g : ι → ℕ} (β : ι → Bool) (hf : f.Injective) (hg : g.Injective) :
    μ (dfbCyl f β) = μ (dfbCyl g β) := by
  classical
  have := Fintype.ofFinite ι
  let U : Finset ℕ := Finset.univ.image f ∪ Finset.univ.image g
  let f' (i : ι) : U := ⟨f i, by simp [U]⟩
  let g' (i : ι) : U := ⟨g i, by simp [U]⟩
  have hf' : f'.Injective := fun a b h => hf (congrArg Subtype.val h)
  have hg' : g'.Injective := fun a b h => hg (congrArg Subtype.val h)
  let e := (Equiv.ofInjective g' hg').symm.trans (Equiv.ofInjective f' hf')
  let σ : Equiv.Perm ℕ := Equiv.Perm.ofSubtype e.extendSubtype
  have hσ (i : ι) : σ (g i) = f i := by
    rw [show σ (g i) = e.extendSubtype (g' i) from Equiv.Perm.ofSubtype_apply_of_mem _ (g' i).2,
      Equiv.extendSubtype_apply_of_mem e _ ⟨i, rfl⟩]
    simp [e, f']
  have hfin : {n : ℕ | σ n ≠ n}.Finite :=
    U.finite_toSet.subset fun n hn => by_contra fun h =>
      hn (Equiv.Perm.ofSubtype_apply_of_not_mem _ h)
  have hmeas : Measurable fun ω : ℕ → Bool => ω ∘ ⇑σ :=
    Measurable.of_eval fun i => measurable_pi_apply (σ i)
  conv_rhs => rw [← hμ σ hfin, Measure.map_apply hmeas (measurableSet_dfbCyl g β)]
  simp [dfbCyl, hσ]

/-- For `N ≠ 0` and a pattern `β` on a finite type `ι` with decidable equality, the product of
empirical frequencies in `ω` is the fraction of maps `ι → Fin N` that realize `β` in `ω`. -/
private theorem prod_dfbFreq [inst : Fintype ι] [dec : DecidableEq ι] {N : ℕ} (hN : N ≠ 0)
    (β : ι → Bool) (ω : ℕ → Bool) :
    ∏ s, (if β s = true then dfbFreq N ω else 1 - dfbFreq N ω) =
      (∑ p : ι → Fin N, (dfbCyl (fun s => (p s : ℕ)) β).indicator 1 ω) /
        (N : ℝ) ^ Fintype.card ι := by
  have h (b : Bool) : (if b = true then dfbFreq N ω else 1 - dfbFreq N ω) =
      (∑ j : Fin N, if ω j = b then (1 : ℝ) else 0) / N := by
    cases b
    · have hj (j : Fin N) : (if ω j = false then (1 : ℝ) else 0) =
          1 - if ω j = true then 1 else 0 := by cases ω j <;> simp
      simp [dfbFreq, hj, sub_div, hN]
    · simp [dfbFreq]
  simp_rw [h]
  rw [Finset.prod_div_distrib, Fintype.prod_sum]
  simp [Finset.prod_boole, indicator_apply, dfbCyl]

/-- Let `μ` be a probability measure invariant under finitely supported coordinate permutations.
For a pattern `β` on a finite type `ι`, an injection `q : ι → ℕ` and `N ≠ 0`, the expected product
of empirical frequencies differs from the probability of the cylinder along `q` by at most the
fraction of noninjective maps `ι → Fin N`. -/
private theorem abs_integral_prod_dfbFreq_sub_le [inst : Fintype ι]
    (μ : ProbabilityMeasure (ℕ → Bool))
    (hμ : ∀ σ : Equiv.Perm ℕ, {n : ℕ | σ n ≠ n}.Finite →
      Measure.map (fun ω => ω ∘ ⇑σ) (μ : Measure (ℕ → Bool)) = (μ : Measure (ℕ → Bool)))
    {q : ι → ℕ} (hq : q.Injective) (β : ι → Bool) {N : ℕ} (hN : N ≠ 0) :
    |(∫ ω, ∏ s, (if β s = true then dfbFreq N ω else 1 - dfbFreq N ω) ∂μ) -
        (μ : Measure (ℕ → Bool)).real (dfbCyl q β)| ≤
      1 - (N.descFactorial (Fintype.card ι) : ℝ) / (N : ℝ) ^ Fintype.card ι := by
  classical
  have hpow : (0 : ℝ) < (N : ℝ) ^ Fintype.card ι :=
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) _
  have hcard : ∑ p : ι → Fin N, (if p.Injective then (0 : ℝ) else 1) =
      (N : ℝ) ^ Fintype.card ι - N.descFactorial (Fintype.card ι) := by
    have h1 : ∑ p : ι → Fin N, (if p.Injective then (1 : ℝ) else 0) =
        N.descFactorial (Fintype.card ι) := by
      rw [Finset.sum_boole, ← Fintype.card_subtype,
        Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding ι (Fin N)),
        Fintype.card_embedding_eq, Fintype.card_fin]
    rw [← h1, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    simp only [ite_add_ite, zero_add, add_zero, ite_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_one]
  simp only [prod_dfbFreq hN]
  rw [integral_div, integral_finsetSum _
    (f := fun p : ι → Fin N => (dfbCyl (fun s => (p s : ℕ)) β).indicator 1)
    fun p _ => (integrable_const 1).indicator (measurableSet_dfbCyl _ _)]
  simp only [integral_indicator_one (measurableSet_dfbCyl _ _)]
  -- Injective samples contribute no error by exchangeability; the others cost at most one.
  let m := (μ : Measure (ℕ → Bool))
  have h : |∑ p : ι → Fin N, (m.real (dfbCyl (fun s => (p s : ℕ)) β) - m.real (dfbCyl q β))| ≤
      (N : ℝ) ^ Fintype.card ι - N.descFactorial (Fintype.card ι) := by
    rw [← hcard]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← sub_nonneg, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun p _ => sub_nonneg.2 ?_
    split_ifs with hp
    · rw [measureReal_def, measure_dfbCyl_eq (f := fun s => (p s : ℕ)) hμ β
        (Fin.val_injective.comp hp) hq, measureReal_def, sub_self, abs_zero]
    · exact abs_sub_le_iff.2
        ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
          (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at h
  rw [div_sub' hpow.ne', abs_div, abs_of_pos hpow, one_sub_div hpow.ne']
  exact (div_le_div_iff_of_pos_right hpow).2 h

private theorem tendsto_descFactorial_div_pow (k : ℕ) :
    Filter.Tendsto (fun N : ℕ => (Nat.descFactorial N k : ℝ) / (N : ℝ) ^ k)
      Filter.atTop (nhds 1) := by
  have hne : ∀ᶠ N : ℕ in Filter.atTop, ((N : ℝ) ^ k) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact pow_ne_zero k (by exact_mod_cast ne_of_gt hN)
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp (isEquivalent_descFactorial k)

private theorem exists_eq_of_tendsto_comp_of_compactSpace {X : Type*} [top : TopologicalSpace X]
    [compact : CompactSpace X] (u : ℕ → X) :
    ∃ x : X, ∀ Φ : X → ℝ, Continuous Φ → ∀ L : ℝ,
      Filter.Tendsto (fun N => Φ (u N)) Filter.atTop (nhds L) → Φ x = L := by
  obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace (Filter.map u Filter.atTop)
  refine ⟨x, fun Φ hΦ L hlim => by_contra fun hne => ?_⟩
  have h : ClusterPt (Φ x) (nhds L) :=
    ClusterPt.mono (MapClusterPt.continuousAt_comp hΦ.continuousAt hx) hlim
  exact clusterPt_iff_not_disjoint.1 h (disjoint_nhds_nhds.2 hne)

/--
**De Finetti's theorem for binary sequences.** Let $\mu$ be a probability measure on the space
$\{0, 1\}^{\mathbb{N}}$ of binary sequences $\omega = (\omega_i)_{i \in \mathbb{N}}$, with $0$ and
$1$ standing for false and true. Suppose $\mu$ is exchangeable: for every permutation $\pi$ of
$\mathbb{N}$ that moves only finitely many points, the image of $\mu$ under the map
$\omega \mapsto \omega \circ \pi$ is $\mu$. Then there is a probability measure $\nu$ on $[0, 1]$
such that for all disjoint finite sets $A, B \subseteq \mathbb{N}$,
$$\mu\{\omega : \omega_i = 1 \text{ for all } i \in A \text{ and } \omega_i = 0 \text{ for all }
i \in B\} = \int_{[0, 1]} p^{|A|} (1 - p)^{|B|} \, d\nu(p).$$

Proves `Wanted` entry `deFinetti_binary`.

Source: B. de Finetti, Funzione caratteristica di un fenomeno aleatorio, Atti Accad.
Naz. Lincei 4 (1931) and La prévision: ses lois logiques (1937); textbook in Kallenberg,
Probabilistic Symmetries and Invariance Principles; also Durrett, Probability Theory and Examples
-/
theorem deFinetti_binary
    (μ : ProbabilityMeasure (ℕ → Bool))
    (hμ : ∀ (σ : Equiv.Perm ℕ), Set.Finite {n : ℕ | σ n ≠ n} →
      Measure.map (fun ω : ℕ → Bool => ω ∘ ⇑σ) (μ : Measure (ℕ → Bool)) =
        (μ : Measure (ℕ → Bool))) :
    ∃ (ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)),
      ∀ (A B : Finset ℕ), Disjoint A B →
        (μ : Measure (ℕ → Bool))
          {ω : ℕ → Bool | (∀ i ∈ A, ω i = true) ∧ (∀ i ∈ B, ω i = false)} =
          ENNReal.ofReal
            (MeasureTheory.integral (ν : Measure (Set.Icc (0 : ℝ) 1))
              (fun p : Set.Icc (0 : ℝ) 1 =>
                (p.val : ℝ) ^ A.card * (1 - (p.val : ℝ)) ^ B.card)) := by
  classical
  let F (N : ℕ) (ω : ℕ → Bool) : Icc (0 : ℝ) 1 := ⟨dfbFreq N ω, dfbFreq_mem N ω⟩
  obtain ⟨ν, hν⟩ := exists_eq_of_tendsto_comp_of_compactSpace fun N => μ.map (F N)
  refine ⟨ν, fun A B hAB => ?_⟩
  let q : ↥A ⊕ ↥B → ℕ := Sum.elim Subtype.val Subtype.val
  let β : ↥A ⊕ ↥B → Bool := Sum.elim (fun _ => true) (fun _ => false)
  have hq : q.Injective := by
    refine Function.Injective.sumElim (fun _ _ h => Subtype.ext h) (fun _ _ h => Subtype.ext h) ?_
    exact fun i j hij => Finset.disjoint_left.1 hAB i.2 (hij.symm ▸ j.2)
  have hset : {ω : ℕ → Bool | (∀ i ∈ A, ω i = true) ∧ ∀ i ∈ B, ω i = false} = dfbCyl q β := by
    ext ω
    simp [dfbCyl, q, β, Sum.forall]
  have hprod (x : ℝ) : ∏ s, (if β s = true then x else 1 - x) = x ^ A.card * (1 - x) ^ B.card := by
    simp [Fintype.prod_sum_type, β]
  let Φ : BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ :=
    .mkOfCompact ⟨fun p => (p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ B.card, by fun_prop⟩
  have hval := hν _ (ProbabilityMeasure.continuous_integral_boundedContinuousFunction Φ)
    ((μ : Measure (ℕ → Bool)).real (dfbCyl q β)) <| by
      have hlim := (tendsto_descFactorial_div_pow (Fintype.card (↥A ⊕ ↥B))).const_sub 1
      rw [sub_self] at hlim
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
        ?_ hlim)
      filter_upwards [Filter.eventually_ne_atTop 0] with N hN
      rw [ProbabilityMeasure.toMeasure_map, integral_map
        ((measurable_dfbFreq N).subtype_mk).aemeasurable Φ.continuous.aestronglyMeasurable]
      have h := abs_integral_prod_dfbFreq_sub_le μ hμ hq β hN
      simp only [hprod] at h
      exact h
  rw [hset, ← ofReal_measureReal, ← hval]
  rfl

end MathlibExt.Probability.DeFinettiWanted
end
