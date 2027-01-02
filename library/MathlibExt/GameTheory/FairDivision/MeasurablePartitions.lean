/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import MathlibExt.MeasureTheory.Measure.Atomless
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.MeasureTheory.Integral.LyapunovConvexity

/-!
# Partitions of a cake and the values of their pieces

Finitely many atomless probability measures on a measurable space give the values that players
assign to the parts of a cake. A partition into `k ≥ 1` measurable pieces has a matrix of values,
one for every player and piece. The set of these matrices is compact and convex. So the cake can be
divided so that every player values the pieces in prescribed proportions, and every continuous
function of the values has a best partition. If not all measures are equal, some partition with one
piece for each of the `n` players gives everyone a piece worth more than `1 / n`.

## Main definitions

* `IsPartition`: measurable, pairwise disjoint pieces with the whole space as union.
* `valueMatrices`: the set of the matrices of values of all partitions into `k` pieces.

## Main statement

* `dubins_spanier`

## Implementation notes

The measures are atomless in the sense of `MeasureTheory.IsAtomless`. A division assigns to every
point shares of the `k` pieces that are nonnegative and sum to `1`. Lyapunov's convexity theorem
replaces a division by a partition with the same values.

## References

* L. E. Dubins and E. H. Spanier, *How to cut a cake fairly*, The American Mathematical Monthly 68
  (1961), 1–17 (not read; unverified).
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MathlibExt.GameTheory.FairDivision.MeasurablePartitions

variable {α : Type*} [MeasurableSpace α]

-- A partition of the whole space into the pieces `A 0, ..., A (k - 1)`: they are measurable and
-- pairwise disjoint, and their union is the whole space. A piece may be empty.
structure IsPartition {k : ℕ} (A : Fin k → Set α) : Prop where
  measurableSet : ∀ j, MeasurableSet (A j)
  disjoint : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  iUnion_eq : ⋃ j, A j = univ

-- The set of the matrices of the values `(μ i).real (A j)` of all partitions `A` into `k` pieces.
def valueMatrices {n : ℕ} (μ : Fin n → Measure α) (k : ℕ) : Set (Fin n → Fin k → ℝ) :=
  {M | ∃ A : Fin k → Set α, IsPartition A ∧ ∀ i j, M i j = (μ i).real (A j)}

-- Measurable shares of `k` pieces at every point: nonnegative, with sum `1`.
private structure IsDivision {k : ℕ} (φ : Fin k → α → ℝ) : Prop where
  measurable : ∀ j, Measurable (φ j)
  nonneg : ∀ j x, 0 ≤ φ j x
  sum_eq : ∀ x, ∑ j, φ j x = 1

-- The shares of a division are at most `1`.
private theorem IsDivision.le_one {k : ℕ} {φ : Fin k → α → ℝ} (h : IsDivision φ) (j : Fin k)
    (x : α) : φ j x ≤ 1 :=
  (Finset.single_le_sum (fun i _ => h.nonneg i x) (Finset.mem_univ j)).trans_eq (h.sum_eq x)

-- For a finite atomless measure, an integrable function `f` with values in a finite-dimensional
-- space and a measurable weight `φ` with values in `[0, 1]`, some measurable set `s` has the
-- integral of `f` over `s` equal to that of `φ • f`: the latter is the mean over `t` in `(0, 1]` of
-- the integrals of `f` over the sets where `t < φ`.
private theorem exists_setIntegral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {μ : Measure α} [IsFiniteMeasure μ] (hμ : IsAtomless μ) {f : α → E}
    (hf : Integrable f μ) {φ : α → ℝ} (hφ : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    ∃ s, MeasurableSet s ∧ ∫ x in s, f x ∂μ = ∫ x, φ x • f x ∂μ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨hK, hconv⟩ :=
    MathlibExt.MeasureTheory.Integral.LyapunovConvexityWanted.lyapunov_convexity f hf hμ
  set ν : Measure ℝ := volume.restrict (Ioc 0 1) with hν
  have : IsProbabilityMeasure ν := ⟨by simp [hν]⟩
  set S : Set (α × ℝ) := {p | p.2 < φ p.1} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_snd (hφ.comp measurable_fst)
  have hF : Integrable (S.indicator fun p : α × ℝ => f p.1) (μ.prod ν) :=
    (hf.comp_fst ν).indicator hSm
  have hsec : ∀ t, MeasurableSet {x | t < φ x} := fun t => measurableSet_lt measurable_const hφ
  have h2 : ∀ t, ∫ x, S.indicator (fun p : α × ℝ => f p.1) (x, t) ∂μ =
      ∫ x in {x | t < φ x}, f x ∂μ := fun t => by
      rw [← integral_indicator (hsec t)]
      rfl
  have h3 : ∀ x, ∫ t, S.indicator (fun p : α × ℝ => f p.1) (x, t) ∂ν = φ x • f x := fun x => by
    have hset : MeasurableSet {t : ℝ | t < φ x} := measurableSet_Iio
    have h4 : (fun t => S.indicator (fun p : α × ℝ => f p.1) (x, t)) =
        {t : ℝ | t < φ x}.indicator fun _ => f x := rfl
    rw [h4, integral_indicator hset, setIntegral_const, hν, measureReal_restrict_apply hset]
    have h5 : {t : ℝ | t < φ x} ∩ Ioc 0 1 = Ioo 0 (φ x) := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_Ioo]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans (h1 x)⟩⟩
    rw [h5, Real.volume_real_Ioo_of_le (h0 x), sub_zero]
  have hmem := hconv.integral_mem (μ := ν) hK.isClosed
    (f := fun t => ∫ x, S.indicator (fun p : α × ℝ => f p.1) (x, t) ∂μ)
    (Filter.Eventually.of_forall fun t => ⟨_, hsec t, h2 t⟩) hF.integral_prod_right
  obtain ⟨s, hs, he⟩ := hmem
  refine ⟨s, hs, he.symm.trans ?_⟩
  rw [integral_integral_swap (f := fun t x => S.indicator (fun p : α × ℝ => f p.1) (x, t))
    hF.swap]
  exact integral_congr_ae (Filter.Eventually.of_forall h3)

-- For a finite atomless measure, an integrable function `f` with values in a finite-dimensional
-- space and a division `φ` into `m + 1` pieces, some partition has the integral of `f` over the
-- piece `j` equal to that of `φ j • f`, for every `j`.
private theorem exists_partition_setIntegral_eq (m : ℕ) : ∀ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure α} [IsFiniteMeasure μ]
    (_ : IsAtomless μ) {f : α → E} (_ : Integrable f μ) {φ : Fin (m + 1) → α → ℝ}
    (_ : IsDivision φ), ∃ A : Fin (m + 1) → Set α, IsPartition A ∧
      ∀ j, ∫ x in A j, f x ∂μ = ∫ x, φ j x • f x ∂μ := by
  induction m with
  | zero =>
    intro E _ _ _ μ _ _ f _ φ hφ
    refine ⟨fun _ => univ, ⟨fun _ => .univ, fun i j h => absurd (by omega) h,
      iUnion_const _⟩, fun j => ?_⟩
    rw [setIntegral_univ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h1 := hφ.sum_eq x
    rw [Fin.sum_univ_one] at h1
    obtain rfl : j = 0 := by omega
    simp only [h1, one_smul]
  | succ m ih =>
    intro E _ _ _ μ _ hμ f hf φ hφ
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    set r : α → ℝ := fun x => ∑ j : Fin (m + 1), φ j.succ x with hr
    have hr0 : ∀ x, 0 ≤ r x := fun x => Finset.sum_nonneg fun j _ => hφ.nonneg _ x
    have hrm : Measurable r := Finset.measurable_sum _ fun j _ => hφ.measurable _
    have hr1 : ∀ x, φ 0 x + r x = 1 := fun x => by
      have := hφ.sum_eq x
      rwa [Fin.sum_univ_succ] at this
    -- The shares of the remaining pieces.
    set χ : Fin (m + 1) → α → ℝ := fun j x =>
      if r x = 0 then (if j = 0 then 1 else 0) else φ j.succ x / r x with hχ
    have hχr : ∀ j x, r x * χ j x = φ j.succ x := fun j x => by
      by_cases h : r x = 0
      · have h1 : φ j.succ x = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hφ.nonneg _ x).1 h j (Finset.mem_univ j)
        rw [h, zero_mul, h1]
      · simp only [hχ, h, ite_false]
        field_simp
    have hχd : IsDivision χ := by
      refine ⟨fun j => Measurable.ite (hrm (measurableSet_singleton 0)) measurable_const
        ((hφ.measurable _).div hrm), fun j x => ?_, fun x => ?_⟩
      · by_cases h : r x = 0
        · simp only [hχ, h, ite_true]
          split_ifs <;> norm_num
        · simp only [hχ, h, ite_false]
          exact div_nonneg (hφ.nonneg _ x) (hr0 x)
      · by_cases h : r x = 0
        · simp [hχ, h]
        · simp only [hχ, h, ite_false]
          rw [← Finset.sum_div]
          exact div_self h
    have hχf : ∀ j, Integrable (fun x => χ j x • f x) μ := fun j =>
      hf.bdd_smul (C := 1) (hχd.measurable j).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (hχd.nonneg j x)]
          exact hχd.le_one j x)
    have hφi : ∀ j, ∀ g : α → E, Integrable g μ → Integrable (fun x => φ j x • g x) μ :=
      fun j g hg => hg.bdd_smul (C := 1) (hφ.measurable j).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (hφ.nonneg j x)]
          exact hφ.le_one j x)
    have hG : Integrable (fun x => (f x, fun j => χ j x • f x) : α → E × (Fin (m + 1) → E)) μ :=
      hf.prodMk (Integrable.of_eval hχf)
    obtain ⟨s, hs, hse⟩ := exists_setIntegral_eq hμ hG (hφ.measurable 0) (hφ.nonneg 0)
      (hφ.le_one 0)
    have hφG : Integrable (fun x => φ 0 x • ((f x, fun j => χ j x • f x) :
        E × (Fin (m + 1) → E))) μ :=
      hG.bdd_smul (C := 1) (hφ.measurable 0).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (hφ.nonneg 0 x)]
          exact hφ.le_one 0 x)
    have hs1 : ∫ x in s, f x ∂μ = ∫ x, φ 0 x • f x ∂μ := by
      have h := congrArg (ContinuousLinearMap.fst ℝ E (Fin (m + 1) → E)) hse
      rwa [← ContinuousLinearMap.integral_comp_comm _ hG.integrableOn,
        ← ContinuousLinearMap.integral_comp_comm _ hφG] at h
    have hs2 : ∀ j, ∫ x in s, χ j x • f x ∂μ = ∫ x, φ 0 x • χ j x • f x ∂μ := fun j => by
      have h := congrArg ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => E) j).comp
        (ContinuousLinearMap.snd ℝ E (Fin (m + 1) → E))) hse
      rwa [← ContinuousLinearMap.integral_comp_comm _ hG.integrableOn,
        ← ContinuousLinearMap.integral_comp_comm _ hφG] at h
    obtain ⟨A, hA, hAe⟩ := ih (isAtomless_restrict hs.compl hμ) (hf.restrict (s := sᶜ)) hχd
    refine ⟨Fin.cons s fun j => A j ∩ sᶜ, ⟨fun j => ?_, fun i j hij => ?_, ?_⟩, fun j => ?_⟩
    · refine Fin.cases hs (fun j => ?_) j
      exact (hA.measurableSet j).inter hs.compl
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact disjoint_compl_right.mono_right inter_subset_right
      | succ i =>
        induction j using Fin.cases with
        | zero => exact disjoint_compl_left.mono_left inter_subset_right
        | succ j =>
          exact (hA.disjoint i j fun h => hij (h ▸ rfl)).mono inter_subset_left inter_subset_left
    · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      by_cases hx : x ∈ s
      · exact ⟨0, hx⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (hA.iUnion_eq.symm ▸ mem_univ x)
        exact ⟨j.succ, hj, hx⟩
    · induction j using Fin.cases with
      | zero => exact hs1
      | succ j =>
        change ∫ x in A j ∩ sᶜ, f x ∂μ = _
        have h1 := hAe j
        rw [Measure.restrict_restrict (hA.measurableSet j)] at h1
        rw [h1]
        have h2 := integral_add_compl hs (hχf j)
        rw [hs2 j] at h2
        rw [← eq_sub_iff_add_eq'] at h2
        rw [h2, ← integral_sub (hχf j) (hφi 0 _ (hχf j))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only
        have h3 : φ 0 x = 1 - r x := by linarith [hr1 x]
        rw [← hχr j x, h3, sub_smul, one_smul, mul_smul, sub_sub_cancel]

section Finite

variable {n : ℕ} (μ : Fin n → Measure α)

-- Each of finitely many measures is at most their sum.
private theorem le_sum_measure (i : Fin n) : μ i ≤ ∑ i, μ i := fun u => by
  rw [_root_.sum_apply]
  exact Finset.single_le_sum (f := fun i => μ i u) (fun _ _ => zero_le) (Finset.mem_univ i)

variable [∀ i, IsFiniteMeasure (μ i)]

-- The sum of finitely many finite atomless measures is atomless.
private theorem isAtomless_sum (hμ : ∀ i, IsAtomless (μ i)) : IsAtomless (∑ i, μ i) :=
  fun s hs h => by
    rw [_root_.sum_apply] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    obtain ⟨t, hts, ht, h1, h2⟩ := hμ i s hs (pos_iff_ne_zero.2 hi)
    refine ⟨t, hts, ht, h1.trans_le (le_sum_measure μ i t), ?_⟩
    have h3 : 0 < μ i (s \ t) := by
      rw [measure_sdiff hts ht.nullMeasurableSet (measure_ne_top _ _)]
      exact tsub_pos_of_lt h2
    have h4 := measure_sdiff_add_inter (μ := ∑ i, μ i) s ht
    rw [inter_eq_right.2 hts, add_comm] at h4
    rw [← h4]
    exact ENNReal.lt_add_right (measure_ne_top _ _) (h3.trans_le (le_sum_measure μ i _)).ne'

-- For finitely many finite atomless measures and a division `φ` into `m + 1` pieces, some
-- partition gives the piece `j` the measure `∫ φ j`, for each of the measures.
private theorem exists_partition_of_division (hμ : ∀ i, IsAtomless (μ i)) {m : ℕ}
    {φ : Fin (m + 1) → α → ℝ} (hφ : IsDivision φ) :
    ∃ A : Fin (m + 1) → Set α, IsPartition A ∧ ∀ i j, (μ i).real (A j) = ∫ x, φ j x ∂μ i := by
  have hac : ∀ i, μ i ≪ ∑ i, μ i := fun i => Measure.absolutelyContinuous_of_le (le_sum_measure μ i)
  have hd : Integrable (fun x i => ((μ i).rnDeriv (∑ i, μ i) x).toReal) (∑ i, μ i) :=
    Integrable.of_eval fun i => Measure.integrable_toReal_rnDeriv
  obtain ⟨A, hA, h⟩ := exists_partition_setIntegral_eq m (isAtomless_sum μ hμ) hd hφ
  refine ⟨A, hA, fun i j => ?_⟩
  have hφd : Integrable (fun x => φ j x • fun i => ((μ i).rnDeriv (∑ i, μ i) x).toReal)
      (∑ i, μ i) :=
    hd.bdd_smul (C := 1) (hφ.measurable j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hφ.nonneg j x)]
        exact hφ.le_one j x)
  have h1 := congrArg (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) (h j)
  rw [← ContinuousLinearMap.integral_comp_comm _ hd.integrableOn,
    ← ContinuousLinearMap.integral_comp_comm _ hφd] at h1
  have h2 := Measure.setIntegral_toReal_rnDeriv (hac i) (A j)
  have h3 := integral_rnDeriv_smul (hac i) (f := φ j)
  rw [← h2, ← h3]
  refine h1.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  exact mul_comm _ _

-- For finitely many finite atomless measures, the set of the matrices of values of the partitions
-- into `m + 1` pieces is compact: it is a continuous image of a weak-star compact set of
-- functionals on the square-integrable functions of the sum of the measures.
private theorem isCompact_valueMatrices (hμ : ∀ i, IsAtomless (μ i)) (m : ℕ) :
    IsCompact (valueMatrices μ (m + 1)) := by
  set lam : Measure α := ∑ i, μ i with hlam
  have hac : ∀ i, μ i ≪ lam := fun i => Measure.absolutelyContinuous_of_le (le_sum_measure μ i)
  set o : Lp ℝ 2 lam := indicatorConstLp 2 .univ (measure_ne_top lam univ) (1 : ℝ) with ho
  have ho1 : ∀ g : Lp ℝ 2 lam, ⟪o, g⟫ = ∫ x, g x ∂lam := fun g => by
    rw [ho, L2.inner_indicatorConstLp_one, setIntegral_univ]
  -- The functionals that are nonnegative and sum to the integral.
  set S : Set (Fin (m + 1) → WeakDual ℝ (Lp ℝ 2 lam)) :=
    {T | (∀ j, ∀ g : Lp ℝ 2 lam, 0 ≤ g → 0 ≤ T j g) ∧ ∀ g : Lp ℝ 2 lam, ∑ j, T j g = ⟪o, g⟫}
    with hS
  have hev : ∀ (j : Fin (m + 1)) (g : Lp ℝ 2 lam),
      Continuous fun T : Fin (m + 1) → WeakDual ℝ (Lp ℝ 2 lam) => T j g :=
    fun j g => (WeakDual.eval_continuous g).comp (continuous_apply j)
  have hSc : IsClosed S := by
    have h1 : S = (⋂ j, ⋂ g : Lp ℝ 2 lam, ⋂ _ : 0 ≤ g, {T | 0 ≤ T j g}) ∩
        ⋂ g : Lp ℝ 2 lam, {T | ∑ j, T j g = ⟪o, g⟫} := by
      ext T
      simp [hS]
    rw [h1]
    refine IsClosed.inter (isClosed_iInter fun j => isClosed_iInter fun g => isClosed_iInter
      fun _ => isClosed_le continuous_const (hev j g)) (isClosed_iInter fun g => ?_)
    exact isClosed_eq (continuous_finsetSum _ fun j _ => hev j g) continuous_const
  have hSb : S ⊆ univ.pi fun _ => WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ‖o‖ :=
    fun T ⟨hT0, hT1⟩ j _ => by
      rw [mem_preimage, mem_closedBall_zero_iff]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g => ?_
      change ‖T j g‖ ≤ _
      have h1 : T j |g| ≤ ‖o‖ * ‖g‖ := by
        calc T j |g| ≤ ∑ j, T j |g| :=
              Finset.single_le_sum (fun i _ => hT0 i _ (abs_nonneg g)) (Finset.mem_univ j)
          _ = ⟪o, |g|⟫ := hT1 _
          _ ≤ ‖o‖ * ‖|g|‖ := real_inner_le_norm _ _
          _ = ‖o‖ * ‖g‖ := by rw [norm_abs_eq_norm]
      have h2 : 0 ≤ T j (|g| - g) := hT0 j _ (sub_nonneg.2 (le_abs_self g))
      have h3 : 0 ≤ T j (|g| + g) := hT0 j _ (by
        have := sub_nonneg.2 (neg_le_abs g)
        rwa [sub_neg_eq_add] at this)
      rw [map_sub] at h2
      rw [map_add] at h3
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
  have hScomp : IsCompact S :=
    (isCompact_univ_pi fun _ => WeakDual.isCompact_closedBall _ _).of_isClosed_subset hSc hSb
  -- The densities of the measures.
  have hdm : ∀ i, MemLp (fun x => ((μ i).rnDeriv lam x).toReal) 2 lam := fun i => by
    refine MemLp.of_bound (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable 1 ?_
    filter_upwards [Measure.rnDeriv_le_one_of_le (le_sum_measure μ i)] with x hx
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)
  obtain ⟨D, hD⟩ : ∃ D : Fin n → Lp ℝ 2 lam, ∀ i, D i =ᵐ[lam] fun x =>
      ((μ i).rnDeriv lam x).toReal := ⟨fun i => (hdm i).toLp _, fun i => (hdm i).coeFn_toLp⟩
  have himg : valueMatrices μ (m + 1) =
      (fun T : Fin (m + 1) → WeakDual ℝ (Lp ℝ 2 lam) => fun i j => T j (D i)) '' S := by
    ext M
    constructor
    · rintro ⟨A, hA, hM⟩
      refine ⟨fun j => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (Lp ℝ 2 lam)
        (indicatorConstLp 2 (hA.measurableSet j) (measure_ne_top lam (A j)) (1 : ℝ))), ⟨?_, ?_⟩, ?_⟩
      · intro j g hg
        change 0 ≤ ⟪_, g⟫
        rw [L2.inner_indicatorConstLp_one]
        exact setIntegral_nonneg_of_ae ((Lp.coeFn_nonneg g).2 hg)
      · intro g
        change ∑ j, ⟪_, g⟫ = _
        simp only [L2.inner_indicatorConstLp_one]
        have hgi : Integrable g lam := (Lp.memLp g).integrable one_le_two
        rw [ho1, ← setIntegral_univ (f := fun x => g x), ← hA.iUnion_eq,
          integral_iUnion_fintype hA.measurableSet (fun i j h => hA.disjoint i j h)
            fun _ => hgi.integrableOn]
      · funext i j
        change ⟪indicatorConstLp 2 (hA.measurableSet j) (measure_ne_top lam (A j)) (1 : ℝ), D i⟫ = _
        rw [L2.inner_indicatorConstLp_one, hM i j,
          ← Measure.setIntegral_toReal_rnDeriv (hac i) (A j)]
        exact integral_congr_ae (ae_restrict_of_ae (hD i))
    · rintro ⟨T, ⟨hT0, hT1⟩, rfl⟩
      set h : Fin (m + 1) → Lp ℝ 2 lam := fun j =>
        (InnerProductSpace.toDual ℝ (Lp ℝ 2 lam)).symm (WeakDual.toStrongDual (T j)) with hh
      have hhT : ∀ j g, ⟪h j, g⟫ = T j g := fun j g => InnerProductSpace.toDual_symm_apply
      have hae0 : ∀ j, 0 ≤ᵐ[lam] h j := fun j => by
        refine ae_nonneg_of_forall_setIntegral_nonneg ((Lp.memLp (h j)).integrable one_le_two)
          fun s hs _ => ?_
        rw [← L2.inner_indicatorConstLp_one (𝕜 := ℝ) hs (measure_ne_top lam s) (h j),
          real_inner_comm, hhT]
        refine hT0 j _ ((Lp.coeFn_nonneg _).1 ?_)
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := measure_ne_top lam s)
          (c := (1 : ℝ))] with x hx
        rw [hx]
        exact indicator_nonneg (fun _ _ => zero_le_one) x
      have hsum : ∑ j, h j = o := by
        refine ext_inner_right ℝ fun g => ?_
        rw [sum_inner]
        simp only [hhT, hT1]
      have hae1 : ∀ᵐ x ∂lam, ∑ j, h j x = 1 := by
        have h1 := Lp.coeFn_finsetSum Finset.univ h
        rw [hsum] at h1
        filter_upwards [h1, indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
          (hμs := measure_ne_top lam univ) (c := (1 : ℝ))] with x hx hx1
        rw [hx1] at hx
        simpa using hx.symm
      -- A division that agrees with the functions almost everywhere.
      set B : Set α := {x | (∀ j, 0 ≤ h j x) ∧ ∑ j, h j x = 1} with hB
      have hhm : ∀ j, Measurable (h j) := fun j => (Lp.stronglyMeasurable (h j)).measurable
      have hBm : MeasurableSet B := by
        have h1 : B = (⋂ j, {x | 0 ≤ h j x}) ∩ {x | ∑ j, h j x = 1} := by
          ext x
          simp only [hB, mem_inter_iff, mem_iInter, mem_ofPred_eq]
        rw [h1]
        exact (MeasurableSet.iInter fun j => measurableSet_le measurable_const (hhm j)).inter
          (measurableSet_eq_fun (Finset.measurable_sum _ fun j _ => hhm j) measurable_const)
      classical
      have hφ : IsDivision fun j x => if x ∈ B then h j x else if j = 0 then 1 else 0 := by
        refine ⟨fun j => Measurable.ite hBm (hhm j) measurable_const, fun j x => ?_, fun x => ?_⟩
        · split_ifs with hx
          exacts [hx.1 j, zero_le_one, le_rfl]
        · by_cases hx : x ∈ B
          · simp only [hx, ite_true]
            exact hx.2
          · simp [hx]
      obtain ⟨A, hA, he⟩ := exists_partition_of_division μ hμ hφ
      refine ⟨A, hA, fun i j => ?_⟩
      have h2 : ∀ᵐ x ∂lam, x ∈ B := by
        filter_upwards [ae_all_iff.2 hae0, hae1] with x hx hx1 using ⟨hx, hx1⟩
      change T j (D i) = _
      rw [he, ← hhT, L2.inner_def, ← integral_rnDeriv_smul (hac i)]
      refine integral_congr_ae ?_
      filter_upwards [hD i, h2] with x hx hxB
      simp only [hx, hxB, ite_true]
      rw [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [himg]
  exact hScomp.image (continuous_pi fun i => continuous_pi fun j => hev j _)

omit [∀ i, IsFiniteMeasure (μ i)] in
/-- **Dubins–Spanier theorem on the values of partitions.** Let $\mu_1, \dots, \mu_n$ be atomless
probability measures on a measurable space $C$: every measurable set of positive measure has a
measurable subset of strictly smaller positive measure. A partition is a tuple
$(A_1, \dots, A_k)$ of pairwise disjoint measurable sets with union $C$, and $\mathcal{M}_k$ is the
set of the matrices $(\mu_i(A_j))_{i, j}$ of all partitions into $k$ pieces.

1. For every $k \ge 1$, $\mathcal{M}_k$ is a compact convex subset of $\mathbb{R}^{n \times k}$.
2. For all $\alpha_1, \dots, \alpha_k \ge 0$ with sum $1$ there is a partition with
   $\mu_i(A_j) = \alpha_j$ for all $i$ and $j$.
3. If $\mu_1, \dots, \mu_n$ are not all equal, there is a partition into $n$ pieces with
   $\mu_i(A_i) > 1/n$ for every $i$.
4. For $k \ge 1$, every continuous function on $\mathcal{M}_k$ attains its maximum at the matrix of
   some partition.

Source: [L. E. Dubins and E. H. Spanier, *How to cut a cake fairly*, The American Mathematical
Monthly 68 (1961), 1–17](https://doi.org/10.2307/2311357) (not read; unverified). -/
theorem dubins_spanier [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, IsAtomless (μ i)) :
    (∀ k, 1 ≤ k → IsCompact (valueMatrices μ k) ∧ Convex ℝ (valueMatrices μ k)) ∧
      (∀ (k : ℕ) (a : Fin k → ℝ), (∀ j, 0 ≤ a j) → ∑ j, a j = 1 →
        ∃ A : Fin k → Set α, IsPartition A ∧ ∀ i j, (μ i).real (A j) = a j) ∧
      ((∃ i i', μ i ≠ μ i') →
        ∃ A : Fin n → Set α, IsPartition A ∧ ∀ i, 1 / (n : ℝ) < (μ i).real (A i)) ∧
      ∀ k, 1 ≤ k → ∀ g : (Fin n → Fin k → ℝ) → ℝ, ContinuousOn g (valueMatrices μ k) →
        ∃ A : Fin k → Set α, IsPartition A ∧
          IsMaxOn g (valueMatrices μ k) fun i j => (μ i).real (A j) := by
  have hcomp : ∀ k, 1 ≤ k → IsCompact (valueMatrices μ k) := fun k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact isCompact_valueMatrices μ hμ m
  refine ⟨fun k hk => ⟨hcomp k hk, ?_⟩, fun k a ha ha1 => ?_, ?_, fun k hk g hg => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    classical
    rintro M ⟨A, hA, hM⟩ M' ⟨B, hB, hM'⟩ a b ha hb hab
    have hsum : ∀ {A : Fin (m + 1) → Set α}, IsPartition A → ∀ x,
        ∑ j, (A j).indicator (fun _ => (1 : ℝ)) x = 1 := fun {A} hA x => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hA.iUnion_eq.symm ▸ mem_univ x)
      rw [Finset.sum_eq_single j]
      · exact indicator_of_mem hj _
      · exact fun i _ hi => indicator_of_notMem
          (fun h => (hA.disjoint i j hi).le_bot ⟨h, hj⟩) _
      · exact fun h => absurd (Finset.mem_univ j) h
    obtain ⟨C, hC, h⟩ := exists_partition_of_division μ hμ
      (φ := fun j x => a * (A j).indicator (fun _ => (1 : ℝ)) x +
        b * (B j).indicator (fun _ => (1 : ℝ)) x)
      ⟨fun j => ((measurable_const.indicator (hA.measurableSet j)).const_mul a).add
        ((measurable_const.indicator (hB.measurableSet j)).const_mul b),
        fun j x => add_nonneg (mul_nonneg ha (indicator_nonneg (fun _ _ => zero_le_one) x))
          (mul_nonneg hb (indicator_nonneg (fun _ _ => zero_le_one) x)),
        fun x => by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum hA, hsum hB]
          linarith⟩
    refine ⟨C, hC, fun i j => ?_⟩
    have hint : ∀ {A : Set α}, MeasurableSet A →
        Integrable (A.indicator fun _ => (1 : ℝ)) (μ i) := fun hA =>
      (integrable_const 1).indicator hA
    rw [h, integral_add ((hint (hA.measurableSet j)).const_mul a)
      ((hint (hB.measurableSet j)).const_mul b), integral_const_mul, integral_const_mul,
      integral_indicator_const _ (hA.measurableSet j),
      integral_indicator_const _ (hB.measurableSet j)]
    simp [hM, hM']
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := by
      rcases k with _ | m
      · simp at ha1
      · exact ⟨m, rfl⟩
    obtain ⟨A, hA, h⟩ := exists_partition_of_division μ hμ (φ := fun j _ => a j)
      ⟨fun _ => measurable_const, fun j _ => ha j, fun _ => ha1⟩
    exact ⟨A, hA, fun i j => by simp [h]⟩
  · rintro ⟨i₀, i₁, hne⟩
    have hii : i₀ ≠ i₁ := fun h => hne (h ▸ rfl)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      rcases n with _ | m
      · exact i₀.elim0
      · exact ⟨m, rfl⟩
    -- A set on which the two measures differ.
    obtain ⟨s, hs, hlt⟩ : ∃ s, MeasurableSet s ∧ (μ i₁).real s < (μ i₀).real s := by
      by_contra! hn
      refine hne (Measure.ext fun s hs => ?_)
      have h1 := hn s hs
      have h2 := hn sᶜ hs.compl
      rw [probReal_compl_eq_one_sub hs, probReal_compl_eq_one_sub hs] at h2
      exact (measureReal_eq_measureReal_iff).1 (le_antisymm h1 (by linarith))
    obtain ⟨c, hc1, hc0⟩ := exists_between hlt
    have hc01 : 0 ≤ c ∧ c ≤ 1 :=
      ⟨measureReal_nonneg.trans hc1.le, hc0.le.trans measureReal_le_one⟩
    set d := min ((μ i₀).real s - c) (c - (μ i₁).real s) with hd
    have hd0 : 0 < d := lt_min (by linarith) (by linarith)
    have hd1 : d ≤ 1 := (min_le_left _ _).trans
      (by linarith [measureReal_le_one (μ := μ i₀) (s := s)])
    set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
    have hN1 : 1 ≤ N := by
      rw [hN]
      exact_mod_cast Nat.succ_pos m
    set e : ℝ := 1 / (4 * N) with he
    have he0 : 0 < e := by positivity
    -- The gain of every other player.
    set u : ℝ := e * d / (2 * N) with hu
    have hu0 : 0 < u := by positivity
    classical
    set φ : Fin (m + 1) → α → ℝ := fun j x => 1 / N + u +
      (if j = i₀ then e * (s.indicator (fun _ => (1 : ℝ)) x - c) - N * u / 2 else 0) +
      (if j = i₁ then -(e * (s.indicator (fun _ => (1 : ℝ)) x - c)) - N * u / 2 else 0) with hφ
    have hind : ∀ x, 0 ≤ s.indicator (fun _ => (1 : ℝ)) x ∧
        s.indicator (fun _ => (1 : ℝ)) x ≤ 1 := fun x => by
      by_cases hx : x ∈ s <;> simp [hx]
    have hNu : N * u / 2 = e * d / 4 := by
      rw [hu]
      field_simp
      ring
    have heN : e ≤ 1 / N / 4 := by
      rw [he]
      apply le_of_eq
      field_simp
    have hbound : ∀ x, |e * (s.indicator (fun _ => (1 : ℝ)) x - c)| ≤ e := fun x => by
      rw [abs_mul, abs_of_pos he0]
      refine mul_le_of_le_one_right he0.le (abs_le.2 ⟨?_, ?_⟩) <;>
        linarith [(hind x).1, (hind x).2, hc01.1, hc01.2]
    have hed : e * d ≤ e := mul_le_of_le_one_right he0.le hd1
    have hNpos : 0 < 1 / N := by positivity
    have hdiv : IsDivision φ := by
      refine ⟨fun j => ?_, fun j x => ?_, fun x => ?_⟩
      · refine ((measurable_const.add ?_).add ?_)
        · split_ifs
          · exact (((measurable_const.indicator hs).sub_const c).const_mul e).sub_const _
          · exact measurable_const
        · split_ifs
          · exact (((measurable_const.indicator hs).sub_const c).const_mul e).neg.sub_const _
          · exact measurable_const
      · have h1 := abs_le.1 (hbound x)
        by_cases h0 : j = i₀
        · have h2 : j ≠ i₁ := h0 ▸ hii
          simp only [hφ, h0, ite_true, hii, ite_false]
          rw [hNu]
          linarith [h1.1]
        · by_cases h0' : j = i₁
          · simp only [hφ, h0', ite_true, hii.symm, ite_false]
            rw [hNu]
            linarith [h1.2]
          · simp only [hφ, h0, h0', ite_false, add_zero]
            linarith
      · simp only [hφ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← hN]
        field_simp
        ring
    obtain ⟨A, hA, h⟩ := exists_partition_of_division μ hμ hdiv
    refine ⟨A, hA, fun i => ?_⟩
    rw [h]
    have hI : ∀ i, ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ i = (μ i).real s := fun i => by
      rw [integral_indicator_const _ hs, smul_eq_mul, mul_one]
    have hInt : ∀ i, Integrable (s.indicator fun _ => (1 : ℝ)) (μ i) := fun i =>
      (integrable_const 1).indicator hs
    by_cases h0 : i = i₀
    · subst h0
      have h1 : ∀ x, φ i x = 1 / N + u - e * c - N * u / 2 +
          e * s.indicator (fun _ => (1 : ℝ)) x := fun x => by
        simp only [hφ, ite_true, hii, ite_false]
        ring
      simp only [h1]
      rw [integral_add (integrable_const _) ((hInt i).const_mul e), integral_const_mul, hI]
      simp only [integral_const, probReal_univ, one_smul]
      have := mul_le_mul_of_nonneg_left (min_le_left ((μ i).real s - c) (c - (μ i₁).real s)) he0.le
      rw [← hd] at this
      have := mul_pos he0 hd0
      rw [hNu]
      linarith
    · by_cases h0' : i = i₁
      · subst h0'
        have h1 : ∀ x, φ i x = 1 / N + u + e * c - N * u / 2 +
            -e * s.indicator (fun _ => (1 : ℝ)) x := fun x => by
          simp only [hφ, ite_true, h0, ite_false]
          ring
        simp only [h1]
        rw [integral_add (integrable_const _) ((hInt i).const_mul (-e)), integral_const_mul, hI]
        simp only [integral_const, probReal_univ, one_smul]
        have := mul_le_mul_of_nonneg_left
          (min_le_right ((μ i₀).real s - c) (c - (μ i).real s)) he0.le
        rw [← hd] at this
        have := mul_pos he0 hd0
        rw [hNu]
        linarith
      · have h1 : ∀ x, φ i x = 1 / N + u := fun x => by
          simp only [hφ, h0, h0', ite_false, add_zero]
        simp only [h1, integral_const, probReal_univ, one_smul]
        linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hne : (valueMatrices μ (m + 1)).Nonempty := by
      refine ⟨_, fun j => if j = 0 then univ else ∅, ⟨fun j => ?_, fun i j hij => ?_, ?_⟩,
        fun _ _ => rfl⟩
      · split_ifs
        exacts [.univ, .empty]
      · by_cases h : i = 0
        · have : j ≠ 0 := fun h' => hij (h.trans h'.symm)
          simp [this]
        · simp [h]
      · exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨0, by simp⟩
    obtain ⟨M, ⟨A, hA, hM⟩, hmax⟩ := (hcomp _ hk).exists_isMaxOn hne hg
    obtain rfl : M = fun i j => (μ i).real (A j) := funext fun i => funext fun j => hM i j
    exact ⟨A, hA, hmax⟩

end Finite

end MathlibExt.GameTheory.FairDivision.MeasurablePartitions
